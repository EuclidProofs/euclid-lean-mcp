import { randomBytes } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { Workspace, run } from "./core.js";

// ---------------------------------------------------------------------------------------
// Public types
// ---------------------------------------------------------------------------------------

export interface DiffCase {
  label: string;
  lean_expr: string;
  rust_expr?: string;
  expected?: string;
}

export interface DiffCaseResult {
  label: string;
  lean_output?: string;
  rust_output?: string;
  expected?: string;
  match: boolean;
  error?: string;
}

export interface DiffCheckInput {
  cases: DiffCase[];
  rust_prelude?: string;
  rust_file?: string;
  record?: boolean;
}

export interface DiffCheckResult {
  ok: boolean;
  total: number;
  matched: number;
  mismatched: number;
  rust_compiled: boolean;
  cases: DiffCaseResult[];
  note?: string;
}

export interface OptionalToolStatus {
  ok: boolean;
  detail: string;
}

// ---------------------------------------------------------------------------------------
// Validation & helpers
// ---------------------------------------------------------------------------------------

const MAX_CASES = 100;
const LEAN_TIMEOUT_MS = 120_000;
const RUST_COMPILE_TIMEOUT_MS = 60_000;
const RUST_RUN_TIMEOUT_MS = 30_000;
const TOOL_CHECK_TIMEOUT_MS = 10_000;

const FORBIDDEN_LEAN_WORD_RE =
  /(?<![A-Za-z0-9_'])(import|unsafe|run_cmd|run_elab|run_meta|macro|elab|axiom|set_option)(?![A-Za-z0-9_'])/;
const FORBIDDEN_LEAN_CMD_RE = /(#eval|#check)(?![A-Za-z0-9_'])/;
const FORBIDDEN_LEAN_IO_RE =
  /(?<![A-Za-z0-9_'])(IO\.FS|IO\.Process)(?![A-Za-z0-9_'])|(?<![A-Za-z0-9_'])System\./;

function clip(s: string, n = 3000): string {
  return s.length > n ? s.slice(0, n) + `\n… (${s.length - n} more characters)` : s;
}

function firstLine(s: string): string {
  for (const line of s.split(/\r?\n/)) {
    const t = line.trim();
    if (t) return t;
  }
  return "";
}

function validateLeanExpr(expr: unknown): string | undefined {
  if (typeof expr !== "string") return "lean_expr must be a string";
  if (/[\r\n]/.test(expr)) return "lean_expr must be a single-line expression";
  const trimmed = expr.trim();
  if (!trimmed) return "lean_expr must be non-empty";
  const wordMatch = FORBIDDEN_LEAN_WORD_RE.exec(trimmed);
  if (wordMatch) return `forbidden token \`${wordMatch[1]}\` in lean_expr`;
  const cmdMatch = FORBIDDEN_LEAN_CMD_RE.exec(trimmed);
  if (cmdMatch) return `forbidden command \`${cmdMatch[1]}\` in lean_expr`;
  const ioMatch = FORBIDDEN_LEAN_IO_RE.exec(trimmed);
  if (ioMatch) return `forbidden reference \`${ioMatch[0]}\` in lean_expr`;
  return undefined;
}

function parseTaggedOutputs(stdout: string): Map<number, string> {
  const out = new Map<number, string>();
  for (const line of stdout.split(/\r?\n/)) {
    const m = /^EUCLID_DIFF:(\d+):(.*)$/.exec(line);
    if (m) out.set(Number(m[1]), m[2].trim());
  }
  return out;
}

function resolveRustFile(ws: Workspace, rustFile: string): string | undefined {
  if (path.isAbsolute(rustFile)) {
    return fs.existsSync(rustFile) ? rustFile : undefined;
  }
  const inWs = path.resolve(ws.root, rustFile);
  if (fs.existsSync(inWs)) return inWs;
  try {
    if (ws.exists()) {
      const targetPath = ws.load().target?.path;
      if (targetPath) {
        const inTarget = path.resolve(targetPath, rustFile);
        if (fs.existsSync(inTarget)) return inTarget;
      }
    }
  } catch {
    // Ignore workspace state errors while resolving fallback path.
  }
  return undefined;
}

function failCases(cases: DiffCase[], error: string, leanOutputs?: Map<number, string>): DiffCaseResult[] {
  return cases.map((c, idx) => {
    const leanOut = leanOutputs?.get(idx);
    return {
      label: typeof c?.label === "string" ? c.label : `case_${idx}`,
      ...(leanOut !== undefined ? { lean_output: leanOut } : {}),
      ...(typeof c?.expected === "string" ? { expected: c.expected.trim() } : {}),
      match: false,
      error,
    };
  });
}

// ---------------------------------------------------------------------------------------
// Differential check
// ---------------------------------------------------------------------------------------

export async function diffCheck(ws: Workspace, input: DiffCheckInput): Promise<DiffCheckResult> {
  const cases = input?.cases;
  if (!Array.isArray(cases) || cases.length === 0) {
    return {
      ok: false,
      total: 0,
      matched: 0,
      mismatched: 0,
      rust_compiled: false,
      cases: [],
      note: "cases must contain between 1 and 100 entries.",
    };
  }
  if (cases.length > MAX_CASES) {
    return {
      ok: false,
      total: cases.length,
      matched: 0,
      mismatched: cases.length,
      rust_compiled: false,
      cases: [],
      note: `cases must contain at most ${MAX_CASES} entries (got ${cases.length}).`,
    };
  }

  // 1. Blocking security lint check (unfinished sorry/admit hits are allowed).
  const blockingLint = ws.lint().filter((h) => !h.unfinished);
  if (blockingLint.length > 0) {
    const details = blockingLint.map((h) => `${h.file}:${h.line}: ${h.rule}`).join("\n");
    return {
      ok: false,
      total: cases.length,
      matched: 0,
      mismatched: cases.length,
      rust_compiled: false,
      cases: failCases(cases, "blocked by workspace lint"),
      note: `Blocking lint findings prevent running diff_check:\n${clip(details)}`,
    };
  }

  // 2. Validate every case before executing Lean or Rust.
  const validationErrors: string[] = [];
  const validatedResults: DiffCaseResult[] = cases.map((c, idx) => {
    const label = typeof c?.label === "string" && c.label.trim() ? c.label.trim() : "";
    let err: string | undefined;
    if (!label) {
      err = "case label must be a non-empty string";
    } else {
      err = validateLeanExpr(c.lean_expr);
      if (!err && c.rust_expr !== undefined && (typeof c.rust_expr !== "string" || !c.rust_expr.trim())) {
        err = "rust_expr must be a non-empty string when provided";
      }
    }
    if (err) validationErrors.push(`case[${idx}] (${label || "unlabeled"}): ${err}`);
    return {
      label: label || `case_${idx}`,
      ...(typeof c?.expected === "string" ? { expected: c.expected.trim() } : {}),
      match: false,
      ...(err ? { error: err } : {}),
    };
  });

  if (validationErrors.length > 0) {
    return {
      ok: false,
      total: cases.length,
      matched: 0,
      mismatched: cases.length,
      rust_compiled: false,
      cases: validatedResults,
      note: `Invalid diff_check case(s):\n${validationErrors.join("\n")}`,
    };
  }

  // 3. Prepare Rust prelude / file if any case has rust_expr.
  const hasRust = cases.some((c) => c.rust_expr !== undefined);
  let rustPreludeBody = "";
  if (hasRust) {
    const fileArg = typeof input.rust_file === "string" ? input.rust_file.trim() : "";
    const preludeArg = typeof input.rust_prelude === "string" ? input.rust_prelude.trim() : "";
    if (!fileArg && !preludeArg) {
      return {
        ok: false,
        total: cases.length,
        matched: 0,
        mismatched: cases.length,
        rust_compiled: false,
        cases: failCases(cases, "rust_prelude or rust_file is required"),
        note: "At least one case specifies rust_expr, so rust_prelude or rust_file is required.",
      };
    }

    const parts: string[] = [];
    if (fileArg) {
      const resolved = resolveRustFile(ws, fileArg);
      if (!resolved) {
        return {
          ok: false,
          total: cases.length,
          matched: 0,
          mismatched: cases.length,
          rust_compiled: false,
          cases: failCases(cases, "rust_file not found"),
          note: `rust_file not found: ${fileArg}`,
        };
      }
      try {
        if (!fs.statSync(resolved).isFile()) {
          return {
            ok: false,
            total: cases.length,
            matched: 0,
            mismatched: cases.length,
            rust_compiled: false,
            cases: failCases(cases, "rust_file is not a regular file"),
            note: `rust_file is not a regular file: ${resolved}`,
          };
        }
        const content = fs.readFileSync(resolved, "utf8").replace(/^\uFEFF/, "");
        parts.push(content);
      } catch (e) {
        const msg = e instanceof Error ? e.message : String(e);
        return {
          ok: false,
          total: cases.length,
          matched: 0,
          mismatched: cases.length,
          rust_compiled: false,
          cases: failCases(cases, "failed to read rust_file"),
          note: `Failed to read rust_file (${resolved}): ${msg}`,
        };
      }
    }
    if (preludeArg) {
      parts.push(input.rust_prelude!.replace(/^\uFEFF/, ""));
    }
    rustPreludeBody = parts.join("\n\n");
  }

  // 4. Ensure Model.olean is fresh, then evaluate all Lean expressions via `lake env lean --run`.
  const buildModel = await run("lake", ["build", "Model"], ws.root, LEAN_TIMEOUT_MS);
  if (buildModel.missing) {
    return {
      ok: false,
      total: cases.length,
      matched: 0,
      mismatched: cases.length,
      rust_compiled: false,
      cases: failCases(cases, "lake not found"),
      note: "`lake` was not found. Install Lean 4 with elan (https://lean-lang.org/install/) and retry.",
    };
  }
  if (buildModel.timedOut) {
    return {
      ok: false,
      total: cases.length,
      matched: 0,
      mismatched: cases.length,
      rust_compiled: false,
      cases: failCases(cases, "Model build timed out"),
      note: `Lean timed out after ${LEAN_TIMEOUT_MS / 1000} s while building Model.`,
    };
  }
  if (buildModel.code !== 0) {
    const out = [buildModel.stdout.trim(), buildModel.stderr.trim()].filter(Boolean).join("\n");
    return {
      ok: false,
      total: cases.length,
      matched: 0,
      mismatched: cases.length,
      rust_compiled: false,
      cases: failCases(cases, "Model build failed"),
      note: `Failed to build Model before diff_check:\n${clip(out || `exit code ${buildModel.code}`)}`,
    };
  }

  const tmpLeanName = `.euclid_diff_${randomBytes(6).toString("hex")}.lean`;
  const tmpLeanAbs = path.join(ws.root, tmpLeanName);
  const hasFlashGuard = fs.existsSync(path.join(ws.root, "deps", "solana-flash-guard"));
  const leanHeader = hasFlashGuard
    ? "import Model\nimport SolanaFlashGuard\nopen SolanaFlashGuard.Core\n\n"
    : "import Model\n\n";
  const leanBodyLines = cases.map(
    (c, idx) => `  IO.println ("EUCLID_DIFF:${idx}:" ++ toString (${c.lean_expr.trim()}))`,
  );
  const leanSrc = `${leanHeader}def main : IO Unit := do\n${leanBodyLines.join("\n")}\n`;

  let leanOutputs: Map<number, string>;
  fs.writeFileSync(tmpLeanAbs, leanSrc, "utf8");
  try {
    const leanRes = await run("lake", ["env", "lean", "--run", tmpLeanName], ws.root, LEAN_TIMEOUT_MS);
    if (leanRes.missing) {
      return {
        ok: false,
        total: cases.length,
        matched: 0,
        mismatched: cases.length,
        rust_compiled: false,
        cases: failCases(cases, "lake not found"),
        note: "`lake` was not found. Install Lean 4 with elan (https://lean-lang.org/install/) and retry.",
      };
    }
    if (leanRes.timedOut) {
      return {
        ok: false,
        total: cases.length,
        matched: 0,
        mismatched: cases.length,
        rust_compiled: false,
        cases: failCases(cases, "Lean evaluation timed out"),
        note: `Lean diff check timed out after ${LEAN_TIMEOUT_MS / 1000} s.`,
      };
    }
    if (leanRes.code !== 0) {
      const out = [leanRes.stdout.trim(), leanRes.stderr.trim()].filter(Boolean).join("\n");
      return {
        ok: false,
        total: cases.length,
        matched: 0,
        mismatched: cases.length,
        rust_compiled: false,
        cases: failCases(cases, "Lean evaluation failed"),
        note: `Lean compilation/evaluation failed:\n${clip(out || `exit code ${leanRes.code}`)}`,
      };
    }
    leanOutputs = parseTaggedOutputs(leanRes.stdout);
  } finally {
    fs.rmSync(tmpLeanAbs, { force: true });
  }

  // 5. Compile and run Rust expressions if any case provides rust_expr.
  let rustCompiled = false;
  let rustOutputs = new Map<number, string>();
  if (hasRust) {
    const rustDir = fs.mkdtempSync(path.join(os.tmpdir(), "euclid-diff-"));
    try {
      const rustLines: string[] = [];
      for (let i = 0; i < cases.length; i++) {
        const expr = cases[i].rust_expr;
        if (expr !== undefined) {
          rustLines.push(`    ::std::println!("EUCLID_DIFF:${i}:{}", ::std::format!("{}", { ${expr.trim()} }));`);
        }
      }
      const mainRs =
        `#![allow(dead_code, unused_imports, unused_variables, unused_mut)]\n` +
        `${rustPreludeBody}\n\n` +
        `fn main() {\n${rustLines.join("\n")}\n}\n`;
      fs.writeFileSync(path.join(rustDir, "main.rs"), mainRs, "utf8");

      const runnerName = process.platform === "win32" ? "runner.exe" : "runner";
      const compileRes = await run(
        "rustc",
        ["--edition=2021", "main.rs", "-o", runnerName],
        rustDir,
        RUST_COMPILE_TIMEOUT_MS,
      );
      if (compileRes.missing) {
        return {
          ok: false,
          total: cases.length,
          matched: 0,
          mismatched: cases.length,
          rust_compiled: false,
          cases: failCases(cases, "rustc not found", leanOutputs),
          note: "`rustc` was not found on PATH. Install Rust (https://rustup.rs/) to evaluate rust_expr cases, or pass `expected` values instead.",
        };
      }
      if (compileRes.timedOut) {
        return {
          ok: false,
          total: cases.length,
          matched: 0,
          mismatched: cases.length,
          rust_compiled: false,
          cases: failCases(cases, "rustc compilation timed out", leanOutputs),
          note: `rustc timed out after ${RUST_COMPILE_TIMEOUT_MS / 1000} s while compiling the Rust differential harness.`,
        };
      }
      if (compileRes.code !== 0) {
        const out = [compileRes.stderr.trim(), compileRes.stdout.trim()].filter(Boolean).join("\n");
        return {
          ok: false,
          total: cases.length,
          matched: 0,
          mismatched: cases.length,
          rust_compiled: false,
          cases: failCases(cases, "Rust compilation failed", leanOutputs),
          note: `Rust compilation failed:\n${clip(out || `exit code ${compileRes.code}`)}`,
        };
      }

      rustCompiled = true;
      const runnerPath = path.join(rustDir, runnerName);
      const execRes = await run(runnerPath, [], rustDir, RUST_RUN_TIMEOUT_MS);
      if (execRes.timedOut) {
        return {
          ok: false,
          total: cases.length,
          matched: 0,
          mismatched: cases.length,
          rust_compiled: true,
          cases: failCases(cases, "Rust execution timed out", leanOutputs),
          note: `Rust differential runner timed out after ${RUST_RUN_TIMEOUT_MS / 1000} s.`,
        };
      }
      if (execRes.code !== 0) {
        const out = [execRes.stderr.trim(), execRes.stdout.trim()].filter(Boolean).join("\n");
        return {
          ok: false,
          total: cases.length,
          matched: 0,
          mismatched: cases.length,
          rust_compiled: true,
          cases: failCases(cases, `Rust runner exited with code ${execRes.code}`, leanOutputs),
          note: `Rust execution failed (exit ${execRes.code}):\n${clip(out || "non-zero exit")}`,
        };
      }
      rustOutputs = parseTaggedOutputs(execRes.stdout);
    } finally {
      fs.rmSync(rustDir, { recursive: true, force: true });
    }
  }

  // 6. Compare per-case outputs.
  const results: DiffCaseResult[] = cases.map((c, idx) => {
    const leanOut = leanOutputs.get(idx);
    const hasCaseRust = c.rust_expr !== undefined;
    const rustOut = hasCaseRust ? rustOutputs.get(idx) : undefined;
    const expected = c.expected !== undefined ? c.expected.trim() : undefined;

    let match = false;
    let error: string | undefined;

    if (!hasCaseRust && expected === undefined) {
      match = false;
      error = "case needs rust_expr or expected";
    } else if (leanOut === undefined) {
      match = false;
      error = "missing Lean output for case";
    } else if (hasCaseRust && rustOut === undefined) {
      match = false;
      error = "missing Rust output for case";
    } else if (hasCaseRust && expected !== undefined) {
      match = leanOut === rustOut && leanOut === expected;
    } else if (hasCaseRust) {
      match = leanOut === rustOut;
    } else {
      match = leanOut === expected;
    }

    return {
      label: c.label,
      ...(leanOut !== undefined ? { lean_output: leanOut } : {}),
      ...(rustOut !== undefined ? { rust_output: rustOut } : {}),
      ...(expected !== undefined ? { expected } : {}),
      match,
      ...(error ? { error } : {}),
    };
  });

  const total = results.length;
  const matched = results.filter((r) => r.match).length;
  const mismatched = total - matched;
  return {
    ok: mismatched === 0,
    total,
    matched,
    mismatched,
    rust_compiled: rustCompiled,
    cases: results,
  };
}

// ---------------------------------------------------------------------------------------
// Optional toolchain probe
// ---------------------------------------------------------------------------------------

async function checkVersionTool(bin: string, cwd: string): Promise<OptionalToolStatus> {
  const r = await run(bin, ["--version"], cwd, TOOL_CHECK_TIMEOUT_MS);
  if (r.code === 0) {
    return { ok: true, detail: firstLine(r.stdout) || firstLine(r.stderr) || "available" };
  }
  if (r.missing) return { ok: false, detail: "not found" };
  if (r.timedOut) return { ok: false, detail: "timed out" };
  return { ok: false, detail: firstLine(r.stderr || r.stdout) || `exit code ${r.code}` };
}

async function checkDockerTool(cwd: string): Promise<OptionalToolStatus> {
  const info = await run("docker", ["info", "--format", "{{.ServerVersion}}"], cwd, TOOL_CHECK_TIMEOUT_MS);
  if (info.code === 0) {
    const serverVer = firstLine(info.stdout);
    return { ok: true, detail: serverVer ? `Docker daemon ${serverVer}` : "Docker daemon running" };
  }
  if (info.missing) return { ok: false, detail: "not found" };
  if (info.timedOut) return { ok: false, detail: "docker info timed out (daemon may be unresponsive)" };
  const ver = await run("docker", ["--version"], cwd, TOOL_CHECK_TIMEOUT_MS);
  const cli = ver.code === 0 ? firstLine(ver.stdout) : "";
  const err = firstLine(info.stderr || info.stdout) || `exit code ${info.code}`;
  return {
    ok: false,
    detail: cli ? `${cli} (daemon unavailable: ${err})` : `daemon unavailable: ${err}`,
  };
}

export async function checkOptionalTools(): Promise<{
  rustc: OptionalToolStatus;
  cargo: OptionalToolStatus;
  docker: OptionalToolStatus;
  charon: OptionalToolStatus;
  aeneas: OptionalToolStatus;
}> {
  const cwd = os.tmpdir();
  const [rustc, cargo, docker, charon, aeneas] = await Promise.all([
    checkVersionTool("rustc", cwd),
    checkVersionTool("cargo", cwd),
    checkDockerTool(cwd),
    checkVersionTool("charon", cwd),
    checkVersionTool("aeneas", cwd),
  ]);
  return { rustc, cargo, docker, charon, aeneas };
}
