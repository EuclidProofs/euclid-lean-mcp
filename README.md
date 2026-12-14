# euclid-lean-mcp

An MCP server that turns any agent into a Lean 4 verifier for Solana programs.

Point an agent at this server, give it a program's source, and it works through a fixed
catalog of security theorems. For each one it must either **prove** it for the program's
model or **disprove** it with a concrete exploit witness. The theorem statements are owned
by the server, and Lean's kernel judges the result.

Built on [`solana-flash-guard`](https://github.com/EuclidProofs/Flash-Loans-Lean)
(vendored at commit `244ada1`, which includes the `AtomicSystem` / `FlashLoanSystem` split).

## What the agent gets

| Tool | Purpose |
| --- | --- |
| `doctor` | Checks this machine (Node, git, Lean toolchain, sandbox, network, plus optional `rustc`, `cargo`, Docker, Charon/Aeneas) and says how to fix what is missing. |
| `guide` | The method: workflow, Rust→Lean modelling rules, proof playbook for core Lean (no Mathlib), tested pitfalls, what the judge rejects. |
| `catalog`, `theorem` | The 23 security theorems and 4 model-sanity theorems, with exact Lean statements, refutation forms, hints and references. |
| `library` | Browse and search the proof library: fixed-point lemmas, the flash-loan adversary, hostile stake-pool / AMM / oracle / vault models, ten worked exploit modules. |
| `resolve_program` | From a mainnet program address to its source, through Solana verified builds, with a stated level of confidence that the source is the deployed program. |
| `workspace_init`, `ws_write`, `ws_read`, `check` | A self-contained Lean project per audit (with pre-warmed `.olean` library caching across workspaces), returning compile errors as file / line / goal. |
| `goal_at` | Built-in Lean tactic goal inspector (`⊢`) at any `sorry` or tactic line — no external LSP required. |
| `diff_check` | Differential Rust ↔ Lean testing and exploit witness replay (`rustc` vs Lean `#eval` / expected values), recorded in the certificate. |
| `map_code` | The model↔source map and assumptions/omissions list (`upsert`, `delete`, `reset`) that go into the certificate. |
| `submit` | Records a verdict. The server writes the theorem statement; the agent supplies only model constants and a proof name. |
| `snapshot` | Saves, lists, and compares audit snapshots (`pre-patch` vs patched progression), rendered in `CERTIFICATE.md`. |
| `certify` | Clean rebuild + `lake comparator`: statement comparison, axiom check, kernel replay. Optional `use_docker: true` runs sandboxed certification on macOS/Windows. |
| `status`, `report` | Progress, then `CERTIFICATE.md` and `certificate.json`. |

There is also a prompt, `verify-solana-program`, that runs the whole workflow.

## The catalog

| Id | Property | Guards against |
| --- | --- | --- |
| FL-01 | No same-slot bundle lowers protocol equity (`Nat`) | flash-loan drains, dual-rate donation, CPI desync |
| FL-02 | With any flash-loan budget, no same-slot bundle raises attacker net wealth | flash-loan extraction, reward sniping |
| FL-03 | No same-slot bundle lowers signed protocol equity (`Int`) | solvency deficits masked by `Nat` saturating subtraction |
| INV-01 | A named invariant holds at every instruction boundary | CPI desync, reentrancy, accounting drift |
| RT-01 | A round trip never returns more than was put in | rounding loops, epoch-boundary race, rate arbitrage |
| RT-02 | Stateful two-leg round trip (`legIn` → `legOut`) never returns more than input | stateful deposit/swap-and-unwind rounding loops |
| FEE-01 | Every nonzero trade pays a nonzero fee | dust fee-bypass loops |
| FEE-02 | The fee never exceeds the amount | truncating subtraction on net amounts |
| SHR-01 | A deposit that mints zero shares takes zero assets | first-depositor share inflation |
| SHR-02 | Deposit + donate + redeem returns at most stake + donation | share inflation, attacker leg |
| SET-01 | Withdrawals pay at most a pro-rata slice of net equity | loss-haircut front-running |
| ORC-01 | A relied-on value is capped independently of attacker-controlled state | AMM spot manipulation, stake-pool donation |
| ORC-02 / ORC-03 | Inflow / outflow pricing is conservative across live and cached rates | Hylo-style dual-rate arbitrage, slashing |
| ORC-04 | Accepted prices are fresh (constant `maxStale`) | stale oracle |
| ORC-05 | Stateful `Option Nat` inflow / outflow pricing is conservative | stateful dual-rate arbitrage with rejected quotes |
| ORC-06 | Accepted prices are fresh against per-feed/config `maxStale` | stale oracle with configurable max age |
| SLT-01 | Claims, votes and exits only strictly after the entry slot | same-slot flash-stake sniping |
| CYC-01 | No route that returns to its starting asset is profitable | basket cycle arbitrage |
| CYC-02 | No stateful multi-hop cycle route is profitable | state-dependent AMM / basket cycle arbitrage |
| AUTH-01 | Every accepted privileged transaction is authorized and signed | missing signer or authority check |
| ACC-01 | Every instruction step conserves total lamports | lamport creation / leak accounting bugs |
| MATH-01 | Every `some r` checked computation stays within `bound` | silent integer overflow / unchecked cast bounds |
| SAN-01…04 | Model has a valid state; actions move attacker wealth / equity; `withFlashLoan` is wealth-neutral and non-trivial | vacuous, trivially true, or no-op flash-loan bundle proofs |

Each property `P` is a Lean definition in
[`lean/euclid-obligations/Euclid/Obligations.lean`](lean/euclid-obligations/Euclid/Obligations.lean),
with a constructive `P.Refuted` and a proved lemma `P.Refuted → ¬ P`. So DISPROVED is a
kernel-checked negation, not an opinion.

## Starting from a program address

> Verify the Solana program `<address>` with Euclid.

`resolve_program` asks the [OtterSec verify API](https://verify.osec.io) what it knows
about the address and answers in one of four ways (note: it requires a base58 mainnet
`program_id`; if you only have a local directory or repository URL without an address,
clone/inspect the source locally and pass `target_path` to `workspace_init`, since
`workspace_init` records `target_repo` as metadata only and does not clone it):

| Outcome | When | What the certificate says |
| --- | --- | --- |
| **verified** | A verified build exists with a recorded commit | This source at this commit matches the deployed program. |
| **verified, unpinned** | A verified build exists, no commit recorded | The repository matches; the audited commit is its head at resolution time and may be newer. |
| **unmatched** | No verified build, and the user names a public repository | Nothing shows the source is the deployed program. |
| **not resolved** | No verified build and no repository, or the program is closed | No audit. Closed-source programs cannot be verified: the method needs source to model. |

The certificate pins the deployed program's hash. `report` with `check_deployment` asks
again and states whether the program has changed since; a frozen program cannot change.

Source folders are named by the commit they hold and are never reused on trust: a
program without a recorded commit is fetched again on every resolution, and a folder that
was edited after cloning is replaced. A verification service that is down or answers
with an error is reported as such, never as "not verified".

What this relies on: the verify API's answer is trusted, not re-derived. To check it
yourself, rebuild with `solana-verify verify-from-repo`. Repository URLs are treated as
untrusted input: https only, known code hosts only (`EUCLID_REPO_HOSTS`), no submodules,
no hooks. Mainnet only.

## Install

Requirements: Node 20+, and Lean 4 through [elan](https://lean-lang.org/install/). Each
workspace pins its toolchain (`leanprover/lean4-nightly:nightly-2026-11-17`, the one
Flash-Loans-Lean uses); elan fetches it on first use. After the first `workspace_init`,
compiled library `.olean` artifacts are cached in `$EUCLID_HOME/.olean-cache` so subsequent
workspaces initialize in seconds.

**Quick start via `npx` (no clone required):**

Claude Code:

```bash
claude mcp add euclid -- npx -y euclid-lean-mcp
```

Claude Desktop, Cursor and other clients (`mcpServers` JSON):

```json
{
  "mcpServers": {
    "euclid": {
      "command": "npx",
      "args": ["-y", "euclid-lean-mcp"],
      "env": { "EUCLID_HOME": "/absolute/path/for/audit-workspaces" }
    }
  }
}
```

**Or build from a local clone:**

```bash
git clone https://github.com/EuclidProofs/euclid-lean-mcp && cd euclid-lean-mcp
npm install       # also compiles the server into dist/
npm test          # resolution checks + end-to-end checks, about a minute
npm run demo      # audits examples/toy-vault and prints the certificate
```

Claude Code (local build):

```bash
claude mcp add euclid -- node /absolute/path/to/euclid-lean-mcp/dist/index.js
```

Claude Desktop, Cursor and other clients (`mcpServers` JSON, local build):

```json
{
  "mcpServers": {
    "euclid": {
      "command": "node",
      "args": ["/absolute/path/to/euclid-lean-mcp/dist/index.js"],
      "env": { "EUCLID_HOME": "/absolute/path/for/audit-workspaces" }
    }
  }
}
```

`EUCLID_HOME` defaults to `~/euclid-audits`.

**Run it on your own machine.** The server needs to download a Lean toolchain (about
650 MB, once) and, for address lookups, to reach `verify.osec.io` and GitHub. Hosted agent
sandboxes with a network allowlist usually block one or more of these. Ask the agent to
call `doctor` first: it reports what works and how to fix what does not.

Then ask the agent:

> Verify the Solana program at ./programs/my-vault with Euclid.

Goal-state inspection (`⊢`) is built in via `goal_at` — no external LSP is required. You
may still connect a Lean interaction server (`lean-lsp-mcp`, or `lean-beam-mcp`) alongside
this one for hover and go-to-definition.

## What a certificate does and does not establish

**Checked by machine**

1. Each statement is the catalog property applied to named constants of the model. The
   agent cannot reword it: bindings must be plain identifiers (or integer literals for `Nat`
   parameters such as `ORC-04`'s `maxStale`), and the server generates both
   `Challenge.lean` (statements) and `Solution.lean` (statement := the agent's proof).
2. `lake comparator` rebuilds from a clean copy, confirms the two files state the same
   theorems, checks that only `propext`, `Quot.sound` and `Classical.choice` are used, and
   replays every proof through the kernel. With `paranoid` it also replays through the
   other kernels bundled with Lean (lean4lean, nanoda and others).
3. A proof forged with the kernel check switched off is rejected at that step, even though
   `#print axioms` reports it as clean. (Tried during development: a forged "proof" of
   FEE-01 for the example vault, which is in fact false, built without error and showed no
   axioms; the comparator's kernel replay failed it.)

**Not checked by machine**

- **That the model matches the program.** The agent writes `Model.lean` by reading the
  source. `diff_check` lets the agent cross-check Lean model expressions and concrete
  exploit witnesses against compiled Rust (`rustc`) or expected outputs (recorded in the
  certificate), and the certificate prints the model↔source map and every recorded
  assumption so a human can review them; that review remains the trust base. For pure-Rust
  math crates, Charon + Aeneas extraction can replace hand modelling (see
  `lean/solana-flash-guard/docs/SOLANA_AENEAS_INTEGRATION.md`); this server does not drive
  that yet.
- **That the catalog is complete.** Twenty-three security properties (plus four sanity
  properties) cover flash-loan, accounting, oracle, routing, rounding, modeled
  authority/signer (`AUTH-01`), lamport conservation (`ACC-01`), and checked arithmetic
  (`MATH-01`) classes. Unmodeled account validation, PDA derivation, CPI target checks and
  upgrade authority remain out of scope.
- **NOT APPLICABLE and OPEN** verdicts are the agent's word, with a reason.
- **The deployed binary**, unless the audit started from an address with a verified
  build. Otherwise verdicts are about source as modelled, at the recorded commit.

**Assurance levels shown in the certificate**

| Status | Meaning |
| --- | --- |
| local check only | `submit` accepted it: type-checks, clean axioms. Not yet replayed from a clean build. |
| kernel replay, unsandboxed | `certify` passed without bubblewrap (macOS, Windows, root, or no `bwrap`). |
| kernel replay, sandboxed | `certify` passed inside `lake comparator`'s sandbox (Linux, non-root, `bwrap`, or `certify({ use_docker: true })` via Docker on macOS/Windows). |

Every workspace ships `.github/workflows/euclid-certify.yml`, which runs the sandboxed
judge on push. On macOS and Windows (or Linux without `bwrap`), passing
`use_docker: true` to `certify` runs `lake comparator` inside a network-disabled Linux
container with bubblewrap.

## Security of the server itself

The server compiles Lean files written by the agent on your machine. A lint pass refuses
to run Lean on sources containing `run_cmd`, `initialize`, macros, `import Lean` and
similar, which removes the usual ways for Lean source to execute code at compile time;
`check` allows `sorry`/`admit` warnings for incremental debugging, while `submit` and
`certify` reject them. A lint is not a sandbox. Run the server with the same trust you
give the agent itself, and rely on the sandboxed `certify` (Linux or CI) for anything
you publish.

## Tested

On Linux x86-64 with Lean `4.37.0-nightly-2026-11-17`: the full flow, the paranoid
kernels, and the cheating attempts in `test/e2e.mjs`. The sandboxed comparator path and
macOS / Windows have not been exercised.

Address resolution is tested against a local stand-in for the verify API that returns
the response shape the real service gives (`test/resolve.mjs`); cloning is tested against
GitHub when `EUCLID_TEST_NETWORK=1`. It has not been run against the live verify API.

## Layout

```
src/                 server (catalog.ts, core.ts, diff.ts, resolve.ts, index.ts)
guide/GUIDE.md       the method served by the `guide` tool
lean/solana-flash-guard/    vendored proof library
lean/euclid-obligations/    the catalog as Lean property schemas
examples/toy-vault/  a small flawed vault, its model, proofs and certificate
test/e2e.mjs         end-to-end test over stdio
test/resolve.mjs     address-resolution tests against a stand-in verify API
```

## License

MIT. `lean/solana-flash-guard` is MIT, © Solana Flash Guard Contributors.
