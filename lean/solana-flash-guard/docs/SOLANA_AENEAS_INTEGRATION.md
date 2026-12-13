# Connecting Solana Rust / Anchor Programs to `solana-flash-guard` via Aeneas

High-level Lean specs catch design flaws before a single line of Rust is written, but for
production Solana programs you want your **actual deployed Rust math** locked to the Lean
theorems in CI.

## Recommended Solana Architecture (The "Pure Kernel" Pattern)

Separate every Anchor / Pinocchio Solana program into two crates:

1. **`my-protocol-math/` (pure, `#![no_std]` Rust crate)**
   - Contains all pricing, vault share conversion, fee calculation, collateral ratio,
     rebalancing deficit, and state-transition logic.
   - Zero Anchor macros, zero syscalls, zero CPIs—just pure Rust structs & functions over
     `u64` / `u128`.
2. **`programs/my-protocol/` (thin Anchor / Pinocchio instruction shell)**
   - Handles signer/owner/PDA checks, CPIs, and account reloading.
   - Delegates 100% of state transition math to `my-protocol-math`.

## Translating Rust → Lean 4 with Charon + Aeneas

Using [Charon](https://github.com/AeneasVerif/charon) and [Aeneas](https://github.com/AeneasVerif/aeneas)
(or automated workflows like [Lusterna](https://lusterna.sh)):

```bash
# 1. Extract Low-Level Borrow Calculus (LLBC) from your pure Rust math crate
cd my-protocol-math
charon cargo --preset=aeneas

# 2. Generate pure functional Lean 4 definitions from the Rust LLBC
aeneas -backend lean my_protocol_math.llbc -dest ../formal/Extracted/
```

## Plugging Extracted Rust Functions into `solana-flash-guard`

1. Import your Aeneas-generated `Extracted/MyProtocolMath.lean` alongside
   `SolanaFlashGuard`.
2. Instantiate `AtomicSystem` (see `SolanaFlashGuard/Template/MyProtocol.lean`), or
   `FlashLoanSystem` if you model the attacker's wallet and debt, using
   your **extracted Rust step function** paired with the hostile external environments
   (`StakePool`, `ConstantProductAMM`, `PythFeed`, `TokenVault`).
3. Prove the required theorems (`EquityNonDecreasing`, `NoAtomicExtraction`, etc.).
4. Register your theorems in `AuditRunner.lean` and run:
   ```bash
   lake build
   lake exe audit-axioms
   lake check
   ```

## What CI Enforces Automatically

- **Kernel replay**: `lake check` re-checks every declaration with the Lean kernel from an
  export, so a proof added with the kernel check disabled is rejected.
- **Zero `sorry`**: Unfinished proofs fail `lake exe audit-axioms`.
- **Zero hidden axioms**: Sneaking in assumptions like `axiom stake_pool_rate_never_jumps`
  fails `lake exe audit-axioms` immediately—only Lean's standard kernel axioms
  (`propext`, `Classical.choice`, `Quot.sound`) are permitted.
- **No model-to-code drift**: Any PR changing `my-protocol-math` re-runs Charon + Aeneas
  and re-verifies every flash-loan safety theorem before merge.
