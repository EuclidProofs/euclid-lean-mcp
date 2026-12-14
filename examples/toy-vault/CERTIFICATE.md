# Euclid verification certificate — toy-vault

| | |
| --- | --- |
| Target | examples/toy-vault/program/src/lib.rs |
| Source ↔ deployed program | Not applicable: audit of local source, no program address given. |
| Model + proofs hash | `3e4ba194275e1cdf…` (sha256 over Model*.lean, Proofs*.lean) |
| Catalog | euclid-obligations 0.2.0, `1549c5ddc5fa1839…`; solana-flash-guard @ 244ada1 |
| Permitted axioms | propext, Quot.sound, Classical.choice |
| Judge | `lake comparator` accepted, **not sandboxed**, 2026-12-14T00:35:55.411Z — Lean (version 4.37.0-nightly-2026-11-17, arm64-apple-darwin24.6.0, commit 55069db87ef1cff027fd59149f022e63d6c5f1cf, Release) |

**Summary:** 3 disproved, 2 proved, 9 open, 10 not applicable, 0 of 23 catalog theorems not assessed.

> Every verdict below is a statement about the Lean model in `Model*.lean`. Whether that model matches the source is established only by the source map at the end of this document, which no tool checks.

## Disproved — exploit witnesses

| Theorem | Property | Status | Bindings | Witness |
| --- | --- | --- | --- | --- |
| FEE-01 | Every nonzero trade pays a nonzero fee | DISPROVED (kernel replay, unsandboxed) | valid := `Model.valid`, fee := `Model.withdrawFee` | `Proofs.fee_can_be_zero` |
| RT-01 [any_state] | A round trip never returns more than was put in | DISPROVED (kernel replay, unsandboxed) | valid := `Model.valid`, roundTrip := `Model.depositThenWithdraw` | `Proofs.round_trip_profit_when_empty` |
| SHR-01 | A deposit that mints zero shares takes zero assets | DISPROVED (kernel replay, unsandboxed) | valid := `Model.valid`, minted := `Model.mintedShares`, taken := `Model.assetsTaken` | `Proofs.zero_share_theft` |

## Proved

| Theorem | Property | Status | Bindings | Proof |
| --- | --- | --- | --- | --- |
| FEE-02 | The fee never exceeds the amount | PROVED (kernel replay, unsandboxed) | valid := `Model.valid`, fee := `Model.withdrawFee` | `Proofs.fee_bounded` |
| RT-01 [nonempty] | A round trip never returns more than was put in | PROVED (kernel replay, unsandboxed) | valid := `Model.validNonEmpty`, roundTrip := `Model.depositThenWithdraw` | `Proofs.round_trip_no_profit` |

## Open

| Theorem | Property | Status | Bindings | Reason |
| --- | --- | --- | --- | --- |
| ACC-01 | Closed-system transitions conserve total lamports / token balances | OPEN | — | No step function / AtomicSystem / FlashLoanSystem instance is modelled in this example. |
| AUTH-01 | Privileged instructions require both the expected authority and a valid signer | OPEN | — | Account and signer validation is omitted from this arithmetic-only example model. |
| FL-01 | No same-slot bundle lowers protocol equity | OPEN | — | No step function / AtomicSystem / FlashLoanSystem instance is modelled in this example. |
| FL-02 | No same-slot bundle raises attacker net wealth | OPEN | — | No step function / AtomicSystem / FlashLoanSystem instance is modelled in this example. |
| FL-03 | No same-slot bundle lowers signed protocol solvency | OPEN | — | No step function / AtomicSystem / FlashLoanSystem instance is modelled in this example. |
| INV-01 | A named invariant holds at every instruction boundary | OPEN | — | No step function / AtomicSystem / FlashLoanSystem instance is modelled in this example. |
| MATH-01 | Successful arithmetic results stay within the integer bit-width bound | OPEN | — | u64 cast bounds and overflow reverts are omitted from this Nat-based example model. |
| RT-02 | A state-mutating round trip never returns more than was put in | OPEN | — | No separate stateful two-leg (legIn/legOut) wrapper is modelled; see RT-01. |
| SHR-02 | Deposit + donate + redeem never returns more than stake + donation | OPEN | — | The donate-then-redeem leg is not modelled in this example. |

## Not applicable (agent's judgement, unverified)

| Theorem | Property | Status | Bindings | Reason |
| --- | --- | --- | --- | --- |
| CYC-01 | No swap route that returns to its starting asset is profitable | NOT APPLICABLE | — | toy-vault reads no oracle or second rate, pays no rewards, routes no swaps and carries no pending loss. |
| CYC-02 | No swap cycle is profitable in any valid protocol state | NOT APPLICABLE | — | toy-vault reads no oracle or second rate, pays no rewards, routes no swaps and carries no pending loss. |
| ORC-01 | A relied-on value is capped independently of attacker-controlled state | NOT APPLICABLE | — | toy-vault reads no oracle or second rate, pays no rewards, routes no swaps and carries no pending loss. |
| ORC-02 | Inflow pricing never exceeds the live or the cached rate | NOT APPLICABLE | — | toy-vault reads no oracle or second rate, pays no rewards, routes no swaps and carries no pending loss. |
| ORC-03 | Outflow pricing is never below the live or the cached rate | NOT APPLICABLE | — | toy-vault reads no oracle or second rate, pays no rewards, routes no swaps and carries no pending loss. |
| ORC-04 | Accepted prices are not from the future and not older than maxStale slots | NOT APPLICABLE | — | toy-vault reads no oracle or second rate, pays no rewards, routes no swaps and carries no pending loss. |
| ORC-05 | Stateful/fallible inflow and outflow rates are conservative when accepted | NOT APPLICABLE | — | toy-vault reads no oracle or second rate, pays no rewards, routes no swaps and carries no pending loss. |
| ORC-06 | Accepted prices obey each feed's configured maxStale bound | NOT APPLICABLE | — | toy-vault reads no oracle or second rate, pays no rewards, routes no swaps and carries no pending loss. |
| SET-01 | Withdrawals pay at most their pro-rata slice of net equity | NOT APPLICABLE | — | toy-vault reads no oracle or second rate, pays no rewards, routes no swaps and carries no pending loss. |
| SLT-01 | Claims / votes / exits only strictly after the entry slot | NOT APPLICABLE | — | toy-vault reads no oracle or second rate, pays no rewards, routes no swaps and carries no pending loss. |

## Model ↔ source map

| Lean | Source | Note |
| --- | --- | --- |
| `Model.Vault` | examples/toy-vault/program/src/lib.rs:50-54 | totalAssets is the live vault_ata balance read on lines 18 and 35 |
| `Model.valid` | examples/toy-vault/program/src/lib.rs:53 | fee_bps < 10_000, enforced at initialize |
| `Model.mintedShares` | examples/toy-vault/program/src/lib.rs:21-25 | floor division; the source has no zero-share check |
| `Model.assetsTaken` | examples/toy-vault/program/src/lib.rs:28 | transfer of the full `assets` regardless of shares |
| `Model.grossOut` | examples/toy-vault/program/src/lib.rs:39 |  |
| `Model.withdrawFee` | examples/toy-vault/program/src/lib.rs:40 | floor-rounded fee |
| `Model.netOut` | examples/toy-vault/program/src/lib.rs:41 |  |

## Assumptions and omissions

- **assumption** `Model.validNonEmpty` — RT-01 [nonempty] covers only vaults with shares > 0 and balance > 0; the complement is covered by RT-01 [any_state]
- **omission** `u64 / u128 overflow` — amounts are Nat; the u128 intermediates cannot overflow for u64 inputs, and the final `as u64` casts are not modelled (examples/toy-vault/program/src/lib.rs)
- **omission** `total_assets == 0 division panic` — when total_shares > 0 and total_assets = 0, Rust panics on `/ 0` whereas Lean `mulDivFloor` returns 0; none of the modelled theorems rely on that case (examples/toy-vault/program/src/lib.rs:24)
- **omission** `account validation` — signer / owner / PDA checks are outside this model (examples/toy-vault/program/src/lib.rs)

## Reproduce

```bash
rm -rf .lake deps/*/.lake   # comparator wants a clean build
lake comparator             # Linux with bubblewrap; reads comparator.json
```

`Challenge.lean` holds the statements, `Solution.lean` points each at its proof in `Proofs*.lean`.
