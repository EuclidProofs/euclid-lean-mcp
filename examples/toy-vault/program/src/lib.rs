//! toy-vault — a deliberately flawed share vault used as the Euclid example target.
//! It is NOT a deployed program. Two bugs are planted on purpose:
//!   (1) `deposit` has no `require!(shares > 0)` and prices against the live token
//!       balance, so a direct transfer ("donation") can round a victim to 0 shares.
//!   (2) `withdraw` charges a floor-rounded fee, which is 0 for small amounts.
use anchor_lang::prelude::*;
use anchor_spl::token::{self, Burn, MintTo, Transfer};

declare_id!("ToyVau1t11111111111111111111111111111111111");

pub const BPS: u128 = 10_000;

#[program]
pub mod toy_vault {
    use super::*;

    pub fn deposit(ctx: Context<Deposit>, assets: u64) -> Result<()> {
        let total_assets = ctx.accounts.vault_ata.amount as u128; // live balance
        let total_shares = ctx.accounts.vault.total_shares as u128;

        let shares = if total_shares == 0 {
            assets as u128
        } else {
            (assets as u128) * total_shares / total_assets // floor
        };
        // BUG (1): missing `require!(shares > 0, VaultError::ZeroShares)`

        token::transfer(ctx.accounts.transfer_in(), assets)?;
        token::mint_to(ctx.accounts.mint_shares(), shares as u64)?;
        ctx.accounts.vault.total_shares += shares as u64;
        Ok(())
    }

    pub fn withdraw(ctx: Context<Withdraw>, shares: u64) -> Result<()> {
        let total_assets = ctx.accounts.vault_ata.amount as u128;
        let total_shares = ctx.accounts.vault.total_shares as u128;
        require!(total_shares > 0, VaultError::Empty);

        let gross = (shares as u128) * total_assets / total_shares; // floor
        let fee = gross * (ctx.accounts.vault.fee_bps as u128) / BPS; // BUG (2): floor fee
        let net = gross - fee;

        token::burn(ctx.accounts.burn_shares(), shares)?;
        token::transfer(ctx.accounts.transfer_out(), net as u64)?;
        ctx.accounts.vault.total_shares -= shares;
        Ok(())
    }
}

#[account]
pub struct Vault {
    pub total_shares: u64,
    pub fee_bps: u16, // constrained < 10_000 at initialize
}
// Accounts structs and CPI helpers omitted for brevity.
