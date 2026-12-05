import LeanVerify.Security
namespace LeanVerify
theorem lienx_kit_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : lienx_kitMint st amt val = some st') :
    st'.totalSupply <= lienx_kitMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold lienx_kitMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem lienx_kit_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : lienx_kitMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold lienx_kitMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
