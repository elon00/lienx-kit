import LeanVerify.Invariants
namespace LeanVerify
theorem lienx_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : lienx_kitMint st amt val = none := by
  simp [lienx_kitMint, hLock]

theorem lienx_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * lienx_kitUnitCostWei) : lienx_kitMint st amt val = none := by
  unfold lienx_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem lienx_kit_zero_owner_rejected (st : ContractState) :
    lienx_kitAcceptOwner st 0 = none := by
  simp [lienx_kitAcceptOwner]
end LeanVerify
