import LeanVerify.Correctness
namespace LeanVerify
def lienx_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (lienx_kitMint lienx_kitInit 2 (2 * lienx_kitUnitCostWei)).isSome = true := by decide
example : lienx_kitMint { lienx_kitInit with locked := 2 } 1 lienx_kitUnitCostWei = none := by decide
example : lienx_kitAcceptOwner lienx_kitInit 0 = none := by decide
end LeanVerify
