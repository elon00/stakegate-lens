import LeanVerify.Correctness
namespace LeanVerify
def stakegate_lensInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (stakegate_lensMint stakegate_lensInit 2 (2 * stakegate_lensUnitCostWei)).isSome = true := by decide
example : stakegate_lensMint { stakegate_lensInit with locked := 2 } 1 stakegate_lensUnitCostWei = none := by decide
example : stakegate_lensAcceptOwner stakegate_lensInit 0 = none := by decide
end LeanVerify
