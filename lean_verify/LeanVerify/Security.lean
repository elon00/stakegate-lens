import LeanVerify.Invariants
namespace LeanVerify
theorem stakegate_lens_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : stakegate_lensMint st amt val = none := by
  simp [stakegate_lensMint, hLock]

theorem stakegate_lens_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * stakegate_lensUnitCostWei) : stakegate_lensMint st amt val = none := by
  unfold stakegate_lensMint
  simp [Nat.not_le_of_lt hUnder]

theorem stakegate_lens_zero_owner_rejected (st : ContractState) :
    stakegate_lensAcceptOwner st 0 = none := by
  simp [stakegate_lensAcceptOwner]
end LeanVerify
