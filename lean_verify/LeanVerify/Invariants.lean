import LeanVerify.Transitions
namespace LeanVerify
def stakegate_lensSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= stakegate_lensMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
