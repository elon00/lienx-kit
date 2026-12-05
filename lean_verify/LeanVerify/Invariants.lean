import LeanVerify.Transitions
namespace LeanVerify
def lienx_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= lienx_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
