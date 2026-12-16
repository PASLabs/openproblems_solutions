import FormalConjectures.Wikipedia.Jacobson
namespace Submission
theorem solution : type_of% @Jacobson.jacobson_conjecture_of_comm_ring := by
  intro R _ _
  have h := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := R) (Ring.jacobson R)
    (Ideal.jacobson_bot (R := R)).ge
  show (⨅ n : ℕ, Ring.jacobson R ^ n) = ⊥
  simpa using h
end Submission
