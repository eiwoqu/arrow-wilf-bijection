import FixedPointTransfer.Assembly

set_option autoImplicit false

namespace FixedPointTransfer

open D5.S3.Combinatorics.ArrowWilfDefs

/-- Flattening the two bookkeeping subtypes changes no permutation or predicate. -/
def avoidersSubtypeEquiv (n : ℕ) (ν : List ℕ) (H : List (ℕ × ℕ)) (k : ℕ) :
    ↥(avoiders n ν H k) ≃ {p : PermutationWord n // ¬ Contains ν H k p.val} where
  toFun p := ⟨⟨p.val, p.property.1⟩, p.property.2⟩
  invFun p := ⟨p.val.val, p.val.property, p.property⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv p := by apply Subtype.ext; apply Subtype.ext; rfl

/-- The concrete single-letter construction gives an equivalence of the exact
    public `avoiders` sets, for every `n`, including the empty permutation. -/
noncomputable def singleLetterAvoidersEquiv (n : ℕ) :
    ↥(avoiders n [1, 2] [(3, 3)] 3) ≃ ↥(avoiders n [2, 3] [(1, 1)] 3) :=
  (avoidersSubtypeEquiv n [1, 2] [(3, 3)] 3).trans
    ((arrowAvoidanceEquiv n).trans (avoidersSubtypeEquiv n [2, 3] [(1, 1)] 3).symm)

/-- Cardinal equality is a consequence of the proved concrete equivalence. -/
theorem singleLetter_ncard (n : ℕ) :
    (avoiders n [1, 2] [(3, 3)] 3).ncard = (avoiders n [2, 3] [(1, 1)] 3).ncard :=
  Set.ncard_congr' (singleLetterAvoidersEquiv n)

/-- The unchanged public C2 claim, proved by the single-letter transfer.
    This theorem does not invoke the prior project's result or its counting formulas. -/
theorem c2_single_letter_result : claim := by
  intro n _
  exact singleLetter_ncard n

#print axioms singleLetterAvoidersEquiv
#print axioms singleLetter_ncard
#print axioms c2_single_letter_result

end FixedPointTransfer
