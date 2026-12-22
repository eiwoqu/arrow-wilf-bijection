import FixedPointTransfer.Assembly

set_option autoImplicit false

namespace FixedPointTransfer

/-- The manuscript's strong theorem, with all parameters read from the input.
    Fixed points are those of inverse Foata, by the definition of `IsMaxFixed`.
    No property of the output is an assumed hypothesis. -/
theorem globalEquiv_strong (n : ℕ) (p : PermutationWord n) (m : ℕ)
    (hm : IsMaxFixed p.val m) :
    IsMinFixed (globalEquiv n p).val (n + 1 - m) ∧
      (globalEquiv n p).val.filter (fun x => decide (n + 1 - m < x)) =
        (p.val.filter (fun x => decide (x < m))).map (fun x => n + 1 - m + x) := by
  obtain ⟨hm1, hmn⟩ := fixed_label_bounds p.property hm.1
  let s : SourceLayer n m := ⟨⟨p.val, p.nodup, hm⟩, p.property⟩
  have heq := globalEquiv_of_layer n m hm1 hmn s
  change (globalEquiv n p).val = _ at heq
  rw [heq]
  exact ⟨(fixedParameterEquiv n m hm1 hmn s).val.property.2,
    fixedParameterEquiv_high_subword n m hm1 hmn s⟩

/-- The verified forward and inverse operations are genuine mutual inverses
    on every permutation word, including the empty word. -/
theorem globalEquiv_inverse (n : ℕ) :
    (∀ p : PermutationWord n, (globalEquiv n).symm (globalEquiv n p) = p) ∧
    (∀ q : PermutationWord n, globalEquiv n ((globalEquiv n).symm q) = q) :=
  ⟨(globalEquiv n).symm_apply_apply, (globalEquiv n).apply_symm_apply⟩

/-- The strong literal-word equality transfers any property invariant under
    translation of labels. This is the abstract consequence; no assertion of
    an already formalized general arrow-pattern API is made here. -/
theorem globalEquiv_word_property (Q : List ℕ → Prop)
    (hQ : ∀ (w : List ℕ) (b : ℕ), Q (w.map (fun x => b + x)) ↔ Q w)
    (n : ℕ) (p : PermutationWord n) (m : ℕ) (hm : IsMaxFixed p.val m) :
    Q ((globalEquiv n p).val.filter (fun x => decide (n + 1 - m < x))) ↔
      Q (p.val.filter (fun x => decide (x < m))) := by
  rw [(globalEquiv_strong n p m hm).2]
  exact hQ _ _

end FixedPointTransfer
