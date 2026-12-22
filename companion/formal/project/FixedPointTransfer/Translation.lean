import FixedPointTransfer.Defs

set_option autoImplicit false

namespace FixedPointTransfer

theorem nextHigher_map_add_iff (a m : ℕ) (w : List ℕ) :
    nextHigher (a + m) (w.map (fun x => x + m)) ↔ nextHigher a w := by
  cases w with
  | nil => simp
  | cons x w => simp

/-- Translation preserves and reflects singleton record blocks at their translated labels. -/
theorem singletonAt_map_add_iff (a m : ℕ) (w : List ℕ) :
    singletonAt (a + m) (w.map (fun x => x + m)) ↔ singletonAt a w := by
  induction w with
  | nil => simp
  | cons x w ih =>
      simp only [List.map_cons, singletonAt_cons]
      rw [nextHigher_map_add_iff, ih]
      simp

/-- Translation preserves absence of all singleton blocks. -/
theorem noSingleton_map_add_iff (w : List ℕ) (m : ℕ) :
    (∀ a, ¬ singletonAt a (w.map (fun x => x + m))) ↔
      ∀ a, ¬ singletonAt a w := by
  constructor
  · intro h a ha
    exact h (a + m) ((singletonAt_map_add_iff a m w).mpr ha)
  · intro h a ha
    have hamem := singletonAt_mem ha
    rcases List.mem_map.mp hamem with ⟨x, hx, hxa⟩
    subst a
    exact h x ((singletonAt_map_add_iff x m w).mp ha)

/-- Subtracting a common lower bound preserves absence of all singleton blocks. -/
theorem noSingleton_map_sub_iff (w : List ℕ) (m : ℕ) (h : ∀ x ∈ w, m ≤ x) :
    (∀ a, ¬ singletonAt a (w.map (fun x => x - m))) ↔
      ∀ a, ¬ singletonAt a w := by
  have hround : (w.map (fun x => x - m)).map (fun x => x + m) = w := by
    rw [List.map_map]
    calc
      _ = w.map (fun x => x) := List.map_congr_left (fun x hx => Nat.sub_add_cancel (h x hx))
      _ = w := List.map_id' w
  have hc := noSingleton_map_add_iff (w.map (fun x => x - m)) m
  rw [hround] at hc
  exact hc.symm

end FixedPointTransfer
