import FixedPointTransfer.Semantics

set_option autoImplicit false

namespace FixedPointTransfer

open D5.S3.Combinatorics.ArrowWilfDefs

/-- Adding the same natural number to every letter preserves and reflects
    decreasingness. This is a statement about literal subwords, not counts. -/
theorem decreasing_map_add_iff (w : List ℕ) (b : ℕ) :
    Decreasing (w.map (fun a => a + b)) ↔ Decreasing w := by
  constructor
  · intro h a c hac hsub
    apply h (a + b) (c + b) (by omega)
    simpa using hsub.map (fun x => x + b)
  · intro h a c hac hsub
    have ha : a ∈ w.map (fun x => x + b) := hsub.subset (by simp)
    have hc : c ∈ w.map (fun x => x + b) := hsub.subset (by simp)
    rcases List.mem_map.mp ha with ⟨x, hx, hxa⟩
    rcases List.mem_map.mp hc with ⟨y, hy, hyc⟩
    subst a
    subst c
    apply h x y (by omega)
    have hback := hsub.map (fun z => z - b)
    simpa [List.map_map, Function.comp_def] using hback

/-- The exact logical bridge required by Theorem 3 of the local manuscript.
    It consumes its literal subword equation and proved extremal facts; no
    cardinal identity or inverse law is assumed here. -/
theorem original_avoidance_transfer {p ρ : List ℕ} {m b : ℕ}
    (hmax : IsMaxFixed p m) (hmin : IsMinFixed ρ b)
    (hword : ρ.filter (fun a => decide (b < a)) =
      (p.filter (fun a => decide (a < m))).map (fun a => a + b)) :
    (¬ Contains [1, 2] [(3, 3)] 3 p) ↔
      (¬ Contains [2, 3] [(1, 1)] 3 ρ) := by
  rw [avoids_twelve_iff_below_max hmax,
    avoids_twenty_three_iff_above_min hmin, hword, decreasing_map_add_iff]

/-- The fixed-point-free branch of the manuscript's global construction also
    preserves avoidance, independently of how the fixed-point branch is built. -/
theorem original_avoidance_transfer_no_fixed {p ρ : List ℕ}
    (hp : ∀ f, ¬ IsFixed p f) (hρ : ∀ f, ¬ IsFixed ρ f) :
    (¬ Contains [1, 2] [(3, 3)] 3 p) ↔
      (¬ Contains [2, 3] [(1, 1)] 3 ρ) := by
  exact iff_of_true (avoids_twelve_of_no_fixed hp) (avoids_twenty_three_of_no_fixed hρ)

end FixedPointTransfer
