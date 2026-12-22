import FixedPointTransfer.Local
import FixedPointTransfer.MinimumConstruction
import FixedPointTransfer.Relabel
import FixedPointTransfer.Global

set_option autoImplicit false

namespace FixedPointTransfer

universe u v

/-- Restrict an already proved equivalence using a proved invariant. -/
def restrictEquiv {α : Type u} {β : Type v} (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) (h : ∀ a, Q (e a) ↔ P a) :
    {a // P a} ≃ {b // Q b} where
  toFun a := ⟨e a.val, (h a.val).mpr a.property⟩
  invFun b := ⟨e.symm b.val, (h (e.symm b.val)).mp (by simpa using b.property)⟩
  left_inv a := by apply Subtype.ext; exact e.symm_apply_apply a.val
  right_inv b := by apply Subtype.ext; exact e.apply_symm_apply b.val

def SourceLayer (n m : ℕ) :=
  {p : SourceMax m // p.val.Perm (List.range' 1 n)}

def TargetLayer (n b : ℕ) :=
  {p : TargetMin b // p.val.Perm (List.range' 1 n)}

def SourceResidualLayer (n m : ℕ) :=
  {w : ResidualX m // w.val.Perm ((List.range' 1 n).erase m)}

def TargetResidualLayer (n b : ℕ) :=
  {w : ResidualY b // w.val.Perm ((List.range' 1 n).erase b)}

def XLayer (n m : ℕ) :=
  {w : XWord m // w.val.Perm ((List.range' 1 n).erase m)}

def YLayer (n m : ℕ) :=
  {w : YWord m // w.val.Perm ((List.range' 1 n).erase m)}

theorem mem_labels {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) : m ∈ List.range' 1 n := by
  apply List.mem_range'.mpr
  exact ⟨m - 1, by omega, by omega⟩

def sourceEraseLayerEquiv (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    SourceLayer n m ≃ SourceResidualLayer n m :=
  restrictEquiv (maximumEraseEquiv m) _ _
    (fun p => maximumEraseEquiv_perm m p (List.range' 1 n) (mem_labels hm1 hmn))

def targetEraseLayerEquiv (n b : ℕ) (hb1 : 1 ≤ b) (hbn : b ≤ n) :
    TargetLayer n b ≃ TargetResidualLayer n b :=
  restrictEquiv (minimumEraseEquiv b) _ _
    (fun p => minimumEraseEquiv_perm b p (List.range' 1 n) (mem_labels hb1 hbn))

/-- Residual source and local source are the same literal words. The deleted
    pivot is excluded by the retained finite label set. -/
def residualXLayerEquiv (n m : ℕ) : SourceResidualLayer n m ≃ XLayer n m where
  toFun w := ⟨⟨w.val.val, w.val.property.1, by
    intro a hma ha
    by_cases heq : a = m
    · subst a
      exact w.val.property.2.1 (singletonAt_mem ha)
    · exact w.val.property.2.2 a (Nat.lt_of_le_of_ne hma (Ne.symm heq)) ha⟩, w.property⟩
  invFun w := ⟨⟨w.val.val, w.val.property.1, by
    intro hm
    have hmlabel : m ∈ (List.range' 1 n).erase m := w.property.mem_iff.mp hm
    exact (List.nodup_range' (s := 1) (n := n)).not_mem_erase hmlabel,
    fun a hma => w.val.property.2 a (Nat.le_of_lt hma)⟩, w.property⟩
  left_inv w := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv w := by apply Subtype.ext; apply Subtype.ext; rfl

noncomputable def localLayerEquiv (n m : ℕ) : XLayer n m ≃ YLayer n m :=
  restrictEquiv (localEquiv m) _ _ (by
    intro w
    constructor
    · intro h
      exact (localEquiv_perm m w).trans h
    · intro h
      exact (localEquiv_perm m w).symm.trans h)

/-- All three literal stages of the manuscript, at a fixed maximum `m` and
    corresponding minimum `n+1-m`, on exactly the labels `1,...,n`. -/
noncomputable def fixedParameterEquiv (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    SourceLayer n m ≃ TargetLayer n (n + 1 - m) := by
  have hb1 : 1 ≤ n + 1 - m := by omega
  have hbn : n + 1 - m ≤ n := by omega
  exact (sourceEraseLayerEquiv n m hm1 hmn).trans
    ((residualXLayerEquiv n m).trans
      ((localLayerEquiv n m).trans
        ((relabelYEquiv n m hm1 hmn).trans
          (targetEraseLayerEquiv n (n + 1 - m) hb1 hbn).symm)))

/-- The three stages retain the source low subword literally, with the final
    prescribed additive relabeling. -/
theorem fixedParameterEquiv_high_subword (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (s : SourceLayer n m) :
    (fixedParameterEquiv n m hm1 hmn s).val.val.filter
      (fun x => decide (n + 1 - m < x)) =
      (s.val.val.filter (fun x => decide (x < m))).map (fun x => n + 1 - m + x) := by
  let r1 := sourceEraseLayerEquiv n m hm1 hmn s
  let r2 := residualXLayerEquiv n m r1
  let r3 := localLayerEquiv n m r2
  let r4 := relabelYEquiv n m hm1 hmn r3
  have hb1 : 1 ≤ n + 1 - m := by omega
  have hbn : n + 1 - m ≤ n := by omega
  change ((targetEraseLayerEquiv n (n + 1 - m) hb1 hbn).symm r4).val.val.filter
    (fun x => decide (n + 1 - m < x)) = _
  calc
    _ = r4.val.val.filter (fun x => decide (n + 1 - m < x)) :=
      minimumInsert_preserves_high _ r4.val
    _ = (r3.val.val.filter (fun x => decide (x < m))).map (fun x => n + 1 - m + x) :=
      relabelYEquiv_high_subword n m hm1 hmn r3
    _ = (r2.val.val.filter (fun x => decide (x < m))).map (fun x => n + 1 - m + x) := by
      change (((localEquiv m r2.val).val).filter (fun x => decide (x < m))).map
        (fun x => n + 1 - m + x) = _
      exact congrArg (List.map (fun x => n + 1 - m + x))
        (localEquiv_low_subword m r2.val).symm
    _ = (s.val.val.filter (fun x => decide (x < m))).map (fun x => n + 1 - m + x) := by
      change (((maximumEraseEquiv m s.val).val).filter (fun x => decide (x < m))).map
        (fun x => n + 1 - m + x) = _
      exact congrArg (List.map (fun x => n + 1 - m + x))
        (maximumEraseEquiv_preserves_low m s.val)

/-- Actual permutation words, before imposing either arrow-avoidance condition. -/
def PermutationWord (n : ℕ) := {p : List ℕ // p.Perm (List.range' 1 n)}

def NoFixed (p : List ℕ) : Prop := ∀ a, ¬ IsFixed p a

theorem PermutationWord.nodup {n : ℕ} (p : PermutationWord n) : p.val.Nodup :=
  p.property.nodup_iff.mpr (List.nodup_range' (s := 1) (n := n))

theorem fixed_label_bounds {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n))
    {a : ℕ} (ha : IsFixed p a) : 1 ≤ a ∧ a ≤ n := by
  have hamem := hp.mem_iff.mp ha.1
  obtain ⟨i, hi, heq⟩ := List.mem_range'.mp hamem
  simp only [Nat.one_mul] at heq
  omega

/-- The global graph joins the no-fixed identity branch to the fixed-parameter
    equivalences. It has no supplied inverse or bijectivity assumptions. -/
def GlobalTransferGraph (n : ℕ) (p q : List ℕ) : Prop :=
  (p = q ∧ p.Perm (List.range' 1 n) ∧ NoFixed p) ∨
  ∃ (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) (s : SourceLayer n m),
    p = s.val.val ∧ q = (fixedParameterEquiv n m hm1 hmn s).val.val

theorem GlobalTransferGraph.source_perm {n : ℕ} {p q : List ℕ}
    (h : GlobalTransferGraph n p q) : p.Perm (List.range' 1 n) := by
  rcases h with ⟨_, hp, _⟩ | ⟨m, hm1, hmn, s, rfl, _⟩
  · exact hp
  · exact s.property

theorem GlobalTransferGraph.target_perm {n : ℕ} {p q : List ℕ}
    (h : GlobalTransferGraph n p q) : q.Perm (List.range' 1 n) := by
  rcases h with ⟨rfl, hp, _⟩ | ⟨m, hm1, hmn, s, _, rfl⟩
  · exact hp
  · exact (fixedParameterEquiv n m hm1 hmn s).property

/-- Forward totality reads the actual largest fixed point. -/
theorem GlobalTransferGraph.exists_forward {n : ℕ} {p : List ℕ}
    (hp : p.Perm (List.range' 1 n)) : ∃ q, GlobalTransferGraph n p q := by
  classical
  by_cases hNo : NoFixed p
  · exact ⟨p, Or.inl ⟨rfl, hp, hNo⟩⟩
  · have hsome : ∃ a, IsFixed p a := by
      apply Classical.byContradiction
      intro hnone
      exact hNo (fun a ha => hnone ⟨a, ha⟩)
    obtain ⟨m, hm⟩ := exists_max_fixed hsome
    obtain ⟨hm1, hmn⟩ := fixed_label_bounds hp hm.1
    let s : SourceLayer n m := ⟨⟨p, hp.nodup_iff.mpr (List.nodup_range' (s := 1) (n := n)), hm⟩, hp⟩
    exact ⟨(fixedParameterEquiv n m hm1 hmn s).val.val,
      Or.inr ⟨m, hm1, hmn, s, rfl, rfl⟩⟩

/-- Backward totality reads the actual smallest fixed point and recovers `m`. -/
theorem GlobalTransferGraph.exists_backward {n : ℕ} {q : List ℕ}
    (hq : q.Perm (List.range' 1 n)) : ∃ p, GlobalTransferGraph n p q := by
  classical
  by_cases hNo : NoFixed q
  · exact ⟨q, Or.inl ⟨rfl, hq, hNo⟩⟩
  · have hsome : ∃ a, IsFixed q a := by
      apply Classical.byContradiction
      intro hnone
      exact hNo (fun a ha => hnone ⟨a, ha⟩)
    obtain ⟨b, hb⟩ := exists_min_fixed hsome
    obtain ⟨hb1, hbn⟩ := fixed_label_bounds hq hb.1
    let m := n + 1 - b
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hmn : m ≤ n := by dsimp [m]; omega
    have hbm : n + 1 - m = b := by dsimp [m]; omega
    let t : TargetLayer n (n + 1 - m) :=
      ⟨⟨q, hq.nodup_iff.mpr (List.nodup_range' (s := 1) (n := n)), by simpa [hbm] using hb⟩, hq⟩
    let s := (fixedParameterEquiv n m hm1 hmn).symm t
    refine ⟨s.val.val, Or.inr ⟨m, hm1, hmn, s, rfl, ?_⟩⟩
    have heq := (fixedParameterEquiv n m hm1 hmn).apply_symm_apply t
    exact congrArg (fun r : TargetLayer n (n + 1 - m) => r.val.val) heq.symm

theorem GlobalTransferGraph.left_unique {n : ℕ} {p r q : List ℕ}
    (h : GlobalTransferGraph n p q) (k : GlobalTransferGraph n r q) : p = r := by
  rcases h with ⟨rfl, hp, hNo⟩ | ⟨m, hm1, hmn, s, rfl, rfl⟩
  · rcases k with ⟨rfl, _, _⟩ | ⟨l, hl1, hln, t, rfl, rfl⟩
    · rfl
    · exact False.elim (hNo _ (fixedParameterEquiv n l hl1 hln t).val.property.2.1)
  · rcases k with ⟨rfl, _, hNo⟩ | ⟨l, hl1, hln, t, rfl, heq⟩
    · exact False.elim (hNo _ (fixedParameterEquiv n m hm1 hmn s).val.property.2.1)
    · have hs := (fixedParameterEquiv n m hm1 hmn s).val.property.2
      have ht := (fixedParameterEquiv n l hl1 hln t).val.property.2
      have hb1 : n + 1 - m ≤ n + 1 - l := hs.2 _ (heq.symm ▸ ht.1)
      have hb2 : n + 1 - l ≤ n + 1 - m := ht.2 _ (heq ▸ hs.1)
      have hml : m = l := by omega
      subst l
      have hst : fixedParameterEquiv n m hm1 hmn s = fixedParameterEquiv n m hl1 hln t := by
        apply Subtype.ext
        apply Subtype.ext
        exact heq
      have hst' : s = t := (fixedParameterEquiv n m hm1 hmn).injective hst
      exact congrArg (fun r : SourceLayer n m => r.val.val) hst'

theorem GlobalTransferGraph.right_unique {n : ℕ} {p q r : List ℕ}
    (h : GlobalTransferGraph n p q) (k : GlobalTransferGraph n p r) : q = r := by
  rcases h with ⟨rfl, hp, hNo⟩ | ⟨m, hm1, hmn, s, rfl, rfl⟩
  · rcases k with ⟨rfl, _, _⟩ | ⟨l, hl1, hln, t, rfl, rfl⟩
    · rfl
    · exact False.elim (hNo _ t.val.property.2.1)
  · rcases k with ⟨rfl, _, hNo⟩ | ⟨l, hl1, hln, t, heq, rfl⟩
    · exact False.elim (hNo _ s.val.property.2.1)
    · have hml : m = l := Nat.le_antisymm
        (t.val.property.2.2 _ (heq ▸ s.val.property.2.1))
        (s.val.property.2.2 _ (heq.symm ▸ t.val.property.2.1))
      subst l
      have hst : s = t := by apply Subtype.ext; apply Subtype.ext; exact heq
      exact congrArg (fun r : SourceLayer n m =>
        (fixedParameterEquiv n m hm1 hmn r).val.val) hst

noncomputable def globalForward {n : ℕ} (p : PermutationWord n) : PermutationWord n := by
  let q := Classical.choose (GlobalTransferGraph.exists_forward p.property)
  have hq : GlobalTransferGraph n p.val q := Classical.choose_spec
    (GlobalTransferGraph.exists_forward p.property)
  exact ⟨q, hq.target_perm⟩

noncomputable def globalBackward {n : ℕ} (q : PermutationWord n) : PermutationWord n := by
  let p := Classical.choose (GlobalTransferGraph.exists_backward q.property)
  have hp : GlobalTransferGraph n p q.val := Classical.choose_spec
    (GlobalTransferGraph.exists_backward q.property)
  exact ⟨p, hp.source_perm⟩

theorem globalForward_graph {n : ℕ} (p : PermutationWord n) :
    GlobalTransferGraph n p.val (globalForward p).val :=
  Classical.choose_spec (GlobalTransferGraph.exists_forward p.property)

theorem globalBackward_graph {n : ℕ} (q : PermutationWord n) :
    GlobalTransferGraph n (globalBackward q).val q.val :=
  Classical.choose_spec (GlobalTransferGraph.exists_backward q.property)

/-- The manuscript's actual all-`n` fixed-point transfer, assembled from three
    independently proved stages and identity on the no-fixed branch. -/
noncomputable def globalEquiv (n : ℕ) : PermutationWord n ≃ PermutationWord n where
  toFun := globalForward
  invFun := globalBackward
  left_inv p := by
    apply Subtype.ext
    exact (globalBackward_graph (globalForward p)).left_unique (globalForward_graph p)
  right_inv q := by
    apply Subtype.ext
    exact (globalForward_graph (globalBackward q)).right_unique (globalBackward_graph q)


/-- Fixed-parameter computation agrees with the unique global graph. -/
theorem globalEquiv_of_layer (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (s : SourceLayer n m) :
    (globalEquiv n (⟨s.val.val, s.property⟩ : PermutationWord n)).val =
      (fixedParameterEquiv n m hm1 hmn s).val.val := by
  exact (globalForward_graph (⟨s.val.val, s.property⟩ : PermutationWord n)).right_unique
    (Or.inr ⟨m, hm1, hmn, s, rfl, rfl⟩)

theorem globalEquiv_of_no_fixed {n : ℕ} (p : PermutationWord n) (hNo : NoFixed p.val) :
    (globalEquiv n p).val = p.val := by
  exact (globalForward_graph p).right_unique (Or.inl ⟨rfl, p.property, hNo⟩)

open D5.S3.Combinatorics.ArrowWilfDefs

/-- The fully assembled global bijection preserves the original arrow-avoidance
    predicates; the literal subword bridge is proved, not supplied as an assumption. -/
theorem GlobalTransferGraph.avoidance {n : ℕ} {p q : List ℕ}
    (h : GlobalTransferGraph n p q) :
    (¬ Contains [1, 2] [(3, 3)] 3 p) ↔ (¬ Contains [2, 3] [(1, 1)] 3 q) := by
  rcases h with ⟨rfl, _, hNo⟩ | ⟨m, hm1, hmn, s, rfl, rfl⟩
  · exact original_avoidance_transfer_no_fixed hNo hNo
  · apply original_avoidance_transfer s.val.property.2
      (fixedParameterEquiv n m hm1 hmn s).val.property.2
    simpa only [Nat.add_comm] using fixedParameterEquiv_high_subword n m hm1 hmn s

theorem globalEquiv_avoidance (n : ℕ) (p : PermutationWord n) :
    (¬ Contains [1, 2] [(3, 3)] 3 p.val) ↔
      (¬ Contains [2, 3] [(1, 1)] 3 (globalEquiv n p).val) :=
  (globalForward_graph p).avoidance

/-- An all-`n` equivalence of the original C2 avoidance classes, implemented by
    the manuscript's single-letter transfer rather than a cardinality argument. -/
noncomputable def arrowAvoidanceEquiv (n : ℕ) :
    {p : PermutationWord n // ¬ Contains [1, 2] [(3, 3)] 3 p.val} ≃
    {q : PermutationWord n // ¬ Contains [2, 3] [(1, 1)] 3 q.val} :=
  restrictEquiv (globalEquiv n) _ _ (fun p => (globalEquiv_avoidance n p).symm)

#print axioms arrowAvoidanceEquiv

#print axioms fixedParameterEquiv
#print axioms globalEquiv

end FixedPointTransfer
