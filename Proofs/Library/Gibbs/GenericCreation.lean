import AnnalsGibbs.GenericBlocks

/-! Local six-vertex matrices at vᵢ - η/2. Take r empty and a=d=1
for periodic boundaries. For open ends r is the reverse list and
the two scalar functions are the entries of the left boundary matrix. -/
noncomputable section
open Matrix Complex
namespace XXZ.AnnalsGibbs.Q.Generic.Block
variable {L : ℕ} {X : Type} [TopologicalSpace X] {x : X}
  {P Q : X → Block L} {η u a d : X → ℂ}

structure ContinuousEntries (P : X → Block L) (x : X) : Prop where
  a : ContinuousAt (fun t => (P t).A) x
  b : ContinuousAt (fun t => (P t).B) x
  c : ContinuousAt (fun t => (P t).C) x
  d : ContinuousAt (fun t => (P t).D) x

theorem ContinuousEntries.join (h : ContinuousEntries P x) (k : ContinuousEntries Q x)
    (hr : ContinuousAt η x) : ContinuousEntries (fun t => join (η t) (P t) (Q t)) x :=
  ⟨(h.a.mul k.a).add ((hr.mul hr).smul (h.b.mul k.c)),
    (h.a.mul k.b).add (h.b.mul k.d),
    (h.c.mul k.a).add (h.d.mul k.c),
    (h.d.mul k.d).add ((hr.mul hr).smul (h.c.mul k.b))⟩

theorem ContinuousEntries.ends (ha : ContinuousAt a x) (hd : ContinuousAt d x) :
    ContinuousEntries (fun t => ends L (a t) (d t)) x :=
  ⟨ha.smul continuousAt_const,continuousAt_const,continuousAt_const,hd.smul continuousAt_const⟩

theorem ContinuousEntries.site (i : Fin L) (he : ContinuousAt η x) (hu : ContinuousAt u x) :
    ContinuousEntries (fun t => site i (η t) (u t)) x := by
  have h := continuous_sinh.continuousAt.comp hu
  have h' := continuous_sinh.continuousAt.comp (hu.add he)
  have hd : Continuous (diagonal : (Finset (Fin L) → ℂ) → Op L) := continuous_id.matrix_diagonal
  refine ⟨hd.continuousAt.comp (f := fun t s => if i ∈ s then sinh (u t) else sinh (u t+η t)) ?_,
    continuousAt_const,continuousAt_const,
    hd.continuousAt.comp (f := fun t s => if i ∈ s then sinh (u t+η t) else sinh (u t)) ?_⟩
  · apply continuousAt_pi.mpr
    intro s
    by_cases hs : i ∈ s
    · simpa only [hs,ite_true] using! h
    · simpa only [hs,ite_false] using! h'
  · apply continuousAt_pi.mpr
    intro s
    by_cases hs : i ∈ s
    · simpa only [hs,ite_true] using! h'
    · simpa only [hs,ite_false] using! h

theorem ContinuousEntries.row (hp : ContinuousEntries P x) (he : ContinuousAt η x)
    {w : X → Fin L → ℂ} (hw : ∀ i, ContinuousAt (fun t => w t i) x) (l : List (Fin L)) :
    ContinuousEntries (fun t => row (η t) (w t) (P t) l) x := by
  induction l with
  | nil => exact hp
  | cons i l ih =>
    exact (ContinuousEntries.site i he (hw i)).join ih
      (continuous_sinh.continuousAt.comp he)

def creation (l r : List (Fin L)) (η u a d : ℂ) (θ : Fin L → ℂ) : Op L :=
  (row η (fun j => u - θ j)
    (join (sinh η) (ends L a d) (row η (fun j => u + θ j) (ends L 1 1) r)) l).B

theorem continuous_creation (l r : List (Fin L)) (he : ContinuousAt η x) (hu : ContinuousAt u x)
    (ha : ContinuousAt a x) (hd : ContinuousAt d x) {θ : X → Fin L → ℂ}
    (ht : ∀ i, ContinuousAt (fun t => θ t i) x) :
    ContinuousAt (fun t => creation l r (η t) (u t) (a t) (d t) (θ t)) x := by
  have hp := (ContinuousEntries.ends (x := x) (L := L)
    (a := fun _ => 1) (d := fun _ => 1) continuousAt_const continuousAt_const).row he
    (w := fun t j => u t + θ t j) (fun j => hu.add (ht j)) r
  have hq := (ContinuousEntries.ends ha hd).join hp (continuous_sinh.continuousAt.comp he)
  exact (hq.row he (w := fun t j => u t - θ t j) (fun j => hu.sub (ht j)) l).b

theorem creation_zero {l r : List (Fin L)} (hl : l.Nodup) {i : Fin L} (hi : i ∈ l)
    {θ : Fin L → ℂ} {a d : ℂ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hm : ∀ j ∈ l, j ≠ i → sinh (θ i - θ j) ≠ 0)
    (hp : ∀ j ∈ r, sinh (θ i + θ j) ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ creation l r 0 (θ i) a d θ = c • lower i := by
  have hr := (Scalars.ends (L := L) one_ne_zero one_ne_zero).row
    (u := fun j => θ i + θ j) hp
  unfold creation
  rw [sinh_zero]
  exact (row_lower ((Scalars.ends ha hd).join hr) (u := fun j => θ i - θ j)
    hl hi (sub_self _) hm).2

#print axioms ContinuousEntries.join
#print axioms ContinuousEntries.ends
#print axioms ContinuousEntries.site
#print axioms ContinuousEntries.row
#print axioms continuous_creation
#print axioms creation_zero
end XXZ.AnnalsGibbs.Q.Generic.Block
