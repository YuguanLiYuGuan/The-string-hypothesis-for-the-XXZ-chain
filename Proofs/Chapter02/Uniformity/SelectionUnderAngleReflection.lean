import AFQAngle

/-! Proposition 2.3 under the staggered conjugation. At resonance
all columns use the same perturbation sequence after one common
finite truncation. The angle limit precedes the boundary limit. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open scoped Topology ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {per : Bool} {L M k s : ℕ} {t b d : ℝ}
  {V : Frame L M} {f : Values L M} {q : Coeff L M}
open scoped Real
open XXZ.AnnalsGibbs.TBA.Bridge.Lines

theorem flipped_boundary (a : ℂ) (ha : a * a = 1) (hks : k ≤ s)
    (h : BoundaryLimit per L M t b d (fun x => Nonresonant per L k s t x d ∧ x ≠ b) V q)
    {j : Sector L M → Fin (M+1)} (hj : ∀ i, flipQ per (q i) (j i) ≠ 0) :
    BoundaryLimit per L M (π-t) (flipField per L b) (-d)
      (fun x => Nonresonant per L (s-k) s (π-t) x (-d) ∧ x ≠ flipField per L b)
      (flipFrame a ha V) (fun i => normalize (reflectedCoeffs per j q i)) := by
  obtain ⟨p,B,g,c,hp,hp',hg,hB,hc⟩ := h
  have lim (i : Sector L M) := chart_limit (flipQ_continuous per) (flipQ_smul per)
    (fun n => coeff_ne (((hg n).fixed i).2)) (hc i) (hj i)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr fun i => (lim i).1)
  let m := fun n => n+N
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat N
  have hh : Continuous (flipField per L) := by
    unfold flipField
    split <;> fun_prop
  refine ⟨fun n => flipField per L (p (m n)),fun n => flipFrame a ha (B (m n)),
    fun n => reflectedValues per (g (m n)),fun n => reflectedCoeffs per j (c (m n)),
    (hh.tendsto b).comp (hp.comp hm),?_,?_,?_,?_⟩
  · intro n
    refine ⟨(flip_nonres (L:=L) hks per t _ d).mp (hp' (m n)).1,?_⟩
    cases per <;> simpa [flipField] using (hp' (m n)).2
  · intro n
    exact flipAtAngle a ha (hg (m n)) (hN (m n) (Nat.le_add_left N n))
  · intro i
    exact (flipFrame_tendsto a ha (hB i)).comp hm
  · intro i
    exact (lim i).2.comp hm

theorem flip_prescribed (a : ℂ) (ha : a * a = 1) (hks : k ≤ s)
    (hn : sinh (I*t) ≠ 0) (h : Prescribed per L M k s t b d V f q) :
    ∃ f' q', Prescribed per L M (s-k) s (π-t) (flipField per L b) (-d)
      (flipFrame a ha V) f' q' ∧
      ∀ i, ∃ A : ℂ, A ≠ 0 ∧ q' i = A • flipQ per (q i) := by
  have hne (i : Sector L M) : flipQ per (q i) ≠ 0 :=
    coeff_ne (flipQ_solution ((h.fixed hn i).2))
  choose j hj using fun i => Function.ne_iff.mp (hne i)
  change ∀ i, flipQ per (q i) (j i) ≠ 0 at hj
  have he := flip_nonres (L:=L) hks per t b d
  by_cases hr : Nonresonant per L k s t b d
  · refine ⟨_,_,⟨fun _ => flipAtAngle a ha (h.1 hr) hj,fun h' => (h' (he.mp hr)).elim⟩,
      fun i => ⟨_, inv_ne_zero (hj i),rfl⟩⟩
  · refine ⟨_,_,⟨fun h' => (hr (he.mpr h')).elim,
      fun _ => ⟨flipped_boundary a ha hks (h.2 hr).1 hj,rfl⟩⟩,?_⟩
    intro i
    have hi : (‖chartAt (j i) (flipQ per (q i))‖:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (chart_ne (hj i)))
    exact ⟨_,mul_ne_zero (inv_ne_zero hi) (inv_ne_zero (hj i)),smul_smul ..⟩

#print axioms flip_prescribed
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
