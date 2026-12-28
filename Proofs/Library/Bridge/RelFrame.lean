import Bridge.RelLocal

/-!
Analytic orthonormal frames of eigenvectors, and Rellich's theorem near a point.

A(t) is an analytic family of normal operators and P(t) an analytic family of projections that commutes with A(t).

* `frames`: if every nonzero P of this kind contains an analytic unit eigenvector of A, then every P has an analytic orthonormal
  frame w_1, ..., w_n of eigenvectors with analytic eigenvalues, P = Σ |w_i⟩⟨w_i|.  Induction on the rank of P at one point: the
  projection on the eigenvector is subtracted.  The statement is used twice, near a point and on an interval; the filter l stands
  for the neighbourhoods of the point or for the points of the interval.
* `local_frames`: the frame near a point, from `local_step`.
* `part B P z` is the eigenspace of B for z inside the range of P.  `local_values`: near x the numbers z for which
  `part (A t) (P t) z` is not zero are the values of finitely many analytic functions.  `local_part`: for an analytic function
  z the projection on `part (A t) (P t) (z t)` agrees for t ≠ x near x with a family that is analytic at x.
-/

noncomputable section
open Filter Topology
open InnerProductSpace (rankOne)
open scoped InnerProductSpace

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {x : ℝ}
  {A P : ℝ → E →L[ℂ] E}

omit [CompleteSpace E] in
/-- The sum of the projections on the lines of w_i maps v to Σ ⟪w_i, v⟫ w_i. -/
theorem sum_rankOne {n : ℕ} {w : Fin n → E} (v : E) : (∑ i, rankOne ℂ (w i) (w i)) v = ∑ i, ⟪w i, v⟫_ℂ • w i := by
  simp

omit [CompleteSpace E] in
/-- For an orthonormal family this sum fixes every w_i. -/
theorem sum_self {n : ℕ} {w : Fin n → E} (hw : Orthonormal ℂ w) (i : Fin n) :
    (∑ j, rankOne ℂ (w j) (w j)) (w i) = w i := by
  rw [sum_rankOne]
  simp [orthonormal_iff_ite.1 hw]

/-- **Orthonormal frames from single eigenvectors**, by induction on the rank of P at x. -/
theorem frames [FiniteDimensional ℂ E] {T : Set ℝ} {l : Filter ℝ} (hl : pure x ≤ l)
    (hn : ∀ᶠ t in l, IsStarNormal (A t))
    (hz : ∀ P : ℝ → E →L[ℂ] E, AnalyticOnNhd ℝ P T → (∀ᶠ t in l, IsStarProjection (P t)) → P x = 0 → ∀ᶠ t in l, P t = 0)
    (hs : ∀ P : ℝ → E →L[ℂ] E, AnalyticOnNhd ℝ P T → (∀ᶠ t in l, IsStarProjection (P t) ∧ Commute (A t) (P t)) →
      P x ≠ 0 → ∃ (w : ℝ → E) (a : ℝ → ℂ), AnalyticOnNhd ℝ w T ∧ AnalyticOnNhd ℝ a T ∧
        ∀ᶠ t in l, ‖w t‖ = 1 ∧ P t (w t) = w t ∧ A t (w t) = a t • w t)
    (d : ℕ) : ∀ P : ℝ → E →L[ℂ] E, Module.finrank ℂ (P x).range = d → AnalyticOnNhd ℝ P T →
      (∀ᶠ t in l, IsStarProjection (P t) ∧ Commute (A t) (P t)) →
      ∃ (n : ℕ) (w : Fin n → ℝ → E) (a : Fin n → ℝ → ℂ), (∀ i, AnalyticOnNhd ℝ (w i) T ∧ AnalyticOnNhd ℝ (a i) T) ∧
        ∀ᶠ t in l, Orthonormal ℂ (fun i => w i t) ∧ (∀ i, A t (w i t) = a i t • w i t) ∧
          P t = ∑ i, rankOne ℂ (w i t) (w i t) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro P hd hP hp
  by_cases h0 : P x = 0
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, ?_⟩
    filter_upwards [hz P hP (hp.mono fun t h => h.1) h0] with t ht
    exact ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, by simp [ht]⟩
  obtain ⟨w, a, hw, ha, h⟩ := hs P hP hp h0
  have hP' : AnalyticOnNhd ℝ (fun t => P t - rankOne ℂ (w t) (w t)) T := fun t ht =>
    (hP t ht).sub (analytic_rankOne (hw t ht) (hw t ht))
  have hp' : ∀ᶠ t in l, IsStarProjection (P t - rankOne ℂ (w t) (w t)) ∧
      Commute (A t) (P t - rankOne ℂ (w t) (w t)) := by
    filter_upwards [hp, h, hn] with t h1 h2 h3
    refine ⟨(InnerProductSpace.isStarProjection_rankOne_self h2.1).sub_of_mul_eq_right h1.1 ?_,
      h1.2.sub_right (commute_rankOne h3 h2.2.2)⟩
    change P t ∘L rankOne ℂ (w t) (w t) = _
    rw [InnerProductSpace.comp_rankOne, h2.2.1]
  have hw0 : ∀ t, ‖w t‖ = 1 → P t (w t) = w t → (P t - rankOne ℂ (w t) (w t)) (w t) = 0 := by
    intro t h1 h2
    change P t (w t) - ⟪w t, w t⟫_ℂ • w t = 0
    rw [h2, inner_self_eq_norm_sq_to_K, h1]
    simp
  have h1 := eventually_pure.1 (h.filter_mono hl)
  have h2 := eventually_pure.1 (hp'.filter_mono hl)
  have h3 := eventually_pure.1 (hp.filter_mono hl)
  have hlt : Module.finrank ℂ (P x - rankOne ℂ (w x) (w x)).range < d := by
    rw [← hd]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ fun e => ?_)
    · rintro _ ⟨y, rfl⟩
      refine ⟨y - ⟪w x, y⟫_ℂ • w x, ?_⟩
      change P x (y - ⟪w x, y⟫_ℂ • w x) = P x y - ⟪w x, y⟫_ℂ • w x
      rw [map_sub, map_smul, h1.2.1]
    · have h4 : w x ∈ (P x - rankOne ℂ (w x) (w x)).range := by
        rw [e]
        exact ⟨w x, h1.2.1⟩
      obtain ⟨y, hy⟩ := h4
      have h5 := congrArg (fun T : E →L[ℂ] E => T y) h2.1.isIdempotentElem
      change (P x - rankOne ℂ (w x) (w x)) ((P x - rankOne ℂ (w x) (w x)) y) = (P x - rankOne ℂ (w x) (w x)) y at h5
      change (P x - rankOne ℂ (w x) (w x)) y = w x at hy
      rw [hy, hw0 x h1.1 h1.2.1] at h5
      have := h1.1
      rw [← h5, norm_zero] at this
      exact zero_ne_one this
  obtain ⟨n, v, b, hv, hb⟩ := ih _ hlt (fun t => P t - rankOne ℂ (w t) (w t)) rfl hP' hp'
  refine ⟨n + 1, (Fin.cons w v : Fin (n + 1) → ℝ → E), (Fin.cons a b : Fin (n + 1) → ℝ → ℂ), ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact ⟨hw, ha⟩
    | succ i => exact hv i
  filter_upwards [h, hb, hp'] with t h2 ⟨h3, h4, h5⟩ h6
  have hwv : ∀ i, ⟪w t, v i t⟫_ℂ = 0 := by
    intro i
    have e1 : (P t - rankOne ℂ (w t) (w t)) (v i t) = v i t := by
      rw [h5]
      exact sum_self h3 i
    have e2 := h6.1.isSelfAdjoint.isSymmetric (w t) (v i t)
    change ⟪(P t - rankOne ℂ (w t) (w t)) (w t), v i t⟫_ℂ = ⟪w t, (P t - rankOne ℂ (w t) (w t)) (v i t)⟫_ℂ at e2
    rw [hw0 t h2.1 h2.2.1, e1, inner_zero_left] at e2
    exact e2.symm
  refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, fun i => ?_, ?_⟩
  · induction i using Fin.cases with
    | zero => exact h2.1
    | succ i => exact h3.1 i
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact hwv j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact inner_eq_zero_symm.1 (hwv i)
      | succ j => exact h3.2 fun h => hij (congrArg Fin.succ h)
  · induction i using Fin.cases with
    | zero => exact h2.2.2
    | succ i => exact h4 i
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← h5, add_sub_cancel]

/-- A continuous family of projections that vanishes at x vanishes near x. -/
theorem vanish (hP : ContinuousAt P x) (hp : ∀ᶠ t in 𝓝 x, IsStarProjection (P t)) (h0 : P x = 0) : ∀ᶠ t in 𝓝 x, P t = 0 := by
  have h := hP.norm.eventually_lt_const (show ‖P x‖ < 1 by rw [h0, norm_zero]; exact one_pos)
  filter_upwards [h, hp] with t h1 h2
  refine (isUnit_one_sub_of_norm_lt_one h1).mul_right_eq_zero.1 ?_
  rw [sub_mul, one_mul, h2.isIdempotentElem.eq, sub_self]

/-- **Rellich's theorem near a point**: an analytic orthonormal frame of the range of P consisting of eigenvectors of A, with
analytic eigenvalues. -/
theorem local_frames [FiniteDimensional ℂ E] (hA : AnalyticAt ℝ A x) (hn : ∀ᶠ t in 𝓝 x, IsStarNormal (A t))
    (hP : AnalyticAt ℝ P x) (hp : ∀ᶠ t in 𝓝 x, IsStarProjection (P t) ∧ Commute (A t) (P t)) :
    ∃ (n : ℕ) (w : Fin n → ℝ → E) (a : Fin n → ℝ → ℂ), (∀ i, AnalyticAt ℝ (w i) x ∧ AnalyticAt ℝ (a i) x) ∧
      ∀ᶠ t in 𝓝 x, Orthonormal ℂ (fun i => w i t) ∧ (∀ i, A t (w i t) = a i t • w i t) ∧
        P t = ∑ i, rankOne ℂ (w i t) (w i t) := by
  obtain ⟨n, w, a, h1, h2⟩ := frames (T := {x}) (l := 𝓝 x) (pure_le_nhds x) hn
    (fun P hP hp h0 => vanish (hP x rfl).continuousAt hp h0)
    (fun P hP hp h0 => by
      obtain ⟨w, a, h1, h2, h3⟩ := local_step hA hn (hP x rfl) hp h0
      exact ⟨w, a, fun y hy => hy ▸ h1, fun y hy => hy ▸ h2, h3⟩) _ P rfl (fun y hy => hy ▸ hP) hp
  exact ⟨n, w, a, fun i => ⟨(h1 i).1 x rfl, (h1 i).2 x rfl⟩, h2⟩

/-- The eigenspace of B for the value z inside the range of P. -/
def part (B P : E →L[ℂ] E) (z : ℂ) : Submodule ℂ E where
  carrier := {v | P v = v ∧ B v = z • v}
  add_mem' := fun {u v} hu hv => ⟨by rw [map_add, hu.1, hv.1], by rw [map_add, hu.2, hv.2, smul_add]⟩
  zero_mem' := ⟨map_zero _, by rw [map_zero, smul_zero]⟩
  smul_mem' := fun c v hv => ⟨by rw [map_smul, hv.1], by rw [map_smul, hv.2, smul_comm]⟩

section Fixed
variable {n : ℕ} {w : Fin n → E} {a : Fin n → ℂ} {B R : E →L[ℂ] E} {z : ℂ}

omit [CompleteSpace E] in
/-- An eigenvector for z has no component along the frame vectors with other eigenvalues. -/
theorem coefficient (ho : Orthonormal ℂ w) (he : ∀ i, B (w i) = a i • w i) (hs : R = ∑ i, rankOne ℂ (w i) (w i)) {v : E}
    (hv : v ∈ part B R z) {i : Fin n} (hi : a i ≠ z) : ⟪w i, v⟫_ℂ = 0 := by
  have h1 : v = ∑ j, ⟪w j, v⟫_ℂ • w j := by
    rw [← sum_rankOne, ← hs]
    exact hv.1.symm
  have h2 : ⟪w i, B v⟫_ℂ = a i * ⟪w i, v⟫_ℂ := by
    conv_lhs => rw [h1]
    simp [he, inner_sum, inner_smul_right, orthonormal_iff_ite.1 ho, mul_comm]
  rw [hv.2, inner_smul_right] at h2
  have h3 : (a i - z) * ⟪w i, v⟫_ℂ = 0 := by linear_combination -h2
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hi)

omit [CompleteSpace E] in
/-- The frame vector w_i lies in the eigenspace for its eigenvalue a_i. -/
theorem mem_part (ho : Orthonormal ℂ w) (he : ∀ i, B (w i) = a i • w i) (hs : R = ∑ i, rankOne ℂ (w i) (w i)) (i : Fin n) :
    w i ∈ part B R (a i) := ⟨by rw [hs]; exact sum_self ho i, he i⟩

omit [CompleteSpace E] in
/-- The eigenspace for z inside the range of R is nonzero if and only if z is one of the eigenvalues of the frame. -/
theorem part_ne_bot (ho : Orthonormal ℂ w) (he : ∀ i, B (w i) = a i • w i) (hs : R = ∑ i, rankOne ℂ (w i) (w i)) :
    part B R z ≠ ⊥ ↔ ∃ i, z = a i := by
  constructor
  · intro h
    obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    by_contra! hc
    refine h0 ?_
    rw [← hv.1, hs, sum_rankOne]
    exact Finset.sum_eq_zero fun i _ => by rw [coefficient ho he hs hv (hc i).symm, zero_smul]
  · rintro ⟨i, rfl⟩ h
    have h1 := mem_part ho he hs i
    rw [h, Submodule.mem_bot] at h1
    exact ho.ne_zero i h1

omit [CompleteSpace E] in
/-- The projection on the eigenspace for z is the sum over the frame vectors with eigenvalue z. -/
theorem part_projection [FiniteDimensional ℂ E] (ho : Orthonormal ℂ w) (he : ∀ i, B (w i) = a i • w i)
    (hs : R = ∑ i, rankOne ℂ (w i) (w i)) (I : Finset (Fin n)) (hI : ∀ i, i ∈ I ↔ a i = z) :
    (part B R z).starProjection = ∑ i ∈ I, rankOne ℂ (w i) (w i) := by
  have e : ∀ v, (∑ i ∈ I, rankOne ℂ (w i) (w i)) v = ∑ i ∈ I, ⟪w i, v⟫_ℂ • w i := fun v => by simp
  ext v
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [e]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    rw [← (hI i).1 hi]
    exact mem_part ho he hs i
  · rw [Submodule.mem_orthogonal]
    intro u hu
    have h1 : u = ∑ j, ⟪w j, u⟫_ℂ • w j := by
      rw [← sum_rankOne, ← hs]
      exact hu.1.symm
    rw [h1, sum_inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ I
    · rw [inner_smul_left, inner_sub_right, e, inner_sum]
      simp [inner_smul_right, orthonormal_iff_ite.1 ho, hj]
    · rw [coefficient ho he hs hu (fun h => hj ((hI j).2 h)), zero_smul, inner_zero_left]

end Fixed

/-- The eigenvalues of A inside the range of P near x are the values of finitely many analytic functions. -/
theorem local_values [FiniteDimensional ℂ E] (hA : AnalyticAt ℝ A x) (hn : ∀ᶠ t in 𝓝 x, IsStarNormal (A t))
    (hP : AnalyticAt ℝ P x) (hp : ∀ᶠ t in 𝓝 x, IsStarProjection (P t) ∧ Commute (A t) (P t)) :
    ∃ (n : ℕ) (a : Fin n → ℝ → ℂ), (∀ i, AnalyticAt ℝ (a i) x) ∧
      ∀ᶠ t in 𝓝 x, ∀ z, part (A t) (P t) z ≠ ⊥ ↔ ∃ i, z = a i t := by
  obtain ⟨n, w, a, h1, h2⟩ := local_frames hA hn hP hp
  exact ⟨n, a, fun i => (h1 i).2, h2.mono fun t ht z => part_ne_bot ht.1 ht.2.1 ht.2.2⟩

/-- For an analytic function z the projection on the eigenspace of A for z(t) inside the range of P agrees near x, except
possibly at x, with an analytic family. -/
theorem local_part [FiniteDimensional ℂ E] (hA : AnalyticAt ℝ A x) (hn : ∀ᶠ t in 𝓝 x, IsStarNormal (A t))
    (hP : AnalyticAt ℝ P x) (hp : ∀ᶠ t in 𝓝 x, IsStarProjection (P t) ∧ Commute (A t) (P t))
    {z : ℝ → ℂ} (hz : AnalyticAt ℝ z x) :
    ∃ R : ℝ → E →L[ℂ] E, AnalyticAt ℝ R x ∧ ∀ᶠ t in 𝓝[≠] x, (part (A t) (P t) (z t)).starProjection = R t := by
  classical
  obtain ⟨n, w, a, h1, h2⟩ := local_frames hA hn hP hp
  let I := Finset.univ.filter (fun i => ∀ᶠ t in 𝓝 x, a i t = z t)
  refine ⟨fun t => ∑ i ∈ I, rankOne ℂ (w i t) (w i t), ?_, ?_⟩
  · exact Finset.analyticAt_fun_sum _ fun i _ => analytic_rankOne (h1 i).1 (h1 i).1
  have h3 : ∀ᶠ t in 𝓝[≠] x, ∀ i, i ∈ I ↔ a i t = z t := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : ∀ᶠ t in 𝓝 x, a i t = z t
    · filter_upwards [hi.filter_mono nhdsWithin_le_nhds] with t ht
      simp [I, hi, ht]
    · filter_upwards [((h1 i).2.eventually_eq_or_eventually_ne hz).resolve_left hi] with t ht
      simp [I, hi, ht]
  filter_upwards [h3, h2.filter_mono nhdsWithin_le_nhds] with t h4 ⟨h5, h6, h7⟩
  exact part_projection h5 h6 h7 I h4

#print axioms frames
#print axioms local_frames
#print axioms local_values
#print axioms local_part
end XXZ.AnnalsGibbs.TBA.Bridge.Rel
end
