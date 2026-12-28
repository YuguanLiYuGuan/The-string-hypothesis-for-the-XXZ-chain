import AFOIrrL1

/-! Pressure and energy from the first row. The energy limit uses H₁ in
L¹. For pressure, the source converges in L¹ and h₁ is uniformly bounded. -/
noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Plane

namespace IrrCompact

variable {α : ℝ} {a : ℕ → ℝ}

theorem pair_limit {F : ℕ → BInt} {f : BInt} {G : ℕ → ℝ →ᵇ ℝ} {g : ℝ →ᵇ ℝ}
    {C : ℝ} (hf : Tendsto (fun n => ∫ x, |(F n).fn x - f.fn x|) atTop (𝓝 0))
    (hg : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x))) (hb : ∀ n x, |G n x| ≤ C) :
    Tendsto (fun n => ∫ x, (F n).fn x * G n x) atTop (𝓝 (∫ x, f.fn x * g x)) := by
  have hi (p : BInt) (n : ℕ) : Integrable fun x => p.fn x * G n x :=
    mul_bdd_int p.integrable ⟨(G n).continuous.measurable, C, hb n⟩
  have h1 : Tendsto (fun n => ∫ x, f.fn x * G n x) atTop (𝓝 (∫ x, f.fn x * g x)) :=
    tendsto_integral_of_dominated_convergence (fun x => |f.fn x| * C) (fun n => (hi f n).1)
      (f.integrable.abs.mul_const _) (fun n => .of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hb n x) (abs_nonneg _))
      (.of_forall fun x => (hg x).const_mul _)
  have h2 : Tendsto (fun n => (∫ x, (F n).fn x * G n x) - (∫ x, f.fn x * G n x))
      atTop (𝓝 0) := by
    have h := hf.mul_const C
    rw [zero_mul] at h
    refine squeeze_zero_norm (fun n => ?_) h
    rw [← integral_sub (hi _ _) (hi _ _), ← integral_mul_const]
    refine norm_integral_le_of_norm_le (((F n).integrable.sub f.integrable).abs.mul_const C)
      (.of_forall fun x => ?_)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb n x) (abs_nonneg _)
  simpa only [sub_add_cancel, zero_add] using h2.add h1

theorem pressure_limit (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a atTop (𝓝 α)) (b z : ℝ) :
    Tendsto (fun n => Pr (a n) b z) atTop (𝓝 (Pr α b z)) := by
  have hsrc := srcE_tendsto ha0 hL.pos ha
  have h1 : Tendsto (fun n => ∫ x, |(srcE (ha0 n)).fn x - (srcE hL.pos).fn x|) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _)
      (fun n => (srcE (ha0 n) - srcE hL.pos).integral_abs_le)
      (tendsto_iff_norm_sub_tendsto_zero.mp hsrc)
  have hw := (full_local hL ha0 ha2 ha b z le_rfl).1
  have hg (x : ℝ) : Tendsto (fun n => hE (a n) b z 1 x) atTop (𝓝 (hE α b z 1 x)) := by
    rw [hE_apply α b z le_rfl, lE_apply]
    refine (((continuous_hP α z le_rfl).tendsto _).comp
      ((point hw x).const_add (lP0 α z 1))).congr' ?_
    filter_upwards [hL.inf.agree hL.le_half ha ha2 1] with n hn
    rw [hE_apply _ b z le_rfl, lE_apply, hn.lP0_eq (hL.inf.d_pos hL.le_half 1)]
    simp only [Function.comp_apply, hP, ite_eq_right hn.d_pos.ne',
      ite_eq_right (hL.inf.d_pos hL.le_half 1).ne']
  obtain ⟨C,hC⟩ := bd_seq hL.pos ha b
  have hb (n : ℕ) (x : ℝ) : |hE (a n) b z 1 x| ≤ |(row α 1).refH z| + 2*C := by
    refine (abs_add_le ((row (a n) 1).refH z)
      (phi (wt₁ (a n) 1 z) (wt₂ (a n) 1 z) ((dev (a n) b z 1).fn x))).trans
        (add_le_add ?_ ?_)
    · rfl
    · refine (abs_phi_le (wt_wt (a n) 1 z) _).trans ?_
      exact mul_le_mul_of_nonneg_left (((dev (a n) b z 1).abs_le_norm x).trans
        ((norm_bounds (ha0 n) (ha2 n) b z 1).1.trans (hC n))) (by norm_num)
  have ht := pair_limit (F := fun n => srcE (ha0 n)) (f := srcE hL.pos)
    (G := fun n => hE (a n) b z 1) (g := hE α b z 1) h1 hg hb
  simp only [Pr_eq, conv_zero]
  exact ht.sub ((tendsto_eStar hL.pos hL.le_half ha0 ha2 ha).const_mul b)

theorem energy_limit (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a atTop (𝓝 α)) (b z : ℝ) :
    Tendsto (fun n => enE (len (a n)) (a n) b z) atTop (𝓝 (enE ⊤ α b z)) := by
  have hsrc := srcE_tendsto ha0 hL.pos ha
  obtain ⟨C,hC⟩ := hsrc.norm.bddAbove_range
  have hl := (local_and_l1 hL ha0 ha2 ha b z le_rfl).2.2.2.2.2.1
  have ht := pair_limit (F := fun n => hole (a n) b z 1) (f := hole α b z 1)
    (G := fun n => (srcE (ha0 n)).fn) (g := (srcE hL.pos).fn) (C := C) hl
    (apply_tendsto ((BInt.incl.continuous.tendsto _).comp hsrc))
    (fun n x => ((srcE (ha0 n)).abs_le_norm x).trans (hC (mem_range_self n)))
  rw [enE_eq hL, funext fun n => enE_eq (isLen_len (ha0 n) (ha2 n)) b z]
  simp only [conv_zero, mul_comm (sP _ _) _]
  exact (tendsto_eStar hL.pos hL.le_half ha0 ha2 ha).sub
    ((((Real.continuous_sin.tendsto _).comp (ha.const_mul π)).const_mul (4*π)).mul ht)

#print axioms pair_limit
#print axioms pressure_limit
#print axioms energy_limit
end IrrCompact
end XXZ.AnnalsGibbs.TBA.Plane
end
