import AFOIrrFinite
import AnnalsGibbs.ClaudeTBAGapB15

/-! Proposition 4.11, Step 2. Identify the compactness limit by the gap estimate
and the adjoint equation. We can take the difference of the two hole densities
as test function since the adjoint estimate holds for all bounded continuous tests. -/
noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Plane

namespace IrrCompact

variable {α b z : ℝ}

theorem fatou {F : ℕ → BInt} {f : ℝ →ᵇ ℝ} {C : ℝ}
    (hf : ConvOnCompacts (fun n => (F n).fn) f) (hC : ∀ n, ‖F n‖ ≤ C)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : eLpNorm f p volume ≤ ENNReal.ofReal C :=
  Lp.eLpNorm_le_of_ae_tendsto (f := fun n => ((F n).fn : ℝ → ℝ)) (u := atTop)
    (.of_forall fun n => ((F n).eLpNorm_le hp).trans (ENNReal.ofReal_le_ofReal (hC n)))
    (fun n => (F n).fn.continuous.aestronglyMeasurable) f.continuous.aestronglyMeasurable
    (.of_forall (point hf))

theorem identify_w (hL : IsLen α ⊤) {W : ℕ → ℝ →ᵇ ℝ}
    {M : ℝ} (hb : ∀ i, 1 ≤ i → eLpNorm (W i) 2 volume ≤ ENNReal.ofReal M)
    {T H : ℕ → ℝ → ℝ}
    (hs : PlaneSol α ⊤ b z (fun j x => lP0 α z j + W j x) T H) :
    ∀ j, 1 ≤ j → W j = (dev α b z j).fn := by
  let L := fun j x => lP0 α z j + W j x
  let C := M.toNNReal
  have he (j : ℕ) (hj : 1 ≤ j) : eLpNorm (fun x => L j x - lP0 α z j) 2 volume ≤ (C : ℝ≥0∞) := by
    simp only [L, add_sub_cancel_left]
    exact hb j hj
  intro j hj
  have h := (irrational_class hL b z).2.2 C L he
    (fun i hi => .of_forall (hs.nl i hi le_top)) j hj
  have heq := (Continuous.ae_eq_iff_eq volume (continuous_const.add (W j).continuous)
    (lE α b z j).continuous).mp h
  ext x
  exact add_left_cancel (congrFun heq x)

theorem test_self {D : ℝ →ᵇ ℝ} (hi : Integrable D)
    (he : ∀ ψ : ℝ →ᵇ ℝ, ∫ x, D x * ψ x = 0) : D = 0 := by
  let g := BInt.mk D hi
  have h : (∫ x, D x ^ 2) = 0 := by simp only [sq]; exact he D
  have ha := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (D x))
    (g.memLp one_le_two).integrable_sq).mp h
  have h0 : (D : ℝ → ℝ) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [ha] with x hx using (pow_eq_zero_iff two_ne_zero).mp hx
  exact BoundedContinuousFunction.ext (congrFun
    ((Continuous.ae_eq_iff_eq volume D.continuous continuous_const).mp h0))

theorem identify_linear (hL : IsLen α ⊤) {T H : ℕ → ℝ →ᵇ ℝ}
    (ht : ∀ i, 1 ≤ i → Integrable (T i)) (hh : ∀ i, 1 ≤ i → Integrable (H i))
    (hn : ∀ i, 1 ≤ i → ∀ x, 0 ≤ T i x)
    (hl : ∀ i, 1 ≤ i → ∀ x, T i x =
      (if i = 1 then sP α x else 0) + KPt α ⊤ (fun j => H j) i x)
    (hq : ∀ i, 1 ≤ i → ∀ x, H i x = qE α b z i x * T i x)
    {j : ℕ} (hj : 1 ≤ j) : T j = (tot α b z j).fn ∧ H j = (hole α b z j).fn := by
  let ρ := fun i x => T i x - H i x
  have e : holes ⊤ (fun i => T i) ρ 0 = (fun i => (H i : ℝ → ℝ)) := by
    funext i x
    simp only [holes, ρ, ite_eq_right (ENat.natCast_ne_top i), add_zero, sub_sub_cancel]
  have hq' (i : ℕ) (x : ℝ) : 0 ≤ qE α b z i x ∧ qE α b z i x ≤ 1 :=
    ⟨fl_nonneg (wt_wt α i z) ((dev α b z i).fn x),
      fl_le_one (wt_wt α i z) (hL.inf.wt₂_zero hL.le_half _ _) ((dev α b z i).fn x)⟩
  have C : Competitor α ⊤ (fun i => T i) ρ 0 := by
    refine ⟨fun i hi _ => ht i hi, fun i hi _ => (ht i hi).sub (hh i hi),
      fun i hi => absurd hi (ENat.natCast_ne_top i), fun i hi _ => .of_forall fun x => ?_,
      fun i hi => absurd hi (ENat.natCast_ne_top i), fun i hi _ => ?_⟩
    · unfold ρ
      rw [hq i hi x]
      exact ⟨sub_nonneg.mpr (mul_le_of_le_one_left (hn i hi x) (hq' i x).2),
        sub_le_self _ (mul_nonneg (hq' i x).1 (hn i hi x))⟩
    · rw [e]
      exact .of_forall (hl i hi)
  have hq0 (i : ℕ) (hi : 1 ≤ i) (x : ℝ) :
      (hole α b z i).fn x = qE α b z i x * (tot α b z i).fn x := by
    rw [qE_apply α b z hi]
    exact (planeSol hL.pos hL.le_half b z).hole i hi (by rw [← hL.eq_len]; exact le_top) x
  have htest := C.holes_eq hL (eqComp hL b z) hq'
    (fun i hi => by rw [e]; exact .of_forall (hq i hi))
    (fun i hi => .of_forall fun x => (holes_eq hL b z hi le_top x).trans (hq0 i hi x)) hj
  have heq : H j = (hole α b z j).fn := by
    apply sub_eq_zero.mp
    refine test_self ((hh j hj).sub (hole α b z j).integrable) (fun ψ => ?_)
    have he := htest ψ
    simp only [e, holes_eq hL b z hj le_top] at he
    exact he
  refine ⟨?_, heq⟩
  ext x
  have hqpos : 0 < qE α b z j x := by rw [qE_apply α b z hj]; exact qP_pos _ _ _ _
  apply mul_left_cancel₀ hqpos.ne'
  rw [← hq j hj x, heq, hq0 j hj x]

#print axioms fatou
#print axioms identify_w
#print axioms test_self
#print axioms identify_linear
end IrrCompact
end XXZ.AnnalsGibbs.TBA.Plane
end
