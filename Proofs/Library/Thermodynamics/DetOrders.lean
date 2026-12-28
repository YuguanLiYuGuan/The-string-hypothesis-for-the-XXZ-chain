import XXZ.PhaseFourDetContinue
import XXZ.PhaseFourDetRelated
import XXZ.PhaseFourDetRegular

/-! The physical determinant identity on a punctured neighbourhood of
a rational angle. The chosen columns may coalesce in transfer values.
All determinants use these same columns, including degenerate ones. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ} {α : ℂ} {H : ℂ → FcMat n} {w : Word n → ℂ → Index n → ℂ}

theorem operator_det {f : Line n → ℂ} {a : Word n → ℂ → ℂ}
    (hh : ∀ᶠ z in 𝓝 α, IsUnit (H z).det)
    (h : ∀ i, Related α (fun z j => H z j i) f (a i)) :
    ∃ M : ℂ → FcMat n, RealAction f M ∧
      ∀ᶠ z in 𝓝[≠] α, (M z).det = ∏ i, a i z := by
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (Word n) by rw [sector_card];exact Nat.choose_pos (by omega))
  obtain ⟨_,M,hm,hf,-⟩ := h k
  have hM : RealAction f M := ⟨hm,hf⟩
  have he (i : Word n) : ∀ᶠ z in 𝓝[≠] α, (M z) *ᵥ (fun j => H z j i) =
      a i z • (fun j => H z j i) := by
    obtain ⟨_,N,hn,hg,hg'⟩ := h i
    filter_upwards [hM.unique (N:=N) ⟨hn,hg⟩ _,hg'] with z hz hx
    rw [hz,hx]
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_all.mpr he,hh.filter_mono nhdsWithin_le_nhds] with z hz hn
  exact by_columns hn.ne_zero hz

theorem punctured (hh : ∀ᶠ z in 𝓝 α, IsUnit (H z).det)
    (hw : ∀ i, Coordinates α (fun z j => H z j i) (w i)) :
    ∀ᶠ z in 𝓝[≠] α, value n z * (∏ i, (B (w i z)).det) =
      factor n z * (∏ i, (J (cosh z) (w i z)).det) := by
  obtain ⟨M,hM,hm⟩ := operator_det (f:=bdet) hh (fun i => related_B (hw i))
  obtain ⟨N,hN,hn⟩ := operator_det (f:=jdet) hh (fun i => related_J (hw i))
  filter_upwards [hm,hn,continued hM hN α] with z hb hj hz
  rw [← hb,← hj,hz]

def poly (n : ℕ) : Polynomial ℂ := (Series.matrix n).det.map (algebraMap ℚ ℂ)
theorem poly_nonzero (n : ℕ) : poly n ≠ 0 :=
  Polynomial.map_ne_zero (det_polynomial_ne n)

theorem value_eq (n : ℕ) (z : ℂ) : value n z = (poly n).eval (2*cosh z) := by
  rw [poly,Polynomial.eval_map]
  rfl

theorem value_order (n : ℕ) (hα : sinh α ≠ 0) :
    meromorphicOrderAt (value n) α =
      (((poly n).rootMultiplicity (2*cosh α) : ℤ) : WithTop ℤ) := by
  have ha : AnalyticAt ℂ (fun z : ℂ => 2*cosh z) α := by fun_prop
  have hd : deriv (fun z : ℂ => 2*cosh z) α ≠ 0 := by
    rw [((hasDerivAt_cosh α).const_mul (2:ℂ)).deriv]
    exact mul_ne_zero two_ne_zero hα
  have he : value n = (fun x => (poly n).eval x) ∘ (fun z => 2*cosh z) :=
    funext (value_eq n)
  rw [he,meromorphicOrderAt_comp_of_deriv_ne_zero ha hd]
  obtain ⟨P,hP,hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (poly n) (poly_nonzero n) (2*cosh α)
  apply (meromorphicOrderAt_eq_int_iff (eval_analytic (poly n) _).meromorphicAt).mpr
  refine ⟨fun x => P.eval x,eval_analytic P _,fun h => hnd (Polynomial.dvd_iff_isRoot.mpr h),
    .of_forall fun x => ?_⟩
  conv_lhs => rw [hP]
  simp [smul_eq_mul]

theorem factor_order (n : ℕ) (hα : sinh α ≠ 0) :
    meromorphicOrderAt (factor n) α = 0 := by
  rw [← WithTop.coe_zero,meromorphicOrderAt_eq_int_iff (factor_analytic _ _).meromorphicAt]
  refine ⟨factor n,factor_analytic _ _,?_,by simp⟩
  rw [factor,Ray.cosh_nu]
  exact pow_ne_zero _ (pow_ne_zero _ hα)

theorem order_sum (hα : sinh α ≠ 0)
    (hh : ∀ᶠ z in 𝓝 α, IsUnit (H z).det)
    (hw : ∀ i, Coordinates α (fun z j => H z j i) (w i)) :
    (((poly n).rootMultiplicity (2*cosh α) : ℤ) : WithTop ℤ) +
      ∑ i, meromorphicOrderAt (fun z => (B (w i z)).det) α =
      ∑ i, meromorphicOrderAt (fun z => (J (cosh z) (w i z)).det) α := by
  let b (z : ℂ) := ∏ i, (B (w i z)).det
  let j (z : ℂ) := ∏ i, (J (cosh z) (w i z)).det
  have hb : MeromorphicAt b α := .fun_prod (fun i _ => (related_B (hw i)).1)
  have hj : MeromorphicAt j α := .fun_prod (fun i _ => (related_J (hw i)).1)
  have e : value n * b =ᶠ[𝓝[≠] α] factor n * j := punctured hh hw
  have h := meromorphicOrderAt_congr e
  rw [meromorphicOrderAt_mul (value_analytic _ _).meromorphicAt hb,
      meromorphicOrderAt_mul (factor_analytic _ _).meromorphicAt hj,
      value_order _ hα,factor_order _ hα,zero_add] at h
  unfold b j at h
  rw [meromorphicOrderAt_fun_prod (fun i _ => (related_B (hw i)).1),
      meromorphicOrderAt_fun_prod (fun i _ => (related_J (hw i)).1)] at h
  exact h

end XXZ.Step65.Det
