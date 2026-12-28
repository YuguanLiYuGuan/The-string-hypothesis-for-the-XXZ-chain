import XXZ.Paper93BGBStation

/-! Appendix A.3, regular point. The site direction is numbered by
the degree of its monomial in the site polynomial. -/
noncomputable section
open Filter Set Real Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.GB
open Step37 Step33 Step61.Site Step37.FcWronskian Step65.Det Step65.Station

theorem site_response {I : Set ℝ} (hi : IsCompact I) (hs : I ⊆ Ioo (-2:ℝ) 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ P : Formula n, UnscaledRead P ∧
    ∀ x ∈ I, x ∉ exceptions n →
    ∀ (w : Index n → ℂ) (v : Word n → ℂ), v ≠ 0 →
    (∀ j, recovered P (param x,0) j *ᵥ v = w j • v) →
    ∀ K : Index n → ℝ,
    (∀ θ : FcSite n, (∀ s, ‖θ s‖ ≤ 1/8) → ∀ j,
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (recovered P (param x,θ) j)‖ ≤ K j) →
    ∀ k : Index n, ∃! y : Index n → ℂ,
      fderiv ℂ (mapCoeff n (Complex.cosh (param x))) w y = Pi.single k 1 ∧
      ∀ j, ‖y j‖ ≤ K j/c^(2*(2*n - (finSumFinEquiv k).val)) := by
  obtain ⟨B,hB,hc⟩ := compact_cost hi hs
  obtain ⟨a,ha,ha',h⟩ := Step61.Site.Station.actual
  let b := 212-log a
  have hb : 0 ≤ b := by unfold b;linarith [log_nonpos ha.le ha']
  refine ⟨exp (-(b*B))/2,by positivity,?_⟩
  intro n
  obtain ⟨P,hP,hp⟩ := h n
  refine ⟨P,hP,?_⟩
  intro x hx hne w v hv ha₀ K hu
  obtain ⟨hd,he⟩ := gap_bounds (hs hx) hne
  have hp' := resume (hs hx) (lt_min one_pos hd) he
  have hr : (param x).re=0 := Step65.Ray.pure _
  obtain ⟨hel,hcu⟩ := hp _ hp' hr
  have hR := (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hc _ hx) hb))).trans
    (small_radius ha ha' (hs hx))
  have h₀ := (exp_pos _).trans_le hR
  let L := fderiv ℂ (mapCoeff n (Complex.cosh (param x))) w
  choose y hy hb' using regular_column hP hel h₀ hcu hu hv ha₀
  have hsur : Function.Surjective L := by
    intro u
    refine ⟨∑ k, u k • y k,?_⟩
    rw [map_sum]
    funext i
    simp [Finset.sum_apply,L,hy,Pi.single_apply]
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mpr hsur
  intro k
  refine ⟨y k,⟨hy k,?_⟩,fun z hz => hinj (hz.1.trans (hy k).symm)⟩
  intro j
  have hk := (norm_nonneg _).trans (hu 0 (by simp) j)
  exact (hb' k j).trans (div_le_div_of_nonneg_left hk (by positivity)
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hR (by norm_num)) _))

end XXZ.Paper93B.GB
