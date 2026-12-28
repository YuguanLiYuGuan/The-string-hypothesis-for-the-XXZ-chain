import XXZ.PhaseFourStationFinal

/-! Proposition 3.6, first assertion, and Lemma A.2 at regular real points.
The argument uses the actual primitive polynomial in X=2Δ. -/
noncomputable section
open Filter Set Real Metric
open scoped Topology
namespace XXZ.Paper93B.GB
open Arithmetic Arithmetic.Near Step65.Orbits Step70.Shift

theorem compact_cost {I : Set ℝ} (hi : IsCompact I) (hs : I ⊆ Ioo (-2:ℝ) 2) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ I, cost t ≤ B := by
  have hf : ContinuousOn cost I := by
    intro x hx
    have hp := Step65.Orbits.pos (hs hx)
    have hc : ContinuousAt sigma x := by unfold sigma;fun_prop
    exact (continuousAt_const.add ((continuousAt_const.div hc hp.ne').log
      (div_pos one_pos hp).ne')).continuousWithinAt
  obtain ⟨B,hB⟩ := hi.bddAbove_image hf
  exact ⟨max 1 B,le_max_left _ _,fun t ht => (hB ⟨t,ht,rfl⟩).trans (le_max_right _ _)⟩

theorem trace_zero_distance {I : Set ℝ} (hi : IsCompact I) (hs : I ⊆ Ioo (-2:ℝ) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t ∈ I, ∀ z ∈ zeros n,
      exp (-(C*n)) ≤ ‖z-(t:ℂ)‖ := by
  classical
  obtain ⟨B,hB,hc⟩ := compact_cost hi hs
  obtain ⟨c,he⟩ := Step65.Station.comparison
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let f (j : ℕ) := ∑ z ∈ (zeros j).toFinset, abs (log |z.im|)
  let D := ∑ j ∈ Finset.range N, f j
  have hf (j) : 0 ≤ f j := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd : 0 ≤ D := Finset.sum_nonneg fun j _ => hf j
  have hB₀ : 0 ≤ B := by linarith
  refine ⟨max (|c| * B) D,by positivity,?_⟩
  intro n hn t ht z hz
  have hx := hs ht
  rcases lt_or_ge n N with h|h
  · have h₀ : 0 < |z.im| := abs_pos.mpr (xxzPoly_noReal n z hz)
    have h₁ : abs (log |z.im|) ≤ f n :=
      Finset.single_le_sum (f:=fun w : ℂ => abs (log |w.im|))
        (fun _ _ => abs_nonneg _) (Multiset.mem_toFinset.mpr hz)
    have h₂ : f n ≤ D := Finset.single_le_sum (f:=f) (fun j _ => hf j) (Finset.mem_range.mpr h)
    have h₃ : D ≤ max (|c| * B) D * (n:ℝ) := (le_max_right _ _).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn))
    have h₄ : |z.im| ≤ ‖z-(t:ℂ)‖ := by simpa using Complex.abs_im_le_norm (z-(t:ℂ))
    refine le_trans ?_ h₄
    rw [←log_le_log_iff (exp_pos _) h₀,log_exp]
    linarith [neg_le_abs (log |z.im|)]
  rw [norm_sub_rev]
  refine (exp_le_exp.mpr (neg_le_neg ?_)).trans (hN n h t hx.1 hx.2 z hz)
  change c*n*cost t ≤ _
  rw [mul_right_comm c]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_left _ _)) (Nat.cast_nonneg _)
  exact mul_le_mul (le_abs_self c) (hc t ht) (zero_le_one.trans (one_cost hx)) (abs_nonneg _)

def exceptions (n : ℕ) : Finset ℝ := insert (-2) (insert 2 (grid n))

def gap (n : ℕ) (x : ℝ) := infDist x (exceptions n : Set ℝ)

theorem gap_bounds {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (-2:ℝ) 2) (h : x ∉ exceptions n) :
    0 < gap n x ∧ Avoids n (min 1 (gap n x)) x := by
  have hne : (exceptions n : Set ℝ).Nonempty :=
    ⟨-2,by simp [exceptions]⟩
  have hd : 0 < gap n x :=
    ((exceptions n).finite_toSet.isClosed.notMem_iff_infDist_pos hne).mp h
  have he (y : ℝ) (hy : y ∈ exceptions n) : min 1 (gap n x) ≤ |x-y| := by
    rw [←Real.dist_eq]
    exact (min_le_right _ _).trans (infDist_le_dist_of_mem (s:=(exceptions n : Set ℝ)) hy)
  have hl := he (-2) (by simp [exceptions])
  have hr := he 2 (by simp [exceptions])
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)] at hl
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2.le)] at hr
  exact ⟨hd,by linarith,by linarith,fun z hz => he z (by simp [exceptions,hz])⟩

open Step33 Step37 Step37.FcWronskian Step61.Site Step65.Station

/-- The same readout works on the entire ordered site polydisc. The estimate
also holds for the regular Q coordinates, with the gap factor retained. -/
theorem regular_matrices {I : Set ℝ} (hi : IsCompact I) (hs : I ⊆ Ioo (-2:ℝ) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∃ P : Formula n, UnscaledRead P ∧
    ∀ x ∈ I, x ∉ exceptions n → (∀ θ, Eligible P (param x) θ) ∧
      ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) → ∀ j : Index n,
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (recovered P (param x,θ) j)‖ ≤
        exp (C*n)*max 1 (gap n x)⁻¹ := by
  obtain ⟨B,hB,hc⟩ := compact_cost hi hs
  have hb : 0 ≤ B := by linarith
  obtain ⟨_,_,_,h⟩ := Step61.Site.Station.actual
  refine ⟨212*B,by positivity,?_⟩
  intro n hn
  obtain ⟨P,hP,hp⟩ := h n
  refine ⟨P,hP,?_⟩
  intro x hx hne
  obtain ⟨hd,ha⟩ := gap_bounds (hs hx) hne
  let d := min 1 (gap n x)
  have hd₀ : 0 < d := lt_min one_pos hd
  have hp' := resume (hs hx) hd₀ ha
  have hr : (param x).re=0 := Step65.Ray.pure _
  have he := (hp _ hp' hr).1
  refine ⟨he,?_⟩
  intro θ hθ j
  have hd₁ : d ≤ 1 := min_le_left _ _
  have h₁ := Fusion.ordered_bound hP (he θ) hr (show 0 < d/4 by positivity)
    (by linarith) (fun _ h₁ h₂ => Step65.Station.gap (hs hx) ha h₁ h₂) hθ j
  have h₂ := op_le (by positivity) h₁
  refine h₂.trans ((growth hn (hs hx) hd₀ (le_refl 212) le_rfl (by positivity)).trans ?_)
  unfold Step65.Station.control
  rw [pow_one,div_eq_mul_inv]
  have heq : d⁻¹ = max 1 (gap n x)⁻¹ := by
    rcases le_total 1 (gap n x) with h₃|h₃
    · rw [show d=1 from min_eq_left h₃,inv_one,max_eq_left (inv_le_one_of_one_le₀ h₃)]
    rw [show d=gap n x from min_eq_right h₃,max_eq_right ((one_le_inv₀ hd).mpr h₃)]
  rw [heq,mul_right_comm (212:ℝ) (n:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc _ hx)
      (by norm_num)) (by positivity))) (le_max_of_le_left zero_le_one)

end XXZ.Paper93B.GB
