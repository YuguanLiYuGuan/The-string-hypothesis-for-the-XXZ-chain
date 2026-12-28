import XXZ.PhaseFourSitePole

/-! Resolve §4. Scalar compactness at a fixed site polynomial
gives the required matrix subsequences whenever a simultaneous
diagonalizing basis has uniformly bounded condition number. -/
noncomputable section
open Polynomial Complex Filter Matrix Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Fixed.Comparison

variable {n m d : ℕ} {z : ℕ → ℂ} {y : Values n 0}

theorem from_coefficients {η : ℂ} (hs : sinh η ≠ 0) (x : Values n 0)
    (hx : mapCoeff n (cosh η) x = y) (m : ℕ) :
    Equation n m 0 η 1 (fcSitePolynomial n y) (Q n x) (FcWronskian.T n x) := by
  have he : site n (cosh η) x = fcSitePolynomial n y := by
    rw [site_reconstruct,hx];rfl
  obtain ⟨hm,hd⟩ := Q_leading n x
  refine ⟨hm,hd,?_,input_top n 0 _,fun _ => rfl,by omega,?_⟩
  · simp only [mul_zero,zero_mul,add_zero]
    exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => input_high n 0 _ i hi)
  rw [map_one,one_mul,←he]
  apply positive_ext
  intro u hu
  have hn := shifted_ne hs hu
  rw [site_eval_rapidity _ _ _ _ (sub_ne_zero.mp hn),eval_add,
    Limit.prod_eval (argSum_eval u η) (argProd_eval u η) _ hd]
  congr 1
  rw [←mul_div_assoc,←W_eval,mul_div_cancel_left₀ _ hn]

theorem scaled_subseq (hm : 2 ≤ m) (hd : d.Coprime m)
    (hz : Tendsto z atTop (𝓝[≠] angle d m)) (hs : ∀ i, sinh (z i) ≠ 0)
    (x : ℕ → Values n 0) (hx : ∀ i, mapCoeff n (cosh (z i)) (x i) = y) (j : Var n 0) :
    ∃ (φ : ℕ → ℕ) (a : ℂ), StrictMono φ ∧
      Tendsto (fun i => unscaled n (δ m (z (φ i))) (x (φ i)) j) atTop (𝓝 a) := by
  obtain ⟨φ,_,P,R,hφ,_,hp,hr,-⟩ :=
    at_angle hm hd (hz.mono_right nhdsWithin_le_nhds)
      ((hz.eventually (Jac.delta_event hm hd)).mono fun _ h => h.2)
      (Converges.const _) (fun i => from_coefficients (hs i) _ (hx i) m)
  rcases j with j|j
  · refine ⟨φ,P.coeff j.val,hφ,(hp.2 j.val).congr' (Eventually.of_forall ?_)⟩
    intro i
    simp [Q,input_low,unscaled_apply]
  refine ⟨φ,R.coeff j.val,hφ,(hr.2 j.val).congr' (Eventually.of_forall ?_)⟩
  intro i
  simp [FcWronskian.T,input_low,coeff_C_mul,unscaled_apply]

theorem bound_frame {W M : Sq n ℂ} {v : Word n → ℂ} {b : ℝ}
    (hu : IsUnit W.det) (hb : ‖W‖ * ‖W⁻¹‖ ≤ b)
    (he : M * W = W * diagonal v) : ‖M‖ ≤ b * ‖v‖ := by
  have hm : M = W * diagonal v * W⁻¹ := by
    rw [←he,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,mul_one]
  rw [hm]
  calc
    _ ≤ ‖W * diagonal v‖ * ‖W⁻¹‖ := norm_mul_le _ _
    _ ≤ ‖W‖ * ‖diagonal v‖ * ‖W⁻¹‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖W‖ * ‖W⁻¹‖ * ‖v‖ := by rw [linfty_opNorm_diagonal,mul_right_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem diagonal_subseq (hm : 2 ≤ m) (hd : d.Coprime m)
    (hz : Tendsto z atTop (𝓝[≠] angle d m)) (hs : ∀ i, sinh (z i) ≠ 0)
    {M W : ℕ → Sq n ℂ} {b : ℝ} (hu : ∀ i, IsUnit (W i).det)
    (hb : ∀ i, ‖W i‖ * ‖(W i)⁻¹‖ ≤ b)
    (x : ℕ → Word n → Values n 0) (hx : ∀ i k, mapCoeff n (cosh (z i)) (x i k) = y)
    (j : Var n 0) (he : ∀ i, M i * W i = W i *
      diagonal (fun k => unscaled n (δ m (z i)) (x i k) j)) :
    ∃ (φ : ℕ → ℕ) (a : Sq n ℂ), StrictMono φ ∧ Tendsto (M ∘ φ) atTop (𝓝 a) := by
  let v := fun i k => unscaled n (δ m (z i)) (x i k) j
  have hi : Nonempty (Word n) := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (Word n) by rw [sector_card];exact Nat.choose_pos (by omega))
  choose k _ hk using fun i => exists_max_image Finset.univ (fun k => ‖v i k‖)
    (Finset.univ_nonempty (α:=Word n))
  obtain ⟨σ,a,hσ,ha⟩ := scaled_subseq hm hd hz hs (fun i => x i (k i)) (fun i => hx i (k i)) j
  have ht : ∀ᶠ i in atTop, M (σ i) ∈ Metric.closedBall 0 (b * (‖a‖+1)) := by
    have hb' : 0 ≤ b := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hb 0)
    filter_upwards [ha.norm.eventually (gt_mem_nhds (lt_add_one ‖a‖))] with i hi'
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (bound_frame (hu _) (hb _) (he _)).trans (mul_le_mul_of_nonneg_left ?_ hb')
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun t => ?_
    exact (hk (σ i) t (mem_univ _)).trans hi'.le
  obtain ⟨w,_,φ,hφ,ht'⟩ := (isCompact_closedBall _ _).tendsto_subseq' ht.frequently
  exact ⟨σ ∘ φ,w,hσ.comp hφ,ht'⟩

end XXZ.Step61.Site

end

/-! Pole cancellation using the scalar compactness theorem and
simultaneous diagonalization along the imaginary-site test. -/
noncomputable section
open Polynomial Complex Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Fixed.Comparison
  Step60.Free.Reflection

variable {n m d : ℕ} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    {M : ℂ × Values n 0 → Var n 0 → Sq n ℂ} {p : Shifts (2*n) → ℂ}

structure Samples (m d : ℕ) (y : Values n 0)
    (M : ℂ × Values n 0 → Var n 0 → Sq n ℂ) where
  z : ℕ → ℂ
  W : ℕ → Sq n ℂ
  x : ℕ → Word n → Values n 0
  bound : ℝ
  near : Tendsto z atTop (𝓝[≠] angle d m)
  sinh_ne : ∀ i, sinh (z i) ≠ 0
  unit : ∀ i, IsUnit (W i).det
  norm : ∀ i, ‖W i‖ * ‖(W i)⁻¹‖ ≤ bound
  solutions : ∀ i k, mapCoeff n (cosh (z i)) (x i k) = y
  action : ∀ i j, M (z i,y) j * W i = W i *
    diagonal (fun k => unscaled n (δ m (z i)) (x i k) j)

theorem Samples.subseq {y : Values n 0} (h : Samples m d y M)
    (hm : 2 ≤ m) (hd : d.Coprime m) (j : Var n 0) :
    ∃ z : ℕ → ℂ, Tendsto z atTop (𝓝[≠] angle d m) ∧ ∃ a : Sq n ℂ,
      Tendsto (fun i => M (z i,y) j) atTop (𝓝 a) := by
  obtain ⟨φ,a,hφ,ha⟩ := diagonal_subseq (M:=fun i => M (h.z i,y) j)
    hm hd h.near h.sinh_ne h.unit h.norm h.x h.solutions j (fun i => h.action i j)
  exact ⟨h.z ∘ φ,h.near.comp hφ.tendsto_atTop,a,ha⟩

def FinitePoles (α : ℂ) (M : ℂ × Values n 0 → Var n 0 → Sq n ℂ) :=
  ∀ j, ∃ (k : ℕ) (F : ℂ × Values n 0 → Sq n ℂ), AnalyticAt ℂ F (α,0) ∧
    ∀ᶠ x in 𝓝 (α,(0 : Values n 0)), x.1 ≠ α → F x = (x.1-α)^k • M x j

theorem FinitePoles.responses (hm : 2 ≤ m) (hd : d.Coprime m)
    (hf : FinitePoles (angle d m) M) (hp : AnalyticAt ℂ p 0) (hn : ∃ᶠ θ in 𝓝 0, p θ ≠ 0)
    (hs : ∀ᶠ θ in 𝓝 0, Imaginary θ → p θ ≠ 0 →
      Nonempty (Samples m d (fcSiteCoordinates n θ) M)) :
    Responses M (angle d m) := by
  intro v j
  have ht : NoPole (angle d m) (fun x => M x j) := by
    obtain ⟨k,F,hF,he⟩ := hf j
    refine ⟨k,F,p,hF,he,hp,hn,?_⟩
    filter_upwards [hs] with θ hθ hi hn'
    exact (hθ hi hn').some.subseq hm hd j
  obtain ⟨D,hD,h⟩ := ht.response v
  exact ⟨D,hD.differentiableAt,h⟩

end XXZ.Step61.Site

end
