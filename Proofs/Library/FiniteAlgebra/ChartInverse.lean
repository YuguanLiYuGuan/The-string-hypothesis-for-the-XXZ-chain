import XXZ.PhaseThreeChartExact
noncomputable section
section
-- Inverse
/-! A rectangular family of normal derivatives. A fixed left inverse
at the base point suffices to recover all normal coordinates nearby. -/
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Chart

theorem local_left {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype I] [Fintype J] {z : E}
    (A : E → (I → ℂ) →ₗ[ℂ] (J → ℂ)) (b : E → J → ℂ)
    (ha : ∀ h, AnalyticAt ℂ (fun x => A x h) z)
    (hb : AnalyticAt ℂ b z) (hi : Function.Injective (A z)) :
    ∃ f : E → I → ℂ, AnalyticAt ℂ f z ∧
      ∀ᶠ x in 𝓝 z, ∀ h, A x h = b x → f x = h := by
  classical
  obtain ⟨p,hp⟩ := (A z).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let M (x : E) := LinearMap.toMatrix' (p.comp (A x))
  have h₀ : M z = 1 := by simp [M,hp]
  have hdet : IsUnit (M z).det := by simp [h₀]
  have entry (i j : I) : AnalyticAt ℂ (fun x => M x i j) z := by
    simp only [M, LinearMap.toMatrix'_apply, LinearMap.comp_apply]
    exact analyticAt_pi_iff.mp
      ((p.toContinuousLinearMap.analyticAt _).comp (ha (Pi.single j 1))) i
  have hM : AnalyticAt ℂ M z := by
    have he : M = ∑ i, ∑ j, fun x => M x i j • Matrix.single i j (1 : ℂ) := by
      funext x
      simp only [Finset.sum_apply,Matrix.smul_single,smul_eq_mul,mul_one]
      exact Matrix.matrix_eq_sum_single _
    rw [he]
    exact Finset.univ.analyticAt_sum fun i _ => Finset.univ.analyticAt_sum fun j _ =>
      (entry i j).smul analyticAt_const
  have hI : AnalyticAt ℂ (fun x => (M x)⁻¹) z := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (analyticAt_inverse (𝕜:=ℂ) ((Matrix.isUnit_iff_isUnit_det _).mpr hdet).unit).comp_of_eq
      (f:=M) hM rfl
  refine ⟨fun x => (M x)⁻¹ *ᵥ (p (b x)),?_,?_⟩
  · refine analyticAt_pi_iff.mpr fun i => ?_
    simp only [mulVec,dotProduct]
    exact Finset.univ.analyticAt_fun_sum fun j _ => AnalyticAt.mul
      (((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp hI)
      (analyticAt_pi_iff.mp ((p.toContinuousLinearMap.analyticAt _).comp hb) j)
  · have he := (continuous_id.matrix_det :
      Continuous (Matrix.det : Matrix I I ℂ → ℂ)).continuousAt.comp hM.continuousAt
    filter_upwards [he.tendsto.eventually_ne (isUnit_iff_ne_zero.mp hdet)] with x hx
    intro h hh
    have hm : M x *ᵥ h = p (b x) := by
      unfold M
      rw [LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,hh]
    rw [←hm,mulVec_mulVec,nonsing_inv_mul (M x) (isUnit_iff_ne_zero.mpr hx),one_mulVec]

end XXZ.Step61.Chart

end
section
-- Linear
/-! Step 61 §5.2. Keep both residual coordinates linear in the normal
variable, leaving the moving Q on the right unchanged. -/
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k r : ℕ} {η : ℂ}

theorem shifted_ne (hs : sinh η ≠ 0) {v : ℂ} (hv : 0 < v.re) :
    s (v+η/2)-s (v-η/2) ≠ 0 := by
  rw [two_shifts,←sinh_two_mul]
  exact mul_ne_zero (sinh_right (v:=2*v) (by simp;linarith)) hs

theorem W_linear (hs : sinh η ≠ 0) (T Q : ℂ[X]) :
    ∃ l : (ℂ[X] × ℂ[X]) →ₗ[ℂ] ℂ[X], ∀ a b, l (a,b) = linearW η T Q a b := by
  refine ⟨{ toFun := fun x => linearW η T Q x.1 x.2, map_add' := ?_, map_smul' := ?_ },fun _ _ => rfl⟩
  · intro x y
    apply positive_ext
    intro v hv
    apply mul_left_cancel₀ (shifted_ne hs hv)
    simp only [linearW, Prod.fst_add, Prod.snd_add,eval_add,mul_add,W_eval]
    ring
  · intro c x
    apply positive_ext
    intro v hv
    apply mul_left_cancel₀ (shifted_ne hs hv)
    simp only [linearW,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_eq_C_mul,
      eval_mul,eval_C,eval_add]
    rw [mul_left_comm _ c]
    simp only [mul_add,W_eval,eval_mul,eval_C]
    ring

def evalMap (n : ℕ) : ℂ[X] →ₗ[ℂ] Limit.Point n where
  toFun := sample n
  map_add' := by intros; funext; simp [sample]
  map_smul' := by intros; funext; simp [sample,smul_eq_C_mul]

def normalMap (w : Normal n m k r) (d : ℕ) (x : ℂ × Param n m k r) :
    Coordinates n m k →ₗ[ℂ] Limit.Point n := by
  classical
  exact if h : sinh x.1 ≠ 0 then
    (evalMap n).comp (((W_linear h (t0 d x.1 x.2) (qMove w d 1 x.2)).choose).comp
      ((leftMap w).prod (rightMap w))) else 0

theorem normal_apply (w : Normal n m k r) (d : ℕ) (x : ℂ × Param n m k r)
    (hs : sinh x.1 ≠ 0) (h : Coordinates n m k) :
    normalMap w d x h = sample n (linearW x.1 (t0 d x.1 x.2) (qMove w d 1 x.2)
      (leftMap w h) (rightMap w h)) := by
  rw [normalMap,dif_pos hs,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.prod_apply,
    (W_linear hs _ _).choose_spec]
  rfl

def part (w : Normal n m k r) (d : ℕ) (x : ℂ × Param n m k r) :
    Limit.Point n := fun i => Auxiliary.scalar x.2.2.1 * pair x.1 (qMove w d 1 x.2) (node i) +
    partialW (k+r+1) m d (monic x.2.1) (first x.2.2.1) (v0 d x.1 x.2) x.1 (node i)

def scaleParam (c : ℂ) (x : Param n m k r) : Param n m k r :=
  (x.1,x.2.1,c • x.2.2)

theorem scale_back (x : Param n m k r) {c : ℂ} (hc : c ≠ 0) :
    scaleParam c (scaleParam c⁻¹ x) = x := by
  simp [scaleParam,smul_smul,hc]

set_option maxHeartbeats 900000 in
theorem linear_output (hs : sinh η ≠ 0) (w : Normal n m k r) (d : ℕ)
    (x : Param n m k r) :
    output w d (η,x) = part w d (η,scaleParam (δ m η) x) +
      normalMap w d (η,scaleParam (δ m η) x) x.2.2 := by
  rw [normal_apply w d (η,scaleParam (δ m η) x) hs x.2.2]
  have he : qMove w d 1 (scaleParam (δ m η) x) = qMove w d (δ m η) x := by
    simp [qMove,q0,scaleParam,smul_eq_C_mul]
  funext i
  rw [Pi.add_apply,part,he]
  rfl

end XXZ.Step61.Chart

end
section
-- Scale
/-! Extraction of the scaled normal coordinates. The inverse operates
only on the image of the linear part. There is no division by a small
sinh(m η) in the limiting argument. -/
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k r : ℕ} {η : ℂ}

set_option maxHeartbeats 1100000 in
theorem analytic_normalMap (w : Normal n m k r) (hm : 2 ≤ m) (hd : d.Coprime m)
    (x : Param n m k r) (u : Coordinates n m k) :
    AnalyticAt ℂ (fun v => normalMap w d v u) (angle d m,x) := by
  let z := (angle d m,x)
  have h : AnalyticAt ℂ (Prod.snd : ℂ × Param n m k r → _) z := analyticAt_snd
  have hm' : 0 < m := by omega
  have hs : sinh (angle d m) ≠ 0 := by simpa using angle_regular hm' hd 1 (by omega) hm
  have hq := (Family.q0_at h d).add
    (Family.constMul (analyticAt_const (v:=(1:ℂ))) (Family.left_at w h))
  have ht := Family.t0_at h hm' (η:=Prod.fst) (d:=d) analyticAt_fst rfl
  refine analyticAt_pi_iff.mpr (fun i => ?_)
  have ha := Family.W_at (Family.const (rightMap w u)) hq (η:=Prod.fst) analyticAt_fst hs (node_pos i)
  have hb := Family.W_at ht (Family.const (leftMap w u)) (η:=Prod.fst) analyticAt_fst hs (node_pos i)
  apply (ha.add hb).congr
  have hc : ContinuousAt (fun v : ℂ × Param n m k r => sinh v.1) z := by fun_prop
  filter_upwards [hc.eventually_ne hs] with v hv
  rw [normal_apply w d v hv,linearW,sample,eval_add]
  rfl

set_option maxHeartbeats 1100000 in
theorem analytic_part (w : Normal n m k r) (hm : 0 < m) (d : ℕ)
    (x : Param n m k r) :
    AnalyticAt ℂ (part w d) (angle d m,x) := by
  let z := (angle d m,x)
  have h : AnalyticAt ℂ (Prod.snd : ℂ × Param n m k r → _) z := analyticAt_snd
  have hq := (Family.q0_at h d).add
    (Family.constMul (analyticAt_const (v:=(1:ℂ))) (Family.left_at w h))
  have hc : AnalyticAt ℂ (fun u : ℂ × Param n m k r => u.2.2.1) z :=
    analyticAt_fst.comp (analyticAt_snd.comp h)
  refine analyticAt_pi_iff.mpr (fun i => ?_)
  exact ((Family.scalar_at hc).mul (hq.pair_eval (η:=Prod.fst) analyticAt_fst (node i))).add
    (Family.part_at (Family.monic_at (x:=fun u : ℂ × Param n m k r => u.2.1)
      (analyticAt_fst.comp h)) (Family.first_at hc)
      (Family.v0_at h hm (η:=Prod.fst) (d:=d) analyticAt_fst rfl)
      (η:=Prod.fst) analyticAt_fst (k+r+1) m d (node i))

theorem rescale (w : Normal n m k r) (hm : 2 ≤ m) (hd : d.Coprime m)
    (x : Param n m k r) (y : Limit.Point n)
    (hi : Function.Injective (normalMap w d (angle d m,x))) :
    ∃ F : ℂ × Param n m k r → Coordinates n m k, AnalyticAt ℂ F (angle d m,x) ∧
      ∀ᶠ v in 𝓝 (angle d m,x), ∀ u : Param n m k r, sinh v.1 ≠ 0 →
      v.2 = scaleParam (δ m v.1) u → output w d (v.1,u) = y → F v = u.2.2 := by
  obtain ⟨F,hF,h⟩ := local_left (normalMap w d) (fun v => y - part w d v)
    (analytic_normalMap w hm hd x) (analyticAt_const.sub (analytic_part w (by omega) d x)) hi
  refine ⟨F,hF,?_⟩
  filter_upwards [h] with v hv
  rintro u hn he ho
  apply hv
  rw [eq_sub_iff_add_eq, add_comm, ←ho,linear_output hn]
  exact congrArg (fun x => part w d (v.1,x) + normalMap w d (v.1,x) u.2.2) he

end XXZ.Step61.Chart

end
