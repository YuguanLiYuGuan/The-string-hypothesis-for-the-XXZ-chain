import XXZ.PhaseFourHardyAction
import XXZ.PhaseFourStationGap
import Mathlib.Analysis.CStarAlgebra.Matrix
import XXZ.PhaseFourStationDisk

/-! Estimating a station derivative directly on the equivariant space. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)


local notation "⟪" x ", " y "⟫" => inner ℂ x y


open Step33 Step37 Step37.FcWronskian Step61.Site.Station
open scoped Matrix.Norms.Operator
open Matrix Metric
variable {n d : ℕ} {R : ℝ} {a : T}
local notation "ρ" => Matrix.toEuclideanCLM (n:=Word n) (𝕜:=ℂ)
local notation "F" => EuclideanSpace ℂ (Word n)
variable {M : ℂ → Index n → FcMat n} {V B : ℂ → FcMat n} {ζ : ℂ}
set_option maxHeartbeats 1600000

theorem equation (hd : 0 < d) (ha : fourier 1 a = ζ) (hR : 0 < R)
    (hc : Step61.Site.Station.Circle d ζ R M V B) {k j : Index n}
    {p : FcExpr (Index n)}
    (he : ∀ t : ℂ, p.matrix (M t) = ((Pi.single k (-(t^d)) : Index n → ℂ) j) • 1)
    (x : invariants (generator a (spin hR hc.analyticV))) :
    act (operator ha hR hc) p x =
      (Pi.single k (-↑(R^d)) : Index n → ℂ) j • (cover hd ha hR hc).sections.up x := by
  let b := (Pi.single k (-1) : Index n → ℂ) j
  have hb (t : ℂ) : p.matrix (M t) = (b * t^d) • 1 := by
    rw [he]
    by_cases h : j=k <;> simp [b,h]
  have hh : ∀ j (x : invariants (generator a (spin hR hc.analyticV))),
      ∀ᵐ t ∂μ, (operator ha hR hc j x).val t = ρ (M (z R t) j) (x.val t) :=
    fun j y => applied (spin hR (hc.analyticM j)) y.val
  rw [act_one hh hb (U:=(cover hd ha hR hc).sections.up) (fun _ => rfl)]
  by_cases h : j=k <;> simp [b,h]

theorem per_coordinate (hd : 0 < d) (hR : 0 < R)
    (hc : Step61.Site.Station.Circle d ζ R M V B) (k : Index n)
    (P : Index n → FcExpr (Index n))
    (he : ∀ j (t : ℂ), (P j).matrix (M t) =
      ((Pi.single k (-(t^d)) : Index n → ℂ) j) • 1)
    {K : Index n → ℝ} (hK : ∀ j, 0 ≤ K j) (hu : ∀ j t, t ∈ closedBall (0:ℂ) R → ‖ρ (M t j)‖ ≤ K j)
    {r : Word n → ℂ} {b : Index n → ℂ} (hv : star r ⬝ᵥ r = 1)
    (hr : ∀ i, M 0 i *ᵥ r = b i • r) (hl : ∀ i, star r ᵥ* M 0 i = b i • star r)
    (hf : ∀ j, (P j).eval b = 0) (hb : ∀ j, ‖b j‖ ≤ K j) :
    ∃ y, fderiv ℂ (fcValues P) b y = Pi.single k 1 ∧ ∀ j, ‖y j‖ ≤ 2*K j/R^d := by
  obtain ⟨a,ha⟩ := argument hd hc.primitive
  exact Sections.per_entry hv (on_sections hd ha hR hc) hr hl P k (pow_pos hR d)
    (fun j => equation hd ha hR hc (he j)) hf
    (fun j => op_bound ha hR hc j (hK j) (hu j)) hb

theorem column (hd : 0 < d) (hR : 0 < R)
    (hc : Step61.Site.Station.Circle d ζ R M V B) (k : Index n)
    (P : Index n → FcExpr (Index n))
    (he : ∀ j (t : ℂ), (P j).matrix (M t) =
      ((Pi.single k (-(t^d)) : Index n → ℂ) j) • 1)
    {K : ℝ} (hK : 0 ≤ K) (hu : ∀ j t, t ∈ closedBall (0:ℂ) R → ‖ρ (M t j)‖ ≤ K)
    {r : Word n → ℂ} {b : Index n → ℂ} (hv : star r ⬝ᵥ r = 1)
    (hr : ∀ i, M 0 i *ᵥ r = b i • r) (hl : ∀ i, star r ᵥ* M 0 i = b i • star r)
    (hf : ∀ j, (P j).eval b = 0) (hb : ∀ j, ‖b j‖ ≤ K) :
    ∃ y, fderiv ℂ (fcValues P) b y = Pi.single k 1 ∧ ∀ j, ‖y j‖ ≤ 2*K/R^d :=
  per_coordinate hd hR hc k P he (K:=fun _ => K) (fun _ => hK) hu hv hr hl hf hb

end XXZ.Step65.Hardy
end

/-! Numerical cost of passing from entries to Hilbert space norms.
This deliberately uses a coarse dimension bound, since its logarithm
is linear in the number of sites. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace XXZ.Step65.Station
open Step33 Step37 Step37.FcWronskian Det Arithmetic Arithmetic.Near Step70 Step70.Shift Orbits
variable {n m : ℕ} {x δ b : ℝ}
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℝ}
local notation "F" => EuclideanSpace ℂ ι
local notation "ρ" => Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)

theorem vec_sum (x : F) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  have he : ∑ i, (PiLp.single 2 i (x i) : F) = x := by
    ext j
    simp
  refine le_trans (b:=∑ i, ‖(PiLp.single 2 i (x i) : F)‖) ?_ ?_
  · simpa only [he] using norm_sum_le Finset.univ (fun i => (PiLp.single 2 i (x i) : F))
  · simp [PiLp.norm_single]

theorem op_le {A : Matrix ι ι ℂ} (hK : 0 ≤ K) (h : ∀ i j, ‖A i j‖ ≤ K) :
    ‖ρ A‖ ≤ (Fintype.card ι:ℝ)^2*K := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  refine (vec_sum _).trans ?_
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, K * ‖x‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      change ‖∑ j, A i j * x j‖ ≤ _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_mul _ _).le.trans (mul_le_mul (h i j) (PiLp.norm_apply_le x j)
          (norm_nonneg _) hK))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem dim_exp (n : ℕ) : (Fintype.card (Word n):ℝ)^2 ≤ exp (8*n) := by
  have hd : (Fintype.card (Word n):ℝ) ≤ 2^(2*n) := by
    rw [show Fintype.card (Word n) = (2*n).choose n from sector_card _ _]
    exact_mod_cast Nat.choose_le_two_pow (2*n) n
  refine (pow_le_pow_left₀ (by positivity) hd 2).trans ?_
  have h : 2 ≤ exp 2 := le_trans (by norm_num : (2:ℝ) ≤ 2+1) (add_one_le_exp 2)
  have hh := pow_le_pow_left₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) h (2*n)) 2
  refine hh.trans (le_of_eq ?_)
  rw [←exp_nat_mul,←exp_nat_mul]
  push_cast
  congr 1
  ring

theorem growth (hn : 1 ≤ n) (hx : x ∈ Ioo (-2:ℝ) 2) (hd : 0 < δ) (hb : 212 ≤ b)
    (hk : K ≤ exp (200*n)/(δ/4)) (hK : 0 ≤ K) :
    (Fintype.card (Word n):ℝ)^2*K ≤ control n 1 x b δ := by
  refine (mul_le_mul (dim_exp _) hk hK (exp_pos _).le).trans ?_
  have he : 4 ≤ exp 4 := le_trans (by norm_num : (4:ℝ) ≤ 4+1) (add_one_le_exp 4)
  rw [control,pow_one,div_div_eq_mul_div,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd.le
  calc
    _ ≤ exp (8*n) * (exp (200*n) * exp 4) := by gcongr
    _ ≤ _ := by
      rw [←exp_add,←exp_add,exp_le_exp]
      calc
        _ ≤ 212*(n:ℝ)*1 := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
        _ ≤ _ := by have h := one_cost hx; gcongr

theorem vertical (hx : x ∈ Ioo (-2:ℝ) 2) : ‖Complex.sinh (param x)‖ = sigma x := by
  have he : π*angleOf (x/2) = arccos (x/2) := by
    rw [angleOf,mul_div_cancel₀ _ Real.pi_ne_zero]
  rw [param,Ray.atAngle,he,Complex.sinh_mul_I,norm_mul,Complex.norm_I,mul_one,
    ←Complex.ofReal_sin,Complex.norm_real,Real.norm_eq_abs,Real.sin_arccos, abs_of_nonneg (Real.sqrt_nonneg _)]
  have : (x/2)^2 = x^2/4 := by ring
  rw [this]
  rfl

theorem small_radius {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hx : x ∈ Ioo (-2:ℝ) 2) :
    exp (-((212-log c)*cost x)) ≤ c*‖Complex.sinh (param x)‖ := by
  rw [vertical hx]
  have hp := Orbits.pos hx
  have hk := one_cost hx
  have hh := log_nonpos hc.le hc1
  rw [←log_le_log_iff (exp_pos _) (mul_pos hc hp),log_exp,log_mul hc.ne' hp.ne']
  have he : cost x = 1-log (sigma x) := by
    rw [cost,one_div,log_inv,sub_eq_add_neg]
  nlinarith

end XXZ.Step65.Station
end

/-! A normalized common eigenvector in the physical Hilbert space.
For this estimate the parameter need not be the centre of an analytic frame. -/
noncomputable section
open Set Metric Matrix
open scoped Matrix.Norms.Operator InnerProductSpace
namespace XXZ.Step65.Station
open Step37 Step33 Step61.Site Step37.FcWronskian Det Step60.Free
variable {R : ℝ} {n : ℕ} {α : ℂ} {P : Formula n}
    {w : Index n → ℂ} {v : Word n → ℂ} {M : FcMat n} {b : ℂ}
local notation "ρ" => Matrix.toEuclideanCLM (n:=Word n) (𝕜:=ℂ)

theorem normalize_column {Y : Index n → FcMat n}
    (hv : v ≠ 0) (ha : ∀ j, Y j *ᵥ v = w j • v) :
    ∃ r, star r ⬝ᵥ r = 1 ∧ ∀ j, Y j *ᵥ r = w j • r := by
  let x := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
  let c := (‖x‖:ℂ)⁻¹
  refine ⟨c • v,?_,fun j => ?_⟩
  · have hi := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (c • x)
    rw [EuclideanSpace.inner_eq_star_dotProduct,norm_smul,show ‖c‖ = ‖x‖⁻¹ by
      simp [c],inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)] at hi
    rw [dotProduct_comm]
    change (WithLp.ofLp (c • x)) ⬝ᵥ star (WithLp.ofLp (c • x)) = 1
    simpa using hi
  · rw [mulVec_smul,ha,smul_comm]

theorem left_column (hv : star v ⬝ᵥ v = 1) (hr : M *ᵥ v = b • v)
    (hh : Mᴴ = M) : star v ᵥ* M = b • star v := by
  have hs : star v ᵥ* M = star b • star v := by
    rw [←hh,←star_mulVec,hr,star_smul]
  have he : star b = b := by
    have h : star v ⬝ᵥ M *ᵥ v = (star v ᵥ* M) ⬝ᵥ v := dotProduct_mulVec _ _ _
    rw [hr,hs,dotProduct_smul,smul_dotProduct,hv,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h
    exact h.symm
  rwa [he] at hs

theorem value_bound (hv : star v ⬝ᵥ v = 1) (hr : M *ᵥ v = b • v) : ‖b‖ ≤ ‖ρ M‖ := by
  let u := WithLp.toLp 2 v
  have hu : u ≠ 0 := by
    intro he
    have hv' : v = 0 := congrArg WithLp.ofLp he
    simp [hv'] at hv
  have hl : ρ M u = b • u := by
    rw [Matrix.toEuclideanCLM_toLp,hr]
    rfl
  have hh := (ρ M).le_opNorm u
  rw [hl,norm_smul] at hh
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hu)

set_option maxHeartbeats 1800000 in
theorem direction {K : Index n → ℝ} (hP : UnscaledRead P) (he : ∀ θ, Eligible P α θ)
    (hR : 0 < R) (hc : Step61.Site.Station.Curves P α R)
    (hu : ∀ θ : FcSite n, (∀ s, ‖θ s‖ ≤ 1/8) → ∀ j, ‖ρ (recovered P (α,θ) j)‖ ≤ K j)
    (hv : v ≠ 0) (ha : ∀ j, recovered P (α,0) j *ᵥ v = w j • v)
    (hr : R ≤ 1) (k : Index n) :
    ∃ y, fderiv ℂ (mapCoeff n (Complex.cosh α)) w y = Pi.single k 1 ∧
      ∀ j, ‖y j‖ ≤ 2*K j/R^(4*n) := by
  obtain ⟨r,ho,hw⟩ := normalize_column hv ha
  obtain ⟨ζ,θ,V,B,h0,hθ,hb,hc⟩ := hc k
  let Y := fun t => recovered P (α,θ t)
  have hr' (j) : Y 0 j *ᵥ r = w j • r := by unfold Y;rw [h0];exact hw j
  have hl (j) : star r ᵥ* Y 0 j = w j • star r := by
    apply left_column ho (hr' j)
    have hh := hc.adjoint 0 (mem_closedBall_self hR.le) j
    simpa [hc.zeroB,Y] using hh
  have hK (j) : ‖w j‖ ≤ K j := (value_bound ho (hw j)).trans (hu 0 (by simp) j)
  let F := Universal.fixed n (Complex.cosh α)
  have heq (j) (t : ℂ) : (F j).matrix (Y t) =
      ((Pi.single k (-(t^fcDirectionDegree k)) : Index n → ℂ) j) • 1 :=
    (hP.site_equation (he (θ t)) j).trans (by rw [hθ])
  have hd := fcDirectionDegree_pos k
  have hf (j) : (F j).eval w = 0 := by
    have hnr : r ≠ 0 := fun he' => by simp [he'] at ho
    have hme := ((F j).eigen hl hr').2
    rw [heq j 0] at hme
    have hzero : (F j).eval w • r = 0 := by
      rw [←hme]
      simp [zero_pow hd.ne']
    exact (smul_eq_zero.mp hzero).resolve_right hnr
  rw [Universal.fixed_eval]
  obtain ⟨b,hb₁,hb₂⟩ := Hardy.per_coordinate hd hR hc k F heq
    (fun j => (norm_nonneg _).trans (hK j)) (fun j t ht => hu _ (hb t ht) j)
    ho hr' hl hf hK
  refine ⟨b,hb₁,fun j => (hb₂ j).trans ?_⟩
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hK j)))
    (pow_pos hR _) (pow_le_pow_of_le_one hR.le hr (by unfold fcDirectionDegree; omega))

end XXZ.Step65.Station
end

/-! Uniform control in each physical frame. The frame is needed only at
the centre of the disk. -/
noncomputable section
open Filter Set Metric Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step65.Station
open Step37 Step33 Step61.Site Step37.FcWronskian Det Step60.Free
variable {R K : ℝ} {n : ℕ} {x : ℝ} {α : ℂ} {O : Step34.Mat n} {H : ℂ → FcMat n}
    {P : Formula n} {w : Word n → Index n → ℂ}

structure Frames (n : ℕ) (α : ℂ) (R K : ℝ) : Prop where
  coordinate : ∀ {x : ℝ} {O : Step34.Mat n} {H : ℂ → FcMat n} {w : Word n → Index n → ℂ},
    PhysicalFrame x O H → (x:ℂ) = 2*Complex.cosh α →
    (∀ i j, EvalAt α (Step61.Site.column H i α) (fun p => p.w j) (w i j)) →
    ∀ i j, ‖w i j‖ ≤ K
  inverse : ∀ {x : ℝ} {O : Step34.Mat n} {H : ℂ → FcMat n} {w : Word n → Index n → ℂ},
    PhysicalFrame x O H → (x:ℂ) = 2*Complex.cosh α →
    (∀ i j, EvalAt α (Step61.Site.column H i α) (fun p => p.w j) (w i j)) →
    R ≤ 1 → 0 ≤ K → ∀ i, ∃ D : Isotropic.Square n, J (Complex.cosh α) (w i) * D = 1 ∧
      ∀ j k, ‖D j k‖ ≤ 2*K/R^(4*n)

theorem Disk.frames (hd : Disk P α R K) : Frames n α R K :=
  ⟨fun h hx hw => hd.coordinate h hx hw,fun h hx hw => hd.inverse h hx hw⟩

local notation "ρ" => Matrix.toEuclideanCLM (n:=Word n) (𝕜:=ℂ)

set_option maxHeartbeats 1800000 in
theorem frames (hP : UnscaledRead P) (he : ∀ θ, Eligible P α θ) (hR : 0 < R)
    (hc : Step61.Site.Station.Curves P α R)
    (hu : ∀ θ : FcSite n, (∀ s, ‖θ s‖ ≤ 1/8) → ∀ j, ‖ρ (recovered P (α,θ) j)‖ ≤ K) :
    Frames n α R K := by
  constructor
  · intro x O H w h hx hw i j
    have hst : star (Step61.Site.column H i α) = Step61.Site.column H i α := by
      funext k
      simp [Step61.Site.column,Step61.Site.along,←hx,h.at_center,toComplex]
    have ho : star (Step61.Site.column H i α) ⬝ᵥ Step61.Site.column H i α = 1 := by
      rw [hst]
      exact ortho (physical h hx) i
    exact (value_bound ho (action hP (he 0) (hw i) j)).trans (hu 0 (by simp) j)
  · intro x O H w h hx hw hr hK i
    have hv : Step61.Site.column H i α ≠ 0 := by
      intro h0
      have hh : Step61.Site.column H i α ⬝ᵥ Step61.Site.column H i α = 1 :=
        ortho (physical h hx) i
      simp [h0] at hh
    apply right
    exact direction (K:=fun _ => K) hP he hR hc hu hv (action hP (he 0) (hw i)) hr

end XXZ.Step65.Station
end
