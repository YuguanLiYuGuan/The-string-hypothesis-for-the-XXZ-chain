import AnnalsGibbs.ClaudeTBASys
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Existence and joint real analyticity for the nonlinear equation of a table.

In terms of ex(f) = exp f - 1 the equation Y_j = φ_j(w_j), w = 𝒦 Y + f, reads
ex(Y_j) = β_j ex(w_j) + γ_j ex(2 w_j).  This is an analytic equation in L¹ ∩ C_b, with the
field z and the input f as parameters.  At a solution its derivative in Y is
e^Y (1 - q 𝒦), invertible by the elimination.  The implicit function theorem in the analytic
class gives local solutions, and the Lipschitz bound makes the set of parameters t with a
solution for the input t f closed as well as open.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### The function exp - 1 on L¹ ∩ C_b -/

/-- The coefficients 1/(n+1)!. -/
def e1c (n : ℕ) : ℝ := ((n+1).factorial : ℝ)⁻¹

/-- Σ fⁿ/(n+1)! -/
def E1 (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ := FormalMultilinearSeries.ofScalarsSum e1c f

theorem e1c_pos (n : ℕ) : 0 < e1c n := by unfold e1c; positivity

theorem E1_contDiff : ContDiff ℝ ω E1 := by
  have hr : (FormalMultilinearSeries.ofScalars (ℝ →ᵇ ℝ) e1c).radius = ⊤ := by
    refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto _ _
      (Eventually.of_forall fun n => (e1c_pos n).ne') ?_
    have h1 : (fun n : ℕ => ‖e1c n.succ‖ / ‖e1c n‖) = fun n : ℕ => (((n + 2 : ℕ)) : ℝ)⁻¹ := by
      funext n
      rw [Real.norm_of_nonneg (e1c_pos _).le, Real.norm_of_nonneg (e1c_pos _).le]
      unfold e1c
      rw [Nat.succ_eq_add_one, Nat.factorial_succ (n+1)]
      have := Nat.factorial_pos (n+1)
      push_cast
      field_simp
      ring
    rw [h1]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have h2 := (FormalMultilinearSeries.ofScalars (ℝ →ᵇ ℝ) e1c).hasFPowerSeriesOnBall
    (by rw [hr]; exact ENNReal.coe_lt_top)
  have h3 := h2.analyticOnNhd
  rw [hr, Metric.eball_top] at h3
  exact h3.contDiff

theorem E1_mul (f : ℝ →ᵇ ℝ) (x : ℝ) : E1 f x * f x = Real.exp (f x) - 1 := by
  have h1 : Summable fun n : ℕ => e1c n • f ^ n := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖f‖) fun n => ?_
    rw [norm_smul, Real.norm_of_nonneg (e1c_pos n).le, div_eq_inv_mul]
    refine mul_le_mul ?_ (norm_pow_le f n) (norm_nonneg _) (by positivity)
    unfold e1c
    have := Nat.factorial_pos n
    gcongr
    omega
  have h2 : E1 f = ∑' n : ℕ, e1c n • f ^ n := by
    unfold E1
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
  have h3 := (h1.hasSum.map (evalCLM ℝ x) (evalCLM ℝ x).continuous).mul_right (f x)
  rw [← h2] at h3
  have h4 : (fun n : ℕ => ((evalCLM ℝ x) ∘ fun n : ℕ => e1c n • f ^ n) n * f x) =
      fun n : ℕ => (f x) ^ (n+1) / (n+1).factorial := by
    funext n
    change e1c n * (f ^ n) x * f x = _
    rw [pow_apply, e1c, pow_succ]
    ring
  rw [h4] at h3
  have h5 : HasSum (fun n : ℕ => (f x) ^ n / n.factorial) (Real.exp (f x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (f x)
  have h6 := (hasSum_nat_add_iff' 1).2 h5
  have h7 := h3.unique h6
  simpa using h7

/-- ex(f) = exp f - 1 on L¹ ∩ C_b. -/
def ex (f : BInt) : BInt := mulE (E1 f.fn) f

theorem ex_apply (f : BInt) (x : ℝ) : (ex f).fn x = Real.exp (f.fn x) - 1 := by
  unfold ex
  rw [mulE_apply, E1_mul]

theorem ex_contDiff : ContDiff ℝ ω ex :=
  (mulE.contDiff.comp (E1_contDiff.comp BInt.incl.contDiff)).clm_apply contDiff_id

/-- The bounded continuous function exp f. -/
def expB (f : BInt) : ℝ →ᵇ ℝ := 1 + (ex f).fn

theorem expB_apply (f : BInt) (x : ℝ) : expB f x = Real.exp (f.fn x) := by
  have h : expB f x = 1 + (ex f).fn x := rfl
  rw [h, ex_apply]; ring

/-- Evaluation at a point. -/
def ev (x : ℝ) : BInt →L[ℝ] ℝ := (evalCLM ℝ x).comp BInt.incl

theorem ev_apply (x : ℝ) (f : BInt) : ev x f = f.fn x := rfl

theorem BInt.ext_fn {f g : BInt} (h : ∀ x, f.fn x = g.fn x) : f = g :=
  BInt.ext (BoundedContinuousFunction.ext h)

theorem hasFDerivAt_ex (f : BInt) : HasFDerivAt ex (mulE (expB f)) f := by
  have h1 : HasFDerivAt ex (fderiv ℝ ex f) f :=
    (ex_contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : fderiv ℝ ex f = mulE (expB f) := by
    refine ContinuousLinearMap.ext fun d => BInt.ext_fn fun x => ?_
    have h3 : HasDerivAt (fun t : ℝ => f + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add f
    have h1' : HasFDerivAt ex (fderiv ℝ ex f) (f + (0:ℝ) • d) := by rwa [zero_smul, add_zero]
    have h4' : HasDerivAt (fun t : ℝ => ex (f + t • d)) (fderiv ℝ ex f d) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => f + t • d) (0:ℝ) h1' h3
    have h4 : HasDerivAt (fun t : ℝ => ev x (ex (f + t • d))) (ev x (fderiv ℝ ex f d)) 0 :=
      (ev x).hasFDerivAt.comp_hasDerivAt (0:ℝ) h4'
    have h5 : (fun t : ℝ => ev x (ex (f + t • d))) =
        fun t : ℝ => Real.exp (f.fn x + t * d.fn x) - 1 := by
      funext t
      rw [ev_apply, ex_apply]
      rfl
    have h6 : HasDerivAt (fun t : ℝ => Real.exp (f.fn x + t * d.fn x) - 1)
        (Real.exp (f.fn x + 0 * d.fn x) * d.fn x) 0 := by
      have h7 : HasDerivAt (fun t : ℝ => f.fn x + t * d.fn x) (d.fn x) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (d.fn x)).const_add (f.fn x)
      exact h7.exp.sub_const 1
    rw [h5] at h4
    have h8 := h4.unique h6
    rw [ev_apply] at h8
    rw [h8, mulE_apply, expB_apply, zero_mul, add_zero]
  rwa [h2] at h1

namespace Sys
variable {J : ℕ} (S : Sys J)

/-- Rows 1, …, J as a Banach space. -/
abbrev Tab (J : ℕ) : Type := Fin J → BInt

/-- The entry in row j, zero outside 1, …, J. -/
def rowL (j : ℕ) : Tab J →L[ℝ] BInt :=
  if h : 1 ≤ j ∧ j ≤ J then ContinuousLinearMap.proj (⟨j-1, by omega⟩ : Fin J) else 0

theorem rowL_of (Y : Tab J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    rowL j Y = Y ⟨j-1, by omega⟩ := by
  unfold rowL; rw [dite_eq_left ⟨h1, h2⟩]; rfl

theorem rowL_succ (Y : Tab J) (i : Fin J) : rowL (i+1) Y = Y i := by
  rw [rowL_of Y (by omega) (by omega)]; rfl

theorem rowL_zero (Y : Tab J) : rowL 0 Y = 0 := by
  unfold rowL; rw [dite_eq_right (by omega)]; rfl

theorem rowL_norm (Y : Tab J) (j : ℕ) : ‖rowL j Y‖ ≤ ‖Y‖ := by
  by_cases h : 1 ≤ j ∧ j ≤ J
  · rw [rowL_of Y h.1 h.2]; exact norm_le_pi_norm Y _
  · unfold rowL; rw [dite_eq_right h]; simp

/-- 𝒦 in row i+1 as a bounded operator on the table. -/
def KL (i : Fin J) : Tab J →L[ℝ] BInt :=
  (S.sg (i+1) * S.sg i) • (cvE (S.s (i+1))).comp (rowL i) +
    if (i:ℕ)+1 = J then (cvE S.P).comp (rowL (i+1)) else
      (cvE (S.s (i+1+1))).comp (rowL (i+1+1)) +
        if S.sw (i+1) then (cvE (S.s (i+1+1) ∗ S.V (i+1+1))).comp (rowL (i+1)) else 0

theorem KL_apply (i : Fin J) (Y : Tab J) :
    S.KL i Y = S.K repE (fun j => rowL j Y) (i+1) := by
  unfold KL K
  split_ifs <;> rfl

/-- Values of the deviation of l in row i+1. -/
def dl (f Y : Tab J) (i : Fin J) : BInt := S.KL i Y + f i

theorem dl_eq (f Y : Tab J) (i : Fin J) :
    S.dl f Y i = S.K repE (fun j => rowL j Y) (i+1) + rowL (i+1) f := by
  rw [dl, KL_apply, rowL_succ]

/-- The analytic equation. -/
def F (p : (ℝ × Tab J) × Tab J) : Tab J := fun i =>
  ex (p.2 i) - (S.b₁ (i+1) p.1.1 • ex (S.dl p.1.2 p.2 i) +
    S.b₂ (i+1) p.1.1 • ex ((2:ℝ) • S.dl p.1.2 p.2 i))

theorem F_contDiff : ContDiff ℝ ω S.F := by
  refine contDiff_pi.2 fun i => ?_
  have h1 : ContDiff ℝ ω fun p : (ℝ × Tab J) × Tab J => p.2 i :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J => BInt) i).contDiff).comp contDiff_snd
  have h2 : ContDiff ℝ ω fun p : (ℝ × Tab J) × Tab J => S.dl p.1.2 p.2 i :=
    ((S.KL i).contDiff.comp contDiff_snd).add
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J => BInt) i).contDiff).comp
        (contDiff_snd.comp contDiff_fst))
  have hz : ContDiff ℝ ω fun p : (ℝ × Tab J) × Tab J => p.1.1 := contDiff_fst.comp contDiff_fst
  have h3 := ((S.b₁_an (i+1)).comp hz).smul (ex_contDiff.comp h2)
  have h4 := ((S.b₂_an (i+1)).comp hz).smul (ex_contDiff.comp (h2.const_smul (2:ℝ)))
  exact (ex_contDiff.comp h1).sub (h3.add h4)

/-- A row of the equation F = 0. -/
theorem F_row_iff (z : ℝ) (f Y : Tab J) (i : Fin J) (x : ℝ) : (S.F ((z, f), Y) i).fn x = 0 ↔
    (Y i).fn x = phi (S.b₁ (i+1) z) (S.b₂ (i+1) z) ((S.dl f Y i).fn x) := by
  have hw := S.wt (i+1) z
  have h1 : (S.F ((z, f), Y) i).fn x = Real.exp ((Y i).fn x) -
      den (S.b₁ (i+1) z) (S.b₂ (i+1) z) ((S.dl f Y i).fn x) := by
    change (ex (Y i)).fn x - (S.b₁ (i+1) z * (ex (S.dl f Y i)).fn x +
      S.b₂ (i+1) z * (ex ((2:ℝ) • S.dl f Y i)).fn x) = _
    rw [ex_apply, ex_apply, ex_apply]
    change _ - (_ + _ * (Real.exp (2 * (S.dl f Y i).fn x) - 1)) = _
    unfold den; ring
  rw [h1, sub_eq_zero, ← exp_phi hw, Real.exp_eq_exp]

theorem F_row {z : ℝ} {f Y : Tab J} (h : S.F ((z, f), Y) = 0) (i : Fin J) (x : ℝ) :
    (Y i).fn x = phi (S.b₁ (i+1) z) (S.b₂ (i+1) z) ((S.dl f Y i).fn x) :=
  (S.F_row_iff z f Y i x).1 (by rw [h]; rfl)

/-- Zeros of F are the solutions. -/
theorem F_zero_iff (z : ℝ) (f Y : Tab J) :
    S.F ((z, f), Y) = 0 ↔ S.IsSol repE z (fun j => rowL j f) (fun j => rowL j Y) := by
  constructor
  · intro h
    refine ⟨rowL_zero Y, fun j h1 h2 x => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i : Fin J, j = i + 1 := ⟨⟨j-1, by omega⟩, by simp; omega⟩
    have h3 := S.F_row h i x
    rw [dl_eq] at h3
    change (rowL (i+1) Y).fn x = _
    rw [rowL_succ Y i]
    exact h3
  · intro h
    refine funext fun i => BInt.ext_fn fun x => (S.F_row_iff z f Y i x).2 ?_
    have h3 : (rowL (i+1) Y).fn x = phi (S.b₁ (i+1) z) (S.b₂ (i+1) z)
        ((S.K repE (fun j => rowL j Y) (i+1) + rowL (i+1) f).fn x) :=
      h.2 (i+1) (by omega) (by omega) x
    rwa [rowL_succ Y i, ← dl_eq] at h3

/-- The dependence of a solution on the input. -/
theorem F_lipschitz {z : ℝ} {f f' Y Y' : Tab J} (h : S.F ((z, f), Y) = 0)
    (h' : S.F ((z, f'), Y') = 0) : ‖Y - Y'‖ ≤ 4 * J ^ 2 * ‖f - f'‖ := by
  rw [F_zero_iff] at h h'
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h1 := S.sol_lipschitz repE h h' (B := ‖f - f'‖) (fun j _ _ => by
    rw [← map_sub]; exact rowL_norm _ j) (i+1) (by omega)
  rw [rowL_succ Y i, rowL_succ Y' i] at h1
  refine h1.trans ?_
  have h2 : (((i:ℕ) + 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast i.2
  calc _ ≤ (J:ℝ) * (2 * J * (2 * ‖f - f'‖)) := by gcongr
    _ = _ := by ring

theorem F_unique {z : ℝ} {f Y Y' : Tab J} (h : S.F ((z, f), Y) = 0)
    (h' : S.F ((z, f), Y') = 0) : Y = Y' := by
  have h1 := S.F_lipschitz h h'
  rw [sub_self, norm_zero, mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-! ### The derivative in Y -/

/-- The derivative of F in Y. -/
def dF (z : ℝ) (f Y : Tab J) : Tab J →L[ℝ] Tab J := ContinuousLinearMap.pi fun i =>
  (mulE (expB (Y i))).comp (ContinuousLinearMap.proj i) -
    (S.b₁ (i+1) z • (mulE (expB (S.dl f Y i))).comp (S.KL i) +
      S.b₂ (i+1) z • (mulE (expB ((2:ℝ) • S.dl f Y i))).comp ((2:ℝ) • S.KL i))

theorem hasFDerivAt_F (z : ℝ) (f Y : Tab J) :
    HasFDerivAt (fun Y => S.F ((z, f), Y)) (S.dF z f Y) Y := by
  refine hasFDerivAt_pi.2 fun i => ?_
  have h0 : HasFDerivAt (fun Y : Tab J => Y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J => BInt) i) Y := hasFDerivAt_apply i Y
  have h1 : HasFDerivAt (fun Y : Tab J => S.dl f Y i) (S.KL i) Y :=
    (S.KL i).hasFDerivAt.add_const (f i)
  have h2 := ((hasFDerivAt_ex (S.dl f Y i)).comp Y h1).const_smul (S.b₁ (i+1) z)
  have h3 := ((hasFDerivAt_ex ((2:ℝ) • S.dl f Y i)).comp Y (h1.const_smul (2:ℝ))).const_smul
    (S.b₂ (i+1) z)
  exact ((hasFDerivAt_ex (Y i)).comp Y h0).sub (h2.add h3)

/-- The fillings of a solution. -/
def fil (z : ℝ) (f Y : Tab J) (j : ℕ) : ℝ →ᵇ ℝ :=
  mfl (S.wt j z) (S.K repE (fun j => rowL j Y) j + rowL j f).fn
    (S.K repE (fun j => rowL j Y) j + rowL j f).fn

theorem fil_fill (z : ℝ) (f Y : Tab J) : S.Fill (S.fil z f Y) := S.mfl_fill z _ _

theorem fil_apply (z : ℝ) (f Y : Tab J) (i : Fin J) (x : ℝ) : S.fil z f Y (i+1) x =
    fl (S.b₁ (i+1) z) (S.b₂ (i+1) z) ((S.dl f Y i).fn x) := by
  unfold fil
  rw [← dl_eq, mfl_apply]
  simp

theorem dF_apply {z : ℝ} {f Y : Tab J} (h : S.F ((z, f), Y) = 0) (d : Tab J) (i : Fin J) (x : ℝ) :
    (S.dF z f Y d i).fn x = Real.exp ((Y i).fn x) *
      ((d i).fn x - S.fil z f Y (i+1) x * (S.KL i d).fn x) := by
  have hw := S.wt (i+1) z
  have h1 := S.F_row h i x
  have h3 : Real.exp ((Y i).fn x) * S.fil z f Y (i+1) x =
      S.b₁ (i+1) z * Real.exp ((S.dl f Y i).fn x) +
        2 * S.b₂ (i+1) z * Real.exp (2 * (S.dl f Y i).fn x) := by
    rw [h1, exp_phi hw, fil_apply, fl, mul_div_cancel₀ _ (den_pos hw _).ne']
  change expB (Y i) x * (d i).fn x - (S.b₁ (i+1) z * (expB (S.dl f Y i) x * (S.KL i d).fn x) +
    S.b₂ (i+1) z * (expB ((2:ℝ) • S.dl f Y i) x * (2 * (S.KL i d).fn x))) = _
  have e2 : ((2:ℝ) • S.dl f Y i).fn x = 2 * (S.dl f Y i).fn x := rfl
  rw [expB_apply, expB_apply, expB_apply, e2]
  linear_combination ((S.KL i d).fn x) * h3

theorem dF_invertible {z : ℝ} {f Y : Tab J} (h : S.F ((z, f), Y) = 0) :
    (S.dF z f Y).IsInvertible := by
  have hq := S.fil_fill z f Y
  have hinj : Function.Injective (S.dF z f Y) := by
    refine (injective_iff_map_eq_zero _).2 fun d hd => ?_
    have h1 : ∀ j, 1 ≤ j → j ≤ J → rowL j d =
        0 + repE.mu (S.fil z f Y j) (S.K repE (fun j => rowL j d) j) := by
      intro j h1 h2
      obtain ⟨i, rfl⟩ : ∃ i : Fin J, j = i + 1 := ⟨⟨j-1, by omega⟩, by simp; omega⟩
      refine BInt.ext_fn fun x => ?_
      have h3 := S.dF_apply h d i x
      rw [hd] at h3
      have h4 := (mul_eq_zero.1 h3.symm).resolve_left (Real.exp_pos _).ne'
      rw [zero_add, rowL_succ, ← KL_apply]
      exact sub_eq_zero.1 h4
    have h2 : ∀ j, j ≤ J → rowL j d = 0 := fun j hj =>
      S.lin_unique repE hq (g := fun _ => 0) (Y := fun j => rowL j d) (Y' := fun _ => 0)
        (rowL_zero d) rfl h1 (fun i _ _ => by simp [K]) hj
    funext i
    rw [← rowL_succ d i]
    exact h2 _ (by omega)
  have hsurj : Function.Surjective (S.dF z f Y) := by
    intro g
    obtain ⟨y, h0, h1⟩ := S.lin_exists repE hq fun j => mulE (expB (- rowL j Y)) (rowL j g)
    refine ⟨fun i => y (i+1), funext fun i => BInt.ext_fn fun x => ?_⟩
    have e : ∀ j, j ≤ J → rowL j (fun i : Fin J => y (i+1)) = y j := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [rowL_zero, h0]
      · obtain ⟨i, rfl⟩ : ∃ i : Fin J, j = i + 1 := ⟨⟨j-1, by omega⟩, by simp; omega⟩
        exact rowL_succ _ i
    have h2 : S.KL i (fun i : Fin J => y (i+1)) = S.K repE y (i+1) := by
      rw [KL_apply]
      exact S.K_congr repE (e _ (by omega)) (e _ (by omega)) fun h => e _ (by omega)
    rw [S.dF_apply h, h2]
    have h3 := congrArg (fun u : BInt => u.fn x) (h1 (i+1) (by omega) (by omega))
    have h4 : (y (i+1)).fn x = Real.exp (-(Y i).fn x) * (g i).fn x +
        S.fil z f Y (i+1) x * (S.K repE y (i+1)).fn x := by
      refine h3.trans ?_
      change expB (- rowL (i+1) Y) x * (rowL (i+1) g).fn x + _ = _
      rw [expB_apply, rowL_succ, rowL_succ]
      rfl
    rw [h4, add_sub_cancel_right, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_mul]
  exact ⟨ContinuousLinearEquiv.ofBijective (S.dF z f Y) (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj), ContinuousLinearMap.ext fun _ => rfl⟩

/-- The local analytic solution. -/
theorem local_solution {z : ℝ} {f Y : Tab J} (h : S.F ((z, f), Y) = 0) :
    ∃ G : ℝ × Tab J → Tab J, ContDiffAt ℝ ω G (z, f) ∧ G (z, f) = Y ∧
      ∀ᶠ p in 𝓝 (z, f), S.F (p, G p) = 0 := by
  have h1 : ContDiffAt ℝ ω S.F ((z, f), Y) := S.F_contDiff.contDiffAt
  have h2 : fderiv ℝ S.F ((z, f), Y) ∘L .inr ℝ (ℝ × Tab J) (Tab J) = S.dF z f Y := by
    have h3 : HasFDerivAt S.F (fderiv ℝ S.F ((z, f), Y)) ((z, f), Y) :=
      (S.F_contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h4 := h3.comp Y (hasFDerivAt_prodMk_right (𝕜 := ℝ) (z, f) Y)
    exact h4.unique (S.hasFDerivAt_F z f Y)
  have h5 : (fderiv ℝ S.F ((z, f), Y) ∘L .inr ℝ (ℝ × Tab J) (Tab J)).IsInvertible := by
    rw [h2]; exact S.dF_invertible h
  refine ⟨h1.implicitFunction (by simp) h5, h1.contDiffAt_implicitFunction (by simp) h5,
    h1.implicitFunction_apply_self (by simp) h5, ?_⟩
  filter_upwards [h1.eventually_apply_implicitFunction (by simp) h5] with p hp
  rw [hp, h]

/-- Existence for every field and every input. -/
theorem F_exists (z : ℝ) (f : Tab J) : ∃ Y : Tab J, S.F ((z, f), Y) = 0 := by
  set A : Set ℝ := {t | ∃ Y : Tab J, S.F ((z, t • f), Y) = 0} with hA
  have h0 : (0:ℝ) ∈ A := by
    refine ⟨0, (S.F_zero_iff z _ 0).2 ⟨rowL_zero _, fun j _ _ x => ?_⟩⟩
    have h1 : S.K repE (fun j => rowL j (0 : Tab J)) j + rowL j ((0:ℝ) • f) = 0 := by
      simp [K]
    change (rowL j (0 : Tab J)).fn x = phi _ _
      ((S.K repE (fun j => rowL j (0 : Tab J)) j + rowL j ((0:ℝ) • f)).fn x)
    rw [h1, map_zero]
    exact (phi_zero _ _).symm
  have ho : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    obtain ⟨Y, hY⟩ := ht
    obtain ⟨G, _, _, hG⟩ := S.local_solution hY
    have hc : Tendsto (fun t : ℝ => (z, t • f)) (𝓝 t) (𝓝 (z, t • f)) :=
      Continuous.tendsto (by fun_prop) t
    filter_upwards [hc.eventually hG] with u hu using ⟨_, hu⟩
  have hcl : IsClosed A := by
    refine IsSeqClosed.isClosed fun u t hu ht => ?_
    choose Y hY using hu
    have hC : CauchySeq Y := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      set C : ℝ := 4 * J ^ 2 * ‖f‖ + 1 with hCdef
      have hC0 : 0 < C := by positivity
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ht.cauchySeq (ε / C) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := S.F_lipschitz (hY m) (hY n)
      rw [← sub_smul, norm_smul, ← dist_eq_norm, ← dist_eq_norm] at h1
      have h2 := hN m hm n hn
      calc dist (Y m) (Y n) ≤ 4 * J ^ 2 * (dist (u m) (u n) * ‖f‖) := h1
        _ = (4 * J ^ 2 * ‖f‖) * dist (u m) (u n) := by ring
        _ ≤ C * dist (u m) (u n) := by
            refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
            rw [hCdef]; linarith
        _ < C * (ε / C) := by gcongr
        _ = ε := by field_simp
    obtain ⟨Y₀, hY₀⟩ := cauchySeq_tendsto_of_complete hC
    refine ⟨Y₀, ?_⟩
    have h3 : Tendsto (fun n => ((z, u n • f), Y n)) atTop (𝓝 ((z, t • f), Y₀)) :=
      (tendsto_const_nhds.prodMk_nhds (ht.smul_const f)).prodMk_nhds hY₀
    have h4 := (S.F_contDiff.continuous.tendsto _).comp h3
    exact tendsto_nhds_unique h4 (tendsto_const_nhds.congr fun n => (hY n).symm)
  have h1 : A = univ := IsClopen.eq_univ ⟨hcl, ho⟩ ⟨0, h0⟩
  have h2 : (1:ℝ) ∈ A := by rw [h1]; trivial
  rw [hA] at h2
  simpa using h2

/-- The solution. -/
def sol (p : ℝ × Tab J) : Tab J := (S.F_exists p.1 p.2).choose

theorem sol_spec (p : ℝ × Tab J) : S.F (p, S.sol p) = 0 := (S.F_exists p.1 p.2).choose_spec

/-- Joint real analyticity in the field and the input. -/
theorem sol_contDiff : ContDiff ℝ ω S.sol := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  obtain ⟨G, h1, _, h2⟩ := S.local_solution (S.sol_spec p)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h2] with u hu using S.F_unique (S.sol_spec u) hu

/-- The response of the solution to a change of the input solves the linear equation. -/
theorem sol_deriv (z : ℝ) (f g : Tab J) : ∃ D : Tab J,
    HasDerivAt (fun t : ℝ => S.sol (z, f + t • g)) D 0 ∧
    ∀ i, D i = mulE (S.fil z f (S.sol (z, f)) (i+1)) (S.KL i D + g i) := by
  have h1 : DifferentiableAt ℝ (fun t : ℝ => S.sol (z, f + t • g)) 0 := by
    have h2 : ContDiff ℝ ω fun t : ℝ => S.sol (z, f + t • g) :=
      S.sol_contDiff.comp (contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const)))
    exact (h2.differentiable (by simp)).differentiableAt
  refine ⟨_, h1.hasDerivAt, fun i => BInt.ext_fn fun x => ?_⟩
  set D := deriv (fun t : ℝ => S.sol (z, f + t • g)) 0 with hD
  have h2 := h1.hasDerivAt
  rw [← hD] at h2
  -- the left side
  have h3 : HasDerivAt (fun t : ℝ => (S.sol (z, f + t • g) i).fn x) ((D i).fn x) 0 := by
    have h4 : HasDerivAt (fun t : ℝ => S.sol (z, f + t • g) i) (D i) 0 := hasDerivAt_pi.1 h2 i
    exact (ev x).hasFDerivAt.comp_hasDerivAt (0:ℝ) h4
  -- the right side
  have h5 : HasDerivAt (fun t : ℝ => (S.dl (f + t • g) (S.sol (z, f + t • g)) i).fn x)
      ((S.KL i D + g i).fn x) 0 := by
    have h6 : HasDerivAt (fun t : ℝ => S.dl (f + t • g) (S.sol (z, f + t • g)) i)
        (S.KL i D + g i) 0 := by
      have h7 : HasDerivAt (fun t : ℝ => (f + t • g) i) (g i) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const (g i)).const_add (f i)
      exact ((S.KL i).hasFDerivAt.comp_hasDerivAt (0:ℝ) h2).add h7
    exact (ev x).hasFDerivAt.comp_hasDerivAt (0:ℝ) h6
  have h8 : ∀ t : ℝ, (S.sol (z, f + t • g) i).fn x = phi (S.b₁ (i+1) z) (S.b₂ (i+1) z)
      ((S.dl (f + t • g) (S.sol (z, f + t • g)) i).fn x) := fun t => S.F_row (S.sol_spec _) i x
  have h10 := (hasDerivAt_phi (S.wt (i+1) z) _).comp (0:ℝ) h5
  have h11 := h3.unique (h10.congr_of_eventuallyEq (Eventually.of_forall h8))
  rw [h11, mulE_apply, fil_apply]
  simp

end Sys

#print axioms Sys.sol_contDiff
#print axioms Sys.sol_deriv
end XXZ.AnnalsGibbs.TBA.Plane
end
