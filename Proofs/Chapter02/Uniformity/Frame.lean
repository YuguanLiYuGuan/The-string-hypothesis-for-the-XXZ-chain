import Bridge.LinesBasis

/-! The staggered unitary on every column of a fixed sector. The scalar a
accounts for the order of spin reversal and the staggered unitary. -/
noncomputable section
open Filter
open scoped Topology Real Matrix

namespace XXZ.AnnalsGibbs.TBA.Bridge.Lines
open Main Q.Generic Gibbs.Bond.FlipIX
open Q.Generic.ABA.Limit (opFull)
open Q.Generic.ABA.Limit.Negative (coefficient)
open Complex (I)
open Inversion.Reorder.Fusion
open Inversion.Reorder.Fusion.Selection (Frame)

variable {L k : ℕ}

/-- The restriction of aV to the sector with k down spins. -/
def flipFrameMap (L k : ℕ) (a : ℂ) (ha : a * a = 1) :
    EuclideanSpace ℂ (Sector L k) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Sector L k) where
  toFun v := WithLp.toLp 2 fun s => a * sign (Step33.WallCount.bits L s.val) * v s
  invFun v := WithLp.toLp 2 fun s => a * sign (Step33.WallCount.bits L s.val) * v s
  left_inv v := by
    ext s
    simp only [← mul_assoc,
      mul_mul_mul_comm a _ a _, ha, sign_sq, one_mul]
  right_inv v := by
    ext s
    simp only [← mul_assoc,
      mul_mul_mul_comm a _ a _, ha, sign_sq, one_mul]
  map_add' v w := by ext s; simp [mul_add]
  map_smul' c v := by ext s; simp [mul_left_comm]
  norm_map' v := by
    have h : ‖a‖ = 1 := by
      have e := congrArg norm ha
      rw [norm_mul, norm_one] at e
      nlinarith [norm_nonneg a]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun s _ => by simp [h, sign_abs]

def flipFrame (a : ℂ) (ha : a * a = 1) (B : Frame L k) : Frame L k :=
  B.map (flipFrameMap L k a ha)

theorem flipFrame_apply (a : ℂ) (ha : a * a = 1) (B : Frame L k) (i j : Sector L k) :
    flipFrame a ha B i j = a * sign (Step33.WallCount.bits L j.val) * B i j := by
  rw [flipFrame, OrthonormalBasis.map_apply]
  rfl

theorem flipFrame_restr (a : ℂ) (ha : a * a = 1) {B : Frame L k} {i : Sector L k}
    {v : Spins L → ℂ} (h : B i = restr k v) :
    flipFrame a ha B i = restr k (a • (V L *ᵥ v)) := by
  ext j
  rw [flipFrame_apply, h, mul_assoc]
  change a * (sign _ * v _) = a * ((V L *ᵥ v) _)
  rw [V_action]

theorem flipFrame_tendsto (a : ℂ) (ha : a * a = 1) {B : ℕ → Frame L k}
    {C : Frame L k} {i : Sector L k}
    (h : Tendsto (fun n => B n i) atTop (𝓝 (C i))) :
    Tendsto (fun n => flipFrame a ha (B n) i) atTop (𝓝 (flipFrame a ha C i)) := by
  simp only [flipFrame, OrthonormalBasis.map_apply]
  exact ((flipFrameMap L k a ha).continuous.tendsto _).comp h

theorem flipFrame_analytic (a : ℂ) (ha : a * a = 1) {B : ℝ → Frame L k}
    {i j : Sector L k} {r : ℝ} (h : AnalyticAt ℝ (fun x => B x i j) r) :
    AnalyticAt ℝ (fun x => flipFrame a ha (B x) i j) r := by
  simp only [flipFrame_apply]
  exact analyticAt_const.mul h

/- The open chain uses the site order of Selection.transfer itself, so
the argument of the original eigenvalue is exactly -u. -/
private theorem flipOpen {t b d : ℝ} {v : Spins L → ℂ} {f : ℂ → ℂ}
    (hs : ∀ σ, v σ ≠ 0 → Bethe.numberDown σ = k)
    (h : ∀ u, Selection.transfer false L k t b d u *ᵥ (restr k v).ofLp =
      f u • (restr k v).ofLp) (u : ℂ) :
    Selection.transfer false L k (π-t) (-b) (-d) u *ᵥ (restr k (V L *ᵥ v)).ofLp =
      (-1 * f (-u)) • (restr k (V L *ᵥ v)).ofLp := by
  have op (N : ℕ) (t b d : ℝ) (x : ℂ) :
      Selection.transfer false L N t b d x =
        Q.Generic.ABA.Limit.op N (List.finRange L) 1 (I*t)
          (coefficient 1 (I*t) b) (coefficient 1 (I*t) d) x := by
    rw [Q.Generic.ABA.Limit.op_scale one_ne_zero, coeff_ratio, coeff_ratio]
    simp [Selection.transfer]
  have hu := h (-u)
  rw [op] at hu
  have hv := lift_eigenvalue
    (opFull (List.finRange L) 1 (I*t) (coefficient 1 (I*t) b) (coefficient 1 (I*t) d) (-u))
    (fun N => Q.Generic.ABA.Limit.op N (List.finRange L) 1 (I*t)
      (coefficient 1 (I*t) b) (coefficient 1 (I*t) d) (-u))
    (fun N => Q.Generic.ABA.Limit.op_restrict _ _ _ _ _ _) hu
  rw [lift_restr hs] at hv
  have hc := Q.Generic.ABA.Limit.Negative.hyperbolic.open_fields (I*t) (-u) b d
    (Or.inr rfl : _ ∨ List.finRange L = List.finRange L)
  have e : (π : ℂ) * I - I * t = I * ((π - t : ℝ) : ℂ) := by push_cast; ring
  rw [e, neg_neg] at hc
  rw [op]
  refine restr_eigen (fun w s => Q.Generic.ABA.Limit.op_restrict _ _ _ _ _ _ w s) ?_
  rw [hc, Matrix.neg_mulVec, rotate_eigen (V_sq L) hv, neg_one_mul, neg_smul]

private theorem flipPeriodic {t b d : ℝ} {v : Spins L → ℂ} {f : ℂ → ℂ}
    (hs : ∀ σ, v σ ≠ 0 → Bethe.numberDown σ = k)
    (h : ∀ u, Selection.transfer true L k t b d u *ᵥ (restr k v).ofLp =
      f u • (restr k v).ofLp) (u : ℂ) :
    Selection.transfer true L k (π-t) (b + π * L) (-d) u *ᵥ (restr k (V L *ᵥ v)).ofLp =
      ((-1 : ℂ)^k * f (-u)) • (restr k (V L *ᵥ v)).ofLp := by
  have hd (r c e : ℝ) : Selection.transfer true L k r c e =
      Selection.transfer true L k r c 0 := by simp [Selection.transfer]
  rw [hd] at h
  have he : ∀ x, tau L (π - (π - t)) x (.twisted b) *ᵥ v = f x • v := by
    rw [sub_sub_cancel]
    exact tau_of_sel (d := .twisted b) (t := t) (f := f) hs h
  rw [hd]
  exact sel_of_tau (k := k) (tau_alt hs he) u

theorem flipFrame_eigen (a : ℂ) (ha : a * a = 1) {per : Bool} {t b d : ℝ}
    {B : Frame L k} {i : Sector L k} {f : ℂ → ℂ}
    (h : ∀ u, Selection.transfer per L k t b d u *ᵥ (B i).ofLp = f u • (B i).ofLp) (u : ℂ) :
    Selection.transfer per L k (π-t) (if per then b + π * L else -b) (-d) u *ᵥ
      (flipFrame a ha B i).ofLp =
      ((if per then (-1 : ℂ)^k else -1) * f (-u)) • (flipFrame a ha B i).ofLp := by
  let v := (Gibbs.Bond.liftVector (spinBasis B i)).ofLp
  have hs : ∀ σ, v σ ≠ 0 → Bethe.numberDown σ = k := by
    intro σ hn
    by_contra h'
    apply hn
    unfold v Gibbs.Bond.liftVector
    exact dite_eq_right h'
  have hv : B i = restr k v := by
    symm
    ext s
    refine (lift_spinBasis B i s.val).trans ?_
    rw [dite_eq_left s.property]
  rw [hv] at h
  rw [flipFrame_restr a ha hv, restr_smul, WithLp.ofLp_smul, Matrix.mulVec_smul,
    smul_comm _ a]
  apply congrArg (a • ·)
  cases per
  · exact flipOpen hs h u
  · exact flipPeriodic hs h u

#print axioms flipFrame
#print axioms flipFrame_restr
#print axioms flipFrame_tendsto
#print axioms flipFrame_analytic
#print axioms flipFrame_eigen

end XXZ.AnnalsGibbs.TBA.Bridge.Lines
