import StringsIX.ClusterIXDet

/-! Boundary error for one insertion. We replace the two exterior
powers separately. The finite partition function in the denominator
also contributes an error from the full length of the chain. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Transfer E}

def value (F : Transfer E) (A : E →L[ℂ] E) :=
  F.left (F.P (A (F.P F.right)))

def expectation (F : Transfer E) (A : E →L[ℂ] E) :=
  value F A / amplitude F

theorem insertion_bound (h : Estimates F C γ) (A U V : E →L[ℂ] E)
    {a b : ℝ} (hu : ‖U‖ ≤ a) (hv : ‖V‖ ≤ b) :
    ‖F.left (U (A (V F.right)))‖ ≤ C * (a * (‖A‖ * (b * C))) := by
  have hc := h.nonneg
  have ha := (norm_nonneg _).trans hu
  have hb := (norm_nonneg _).trans hv
  refine (entry_bound F.left U _ hu).trans ?_
  have h1 : ‖V F.right‖ ≤ b*C := (V.le_opNorm _).trans
    (mul_le_mul hv h.right (norm_nonneg _) hb)
  have h2 : ‖A (V F.right)‖ ≤ ‖A‖*(b*C) := (A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  gcongr
  exact h.left

theorem value_bound (h : Estimates F C γ) (A : E →L[ℂ] E) :
    ‖value F A‖ ≤ C^4 * ‖A‖ :=
  (insertion_bound h A _ _ h.projection h.projection).trans_eq (by ring)

theorem single_error (h : Estimates F C γ) (hp : m ≤ p) (hq : m ≤ q)
    (A : E →L[ℂ] E) :
    ‖single F p q A - value F A‖ ≤ 2*C^4*‖A‖*Real.exp (-γ*m) := by
  let x := F.left (F.P (A ((F.T^q) F.right)))
  have hl := insertion_bound h A _ _ (h.gap_le hp) (h.powers q)
  have hr := insertion_bound h A _ _ h.projection (h.gap_le hq)
  refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_
  simp only [sub_apply,map_sub] at hl hr
  exact (add_le_add hl hr).trans_eq (by ring)

theorem reciprocal_diff {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a⁻¹ - b⁻¹‖ = ‖a - b‖ * ‖a⁻¹‖ * ‖b⁻¹‖ := by
  rw [norm_sub_rev a b,←norm_mul,←norm_mul]
  congr 1
  field_simp

def oneCost (C : ℝ) := 2*C^5+C^9

theorem one_error (h : Estimates F C γ) (hp : m ≤ p) (hq : m ≤ q)
    (hn : m ≤ n) (hz : factor F n ≠ 0) (A : E →L[ℂ] E) :
    ‖single F p q A / factor F n - expectation F A‖ ≤
      oneCost C * ‖A‖ * Real.exp (-γ*m) := by
  have hc := h.nonneg
  rw [expectation,div_eq_mul_inv,div_eq_mul_inv]
  refine (product_diff _ _ _ _).trans ?_
  rw [reciprocal_diff hz h.leading]
  have he := mul_le_mul (single_error h hp hq A) (h.normal n) (norm_nonneg _)
    (by positivity)
  have hf := mul_le_mul (value_bound h A)
    (mul_le_mul (mul_le_mul (h.factor_error hn) (h.normal n) (norm_nonneg _)
      (by positivity)) h.limit (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  exact (add_le_add he hf).trans_eq (by unfold oneCost;ring)

/-- A single base works for both estimates. If an insertion on d sites
costs D^(d+1), the two insertions together cost D^(d+e+2). -/
def base (C D : ℝ) := max (max 1 D) (max (oneCost C*D) (4*C^12*D^2))

theorem base_one (C D : ℝ) : 1 ≤ base C D :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem base_large (C D : ℝ) : D ≤ base C D :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem absorb_one (hc : 0 ≤ C) (hd : 0 ≤ D) (d : ℕ) :
    oneCost C * D^(d+1) ≤ (base C D)^(d+1) := by
  rw [pow_succ,pow_succ,mul_comm (oneCost C),mul_assoc]
  have he : oneCost C * D ≤ base C D :=
    (le_max_left _ _).trans (le_max_right _ _)
  rw [mul_comm D (oneCost C)]
  exact mul_le_mul (pow_le_pow_left₀ hd (base_large C D) d) he
    (by unfold oneCost;positivity) (by have := base_one C D;positivity)

theorem absorb_two (hd : 0 ≤ D) (d e : ℕ) :
    4*C^12 * D^(d+1)*D^(e+1) ≤ (base C D)^(d+e+1) := by
  have he : 4*C^12*D^2 ≤ base C D :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [pow_succ (base C D)]
  calc
    _ = D^(d+e)*(4*C^12*D^2) := by rw [pow_add D d e,pow_succ D d,pow_succ D e];ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hd (base_large C D) (d+e))
      he (by positivity) (by have := base_one C D;positivity)

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.insertion_bound
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.value_bound
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.single_error
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.reciprocal_diff
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.one_error
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.base_one
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.base_large
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.absorb_one
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.absorb_two
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
