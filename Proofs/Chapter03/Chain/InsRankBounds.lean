import InsRank

/-! Normalized correlations of bounded L² insertions. Each insertion
replaces d or e transfers; p and q count the other transfers at the
two ends and m is the number between them. No identification of the
inserted numerator with a spin trace is needed in this calculation. -/

noncomputable section
namespace XXZ.AnnalsGibbs.Original.Insertion
open Filter Gibbs.Centered Gibbs.Centered.Cluster
open scoped Topology
set_option maxHeartbeats 950000
variable {b Δ z : ℝ} {t : Params → ℂ} {P : Params → H →L[ℂ] H}
  {w : Params} {C γ D : ℝ}

/-- The scalar factor exp(−w₂ L/2) cancels in the ratio. -/
def den (Δ : ℝ) (w : Params) (n : ℕ) : ℂ :=
  pairLeft w ((pairStep Δ w ^ n) rightEnd)

def one (Δ : ℝ) (w : Params) (p d q : ℕ) (A : H →L[ℂ] H) : ℂ :=
  pairLeft w ((pairStep Δ w ^ p) (A ((pairStep Δ w ^ q) rightEnd))) /
    den Δ w (p+d+q)

def two (Δ : ℝ) (w : Params) (p d m e q : ℕ) (A B : H →L[ℂ] H) : ℂ :=
  pairLeft w ((pairStep Δ w ^ p) (A ((pairStep Δ w ^ m)
    (B ((pairStep Δ w ^ q) rightEnd))))) / den Δ w (p+d+m+e+q)

def block (t : Params → ℂ) (w : Params) (d : ℕ) (A : H →L[ℂ] H) :=
  ((t w)⁻¹ ^ d) • A

def bulk (Δ : ℝ) (t : Params → ℂ) (P : Params → H →L[ℂ] H) (w : Params)
    (d : ℕ) (A : H →L[ℂ] H) : ℂ :=
  expectation (transfer Δ t P w) (block t w d A)

theorem factor_den (Δ : ℝ) (t : Params → ℂ) (P : Params → H →L[ℂ] H)
    (w : Params) (n : ℕ) :
    factor (transfer Δ t P w) n = (t w)⁻¹ ^ n * den Δ w n := by
  simp only [factor,transfer,smul_pow,_root_.smul_apply,map_smul,smul_eq_mul,den]

theorem one_ratio (Δ : ℝ) (P : Params → H →L[ℂ] H) (ht : t w ≠ 0)
    (p d q : ℕ) (A : H →L[ℂ] H) :
    one Δ w p d q A =
      single (transfer Δ t P w) p q (block t w d A) / factor (transfer Δ t P w) (p+d+q) := by
  have h := pow_ne_zero (p+d+q) (inv_ne_zero ht)
  rw [factor_den,one,← mul_div_mul_left _ _ h]
  congr 1
  simp only [single,transfer,block,smul_pow,_root_.smul_apply,map_smul,smul_eq_mul,pow_add]
  ring

theorem two_ratio (Δ : ℝ) (P : Params → H →L[ℂ] H) (ht : t w ≠ 0)
    (p d m e q : ℕ) (A B : H →L[ℂ] H) :
    two Δ w p d m e q A B =
      double (transfer Δ t P w) p m q (block t w d A) (block t w e B) /
        factor (transfer Δ t P w) (p+d+m+e+q) := by
  have h := pow_ne_zero (p+d+m+e+q) (inv_ne_zero ht)
  rw [factor_den,two,← mul_div_mul_left _ _ h]
  congr 1
  simp only [double,transfer,block,smul_pow,_root_.smul_apply,map_smul,smul_eq_mul,pow_add]
  ring

theorem bulk_value (hg : Gap (transfer Δ t P w)) (d : ℕ) (A : H →L[ℂ] H)
    {u : H} {ψ : H →L[ℂ] ℂ} (hp : ∀ x, P w x = ψ x • u) :
    bulk Δ t P w d A = (t w)⁻¹ ^ d * ψ (A u) := by
  unfold bulk expectation
  apply (div_eq_iff hg.nonzero).mpr
  simp only [value,amplitude,transfer,block,_root_.smul_apply,hp,map_smul,smul_eq_mul]
  ring

theorem analytic_bulk (ht : AnalyticAt ℂ t w) (ht' : t w ≠ 0)
    (hp : AnalyticAt ℂ P w) (hg : Gap (transfer Δ t P w)) (d : ℕ)
    {A : Params → H →L[ℂ] H} (ha : AnalyticAt ℂ A w) :
    AnalyticAt ℂ (fun v => bulk Δ t P v d (A v)) w := by
  have hv : AnalyticAt ℂ (fun v => P v rightEnd) w := eval_pair hp analyticAt_const
  have hx : AnalyticAt ℂ (fun v => block t v d (A v)) w := ((ht.inv ht').pow d).smul ha
  exact (eval_pair (analytic_pairLeft _) (eval_pair hp (eval_pair hx hv))).div
    (eval_pair (analytic_pairLeft _) hv) hg.nonzero

theorem bulk_le (h : Estimates (transfer Δ t P w) C γ) (d : ℕ) (A : H →L[ℂ] H) :
    ‖bulk Δ t P w d A‖ ≤ oneCost C * ‖block t w d A‖ := by
  have hc := h.nonneg
  rw [bulk,expectation,div_eq_mul_inv,norm_mul]
  refine (mul_le_mul (value_bound h _) h.limit (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_right_comm,← pow_succ]
  have hcost : C^5 ≤ oneCost C := by
    unfold oneCost
    linarith [pow_nonneg hc 5, pow_nonneg hc 9]
  exact mul_le_mul_of_nonneg_right hcost (norm_nonneg _)

theorem one_le (h : Estimates (transfer Δ t P w) C γ)
    (hz : ∀ n, factor (transfer Δ t P w) n ≠ 0) (ht : t w ≠ 0)
    (p d q : ℕ) (A : H →L[ℂ] H) :
    ‖one Δ w p d q A - bulk Δ t P w d A‖ ≤
      oneCost C * ‖block t w d A‖ * Real.exp (-γ*(min p q : ℕ)) := by
  rw [one_ratio Δ P ht]
  exact one_error h (min_le_left p q) (min_le_right p q) (by omega : min p q ≤ p+d+q)
    (hz _) _

/-- The two terms use exactly the same denominator. The rank-one terms
cancel by Cluster.rank_cancel in Cluster.determinant, before taking norms. -/
theorem two_le (h : Estimates (transfer Δ t P w) C γ) (ht : t w ≠ 0)
    (p d m e q : ℕ) (A B : H →L[ℂ] H) :
    ‖two Δ w p d m e q A B -
      one Δ w p d (m+e+q) A * one Δ w (p+d+m) e q B‖ ≤
      4*C^12 * ‖block t w d A‖ * ‖block t w e B‖ * Real.exp (-γ*m) := by
  rw [two_ratio Δ P ht,one_ratio Δ P ht,one_ratio Δ P ht,
    show p+d+(m+e+q) = p+d+m+e+q by omega]
  exact two_error h p d m e q le_rfl _ _

#print axioms one_ratio
#print axioms two_ratio
#print axioms bulk_value
#print axioms analytic_bulk
#print axioms one_le
#print axioms two_le
end XXZ.AnnalsGibbs.Original.Insertion
end
