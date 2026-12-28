import XXZ.PhaseFourGAnglePhaseRatio

/-! Step 70, step70_fusion.md §7.1 (18) and step70_assignment.md
§2. Combine the three fusion factors and two site terms with the
correct reflection sign. Only the five individual limits and
regularity of the factors on the real axis are required. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles.Phase

variable {α : ℝ}

def siteKernel (θ x : ℝ) := sin θ / (cosh x - cos θ)
def leftLimit (t : Contour.Extension α) := siteKernel (π-t.σ*π*t.A)
def rightLimit (t : Contour.Extension α) := siteKernel (π-t.σ*π*(t.A-2*t.B))
def limitU (t : Contour.Extension α) (x : ℝ) := -leftLimit t x / t.u
def limitZ (t : Contour.Extension α) (x : ℝ) := -rightLimit t x / ((t.u:ℝ)+2*t.v)
def limitW (t : Contour.Extension α) (x : ℝ) :=
  ((t.v:ℝ)+1)/(2*t.v)*rightLimit t x + ((t.v:ℝ)-1)/(2*t.v)*leftLimit t x

theorem siteKernel_eq {σ : ℝ} (h : σ = 1 ∨ σ = -1) {A : ℝ} (hA : |A| < 1) (x : ℝ) :
    siteKernel (π-σ*π*A) x = 2*π*σ*densityKernel A x := by
  have hd := densityKernel_denom hA x
  rcases h with rfl|rfl
  · simp only [siteKernel,densityKernel,one_mul,sin_pi_sub,cos_pi_sub,sub_neg_eq_add]
    field_simp
  · rw [siteKernel,densityKernel,sin_pi_sub,cos_pi_sub]
    simp only [neg_mul,one_mul,sin_neg,cos_neg,sub_neg_eq_add]
    field_simp

theorem combined_limit (t : Contour.Extension α) (x : ℝ) :
    limitU t x + limitZ t x + 2*limitW t x - leftLimit t x - rightLimit t x =
      -t.σ*π*t.phaseDensity x := by
  have hu : 0 < (t.u:ℝ) := Nat.cast_pos.mpr t.hu
  have hv : 0 < (t.v:ℝ) := Nat.cast_pos.mpr t.hv
  have hA : |t.A| < 1 := by
    rw [abs_of_pos (t.lower.trans t.order)]
    exact t.upper
  simp only [limitU,limitZ,limitW,leftLimit,rightLimit,
    siteKernel_eq t.sign hA,siteKernel_eq t.sign (t.gap_lt.trans t.upper),
    Contour.Extension.phaseDensity]
  field_simp
  ring

variable {t : Contour.Extension α} {S : Set ℝ} {F : ℕ → Factors}

/-- Individual logarithmic modulus derivatives, before multiplication
of the factors in (3). The U,Z,W limits are exactly (18). -/
structure Limits (t : Contour.Extension α) (F : ℕ → Factors) (S : Set ℝ) : Prop where
  reg : ∀ᶠ n in atTop, ∀ x ∈ S, (F n).Good x
  U : TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (F n).U) (limitU t) atTop S
  Z : TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (F n).Z) (limitZ t) atTop S
  W : TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (F n).W) (limitW t) atTop S
  T : TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (F n).T) (leftLimit t) atTop S
  G : TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (F n).G) (rightLimit t) atTop S

theorem Limits.psi (h : Limits t F S) :
    TendstoUniformlyOn (fun (n : ℕ) x => rate n x (F n).psi)
      (fun x => -t.σ*π*t.phaseDensity x) atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have he : 0 < ε/6 := by positivity
  filter_upwards [h.reg,Metric.tendstoUniformlyOn_iff.mp h.U _ he,
    Metric.tendstoUniformlyOn_iff.mp h.Z _ he,Metric.tendstoUniformlyOn_iff.mp h.W _ he,
    Metric.tendstoUniformlyOn_iff.mp h.T _ he,Metric.tendstoUniformlyOn_iff.mp h.G _ he]
      with n hr hU hZ hW hT hG x hx
  have h0 := hr x hx
  specialize hU x hx
  specialize hZ x hx
  specialize hW x hx
  specialize hT x hx
  specialize hG x hx
  rw [h0.U.vertical_eq,Real.dist_eq,abs_lt] at hU
  rw [h0.Z.vertical_eq,Real.dist_eq,abs_lt] at hZ
  rw [h0.W.vertical_eq,Real.dist_eq,abs_lt] at hW
  rw [h0.T.vertical_eq,Real.dist_eq,abs_lt] at hT
  rw [h0.G.vertical_eq,Real.dist_eq,abs_lt] at hG
  rw [h0.rate_psi,← combined_limit,Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem Limits.branch (h : Limits t F S) {L : ℕ → ℂ → ℂ}
    (hL : ∀ᶠ n in atTop, ∀ x ∈ S, LocalLog (F n).psi (L n) x) :
    TendstoUniformlyOn (fun n : ℕ => deriv (Phase.branch t.σ n (L n))) t.phaseDensity atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hL,Metric.tendstoUniformlyOn_iff.mp h.psi ε hε] with n hl hp x hx
  have he := hp x hx
  rw [Real.dist_eq] at he
  rw [Real.dist_eq,(hl x hx).branch_deriv]
  have heq : t.phaseDensity x - -(t.σ/π)*rate n x (F n).psi =
      -(t.σ/π)*(-t.σ*π*t.phaseDensity x - rate n x (F n).psi) := by
    rcases t.sign with hσ|hσ <;> rw [hσ] <;> field_simp
    ring
  have hb : |-(t.σ/π)| ≤ 1 := by
    rw [abs_neg,abs_div,abs_of_pos pi_pos,div_le_one pi_pos]
    rcases t.sign with hσ|hσ <;> rw [hσ] <;> norm_num <;> linarith [pi_gt_three]
  rw [heq,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans_lt he

end XXZ.Step70.Angles.Phase
end
