import StringsIX.RatDifferentOne

/-! Derive the formula for Z₁ from the normalized finite transfer
matrix at the ordinary sites and the thermodynamic ratio. The
perturbed transfer matrix is the ordinary one times the scalar B₁. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
namespace Perturb
variable {W : Q.Weights} {y : ℂ} {t : ℝ} {R : ℕ}

theorem differentiable (W : Q.Weights) (y : ℂ) :
    DifferentiableAt ℂ (B₁ W y) 0 := by
  rw [show B₁ W y = _ from funext (B₁_eq W y)]
  have h₀ := (hasDerivAt_id' (0:ℂ)).div_const 2
  have h₁ := ((phi_analytic W _).differentiableAt.hasDerivAt).comp (0:ℂ)
    (h₀.const_sub (y-W.η))
  have h₂ := ((phi_analytic W _).differentiableAt.hasDerivAt).comp (0:ℂ)
    (h₀.const_add (y+W.η))
  exact ((h₁.fun_mul h₂).div_const _).differentiableAt

def J (W : Q.Weights) (K : ℂ → Physical R) : Physical R :=
  Matrix.of fun i j => 2 * W.s W.η * deriv (fun x => K x i j) 0

def perturbed (W : Q.Weights) (y : ℂ) (K : ℂ → Physical R) (x : ℂ) :=
  B₁ W y x • K x

theorem shift (hy : Good W 1 y) {K : ℂ → Physical R} (hk : K 0 = 1)
    (hd : ∀ i j, DifferentiableAt ℂ (fun x => K x i j) 0) :
    J W (perturbed W y K) =
      J W K + (2 * W.s W.η * deriv (B₁ W y) 0) • (1:Physical R) := by
  ext i j
  simp only [J,perturbed,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [deriv_fun_mul (differentiable W y) (hd i j),B₁_zero hy,hk]
  ring

def exponent (W : Q.Weights) (K : ℂ → Physical R) (A : Physical R) (u : ℝ) :=
  (u:ℂ) • J W K + A

def weight (W : Q.Weights) (K : ℂ → Physical R) (A : Physical R) (u : ℝ) :=
  Matrix.trace (NormedSpace.exp (exponent W K A u))

theorem ratio (hy : Good W 1 y) {K : ℂ → Physical R} (hk : K 0 = 1)
    (hd : ∀ i j, DifferentiableAt ℂ (fun x => K x i j) 0)
    {A : Physical R} {u : ℝ} (hn : weight W K A u ≠ 0) :
    weight W (perturbed W y K) A u / weight W K A u =
      exp (u*site (phi W) W.η (W.s W.η) y) := by
  have he : exponent W (perturbed W y K) A u = exponent W K A u +
      ((u:ℂ)*(2*W.s W.η*deriv (B₁ W y) 0)) • (1:Physical R) := by
    rw [exponent,exponent,shift hy hk hd,smul_add,smul_smul,add_right_comm]
  rw [weight,he]
  exact finite_ratio (exponent W K A u) hn hy u

structure Data (P : Source W t) where
  K : ∀ R, ℂ → Physical R
  charge : ∀ R, Physical R
  normalized : ∀ᶠ R in atTop, K R 0 = 1
  regular : ∀ᶠ R in atTop, ∀ i j, DifferentiableAt ℂ (fun x => K R x i j) 0
  partition : ∀ᶠ u in 𝓝 t, ∀ᶠ R in atTop, weight W (K R) (charge R) u ≠ 0
  limit : ∀ y, Good W 1 y → ∀ᶠ u in 𝓝 t, Tendsto (fun R =>
    weight W (perturbed W y (K R)) (charge R) u / weight W (K R) (charge R) u) atTop
      (𝓝 (P.Z u 1 y))

theorem Data.one {P : Source W t} (H : Data P) (y : ℂ) (hy : Good W 1 y) :
    ∀ᶠ u in 𝓝 t, P.Z u 1 y = exp (u*site (phi W) W.η (W.s W.η) y) := by
  filter_upwards [H.limit y hy,H.partition] with u hL hp
  refine tendsto_nhds_unique hL (tendsto_const_nhds.congr' ?_)
  filter_upwards [H.normalized,H.regular,hp] with R hk hd hn
  exact (ratio hy hk hd hn).symm
end Perturb

#print axioms XXZ.AnnalsGibbs.Distinct.Perturb.differentiable
#print axioms XXZ.AnnalsGibbs.Distinct.Perturb.shift
#print axioms XXZ.AnnalsGibbs.Distinct.Perturb.ratio
#print axioms XXZ.AnnalsGibbs.Distinct.Perturb.Data.one
end XXZ.AnnalsGibbs.Distinct
end
