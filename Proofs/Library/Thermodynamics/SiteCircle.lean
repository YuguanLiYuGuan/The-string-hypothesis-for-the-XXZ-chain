import XXZ.PhaseFourSiteBlocks

/-! Step65_station §2.1, the two matrix symmetries in (9).
Use one generator V of the cyclic group. The inverse generator
at the conjugate parameter is eliminated in the compatibility
equation by multiplying by its inverse. -/
noncomputable section
open Complex Matrix Metric
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step61.Site.Station
open Step37 Step37.FcWronskian

variable {n : ℕ}

def step (ζ : ℂ) (V : ℂ → FcMat n) : ℕ → ℂ → FcMat n
  | 0, _ => 1
  | k+1, t => V (ζ^k*t) * step ζ V k t

structure Circle (d : ℕ) (ζ : ℂ) (R : ℝ) (M : ℂ → Index n → FcMat n)
    (V B : ℂ → FcMat n) : Prop where
  primitive : IsPrimitiveRoot ζ d
  analyticM : ∀ j, AnalyticOnNhd ℂ (fun t => M t j) (closedBall 0 R)
  analyticV : AnalyticOnNhd ℂ V (closedBall 0 R)
  analyticB : AnalyticOnNhd ℂ B (closedBall 0 R)
  zeroV : V 0 = 1
  zeroB : B 0 = 1
  unitV : ∀ t ∈ closedBall (0:ℂ) R, IsUnit (V t)
  unitB : ∀ t ∈ closedBall (0:ℂ) R, IsUnit (B t)
  period : ∀ t ∈ closedBall (0:ℂ) R, step ζ V d t = 1
  self : ∀ t ∈ closedBall (0:ℂ) R, (B (conj t))ᴴ = B t
  adjoint : ∀ t ∈ closedBall (0:ℂ) R, ∀ j, (M (conj t) j)ᴴ * B t = B t * M t j
  rotate : ∀ t ∈ closedBall (0:ℂ) R, ∀ j, M (ζ*t) j * V t = V t * M t j
  compatible : ∀ t ∈ closedBall (0:ℂ) R, B (ζ*t) * V t = (V (conj (ζ*t)))ᴴ * B t

def Curves (P : Formula n) (η : ℂ) (R : ℝ) : Prop :=
  ∀ k : Index n, ∃ (ζ : ℂ) (θ : ℂ → FcSite n) (V B : ℂ → FcMat n),
    θ 0 = 0 ∧ (∀ t, fcSiteCoordinates n (θ t) = Pi.single k (-(t ^ fcDirectionDegree k))) ∧
    (∀ t ∈ closedBall (0:ℂ) R, ∀ i, ‖θ t i‖ ≤ 1/8) ∧
    Circle (fcDirectionDegree k) ζ R (fun t => recovered P (η,θ t)) V B

end XXZ.Step61.Site.Station

end
