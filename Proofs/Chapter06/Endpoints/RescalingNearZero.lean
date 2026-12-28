import AFYUniform
import AFYMatch
import Bridge.SixChainClass

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Metric
open scoped Topology Real
set_option autoImplicit false

/-- Local parameter y at an excluded point or at infinity.
The site factor is multiplied by scale y. -/
structure EndChart (s c : ℂ → ℂ) (E : Set ℝ) where
  y : ℝ → ℝ
  scale : ℂ → ℂ
  ss : ℂ → ℂ → ℂ
  cc : ℂ → ℂ → ℂ
  scale_an : AnalyticAt ℂ scale 0
  scale_ne : ∀ x : ℝ, x ∉ E → scale (y x) ≠ 0
  ss_an : ∀ a, AnalyticAt ℂ (ss a) 0
  cc_an : ∀ a, AnalyticAt ℂ (cc a) 0
  ss_eq : ∀ (a : ℂ) (x : ℝ), x ∉ E → ss a (y x) = scale (y x) * s ((x:ℂ)/2+a)
  cc_eq : ∀ (a : ℂ) (x : ℝ), x ∉ E → cc a (y x) = scale (y x) * c ((x:ℂ)/2+a)

variable {s c : ℂ → ℂ} {E : Set ℝ}

def Cap (Y : EndChart s c E) {Ω : ℕ → Type*} (N : ℕ → ℕ)
    (g : ∀ n, Ω n → ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ (m : ℕ) (C R : ℝ), 0 ≤ C ∧ 0 < R ∧
    ∀ n, 0 < N n → ∀ i, ∃ A : ℂ → ℂ, DiscBound (N n) C R A ∧
      ∀ x : ℝ, x ∉ E → 0 < |Y.y x| → |Y.y x| ≤ R →
        A (Y.y x) = (Y.y x : ℂ)^m * (Y.scale (Y.y x))^(N n) * g n i (x + a)

def BothClose (h : ℕ → ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (i j : ℕ) (w : ℂ) : Prop :=
  ‖F i j w * F (i+1) (j+1) w / (h i w * h j w) - 1‖ ≤ 1/2

def RowClose (h : ℕ → ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (u v : ℕ) (w : ℂ) : Prop :=
  BothClose h F v (u+v) w ∧ BothClose h F 0 (u+2*v) w ∧
  BothClose h F (u+v) (u+2*v) w ∧ BothClose h F 0 v w

def TerminalClose (h : ℕ → ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (u v : ℕ) (w : ℂ) : Prop :=
  BothClose h F 0 u w ∧ BothClose h F u (u+v) w

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
