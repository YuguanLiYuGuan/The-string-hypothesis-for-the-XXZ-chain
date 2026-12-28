import XXZ.PhaseFourMinorConvert

/-! Low rank control in the spacing, phase, transfer coordinates. -/
noncomputable section
open Matrix Real Set
namespace XXZ.Step70.Volume
open Series
variable {I T : Type} {s : Set ℂ} {d K : ℝ}

/-- Each summand is a factor of (7) after removable factors are
cancelled. Multiple copies allow the multiplicity two. -/
structure Scatter (I T : Type) (s : Set ℂ) (d K : ℝ) where
  w : I → ℂ
  u : I → ℂ
  b : T → I → ℂ
  plus : T → I → ℂ
  minus : T → I → ℂ
  mask : T → I → ℂ
  indices : Finset T
  domain : ∀ i, Complex.exp (w i) ∈ s
  bounded : ∀ a ∈ indices, ∀ i, ‖mask a i‖ ≤ 1
  poles : ∀ a ∈ indices, ∀ j, ∀ y ∈ ({plus a j,minus a j} : Set ℂ),
    ‖b a j * pole (b a j) y (u j)‖ ≤ K ∧
    ∀ c ∈ s, 2*d ≤ ‖pole (b a j) y (u j) - c‖

def Scatter.mat (v : Scatter I T s d K) :=
  ∑ a ∈ v.indices, of fun i j => v.mask a i *
    logDeriv (factor (v.w i) (v.b a j) (v.plus a j) (v.minus a j)) (v.u j)

def complexity (s : Set ℂ) (d : ℝ) (hs : IsCompact s) (hd : 0 < d) := (kernels hs hd).choose

theorem Scatter.approx (hs : IsCompact s) (hd : 0 < d) (hK : 0 ≤ K)
    (v : Scatter I T s d K) (m : I → ℕ) (J : Type) (k : ℕ) :
    Decomp (centreInsert m J v.mat) ((v.indices.card*complexity s d hs hd)*k)
      1 (K/d) ((v.indices.card * (2 * (K/d))) * (1/2)^k) := by
  have h := (kernels hs hd).choose_spec v.w v.u v.b v.plus v.minus v.mask v.indices K
    v.domain v.bounded v.poles k
  apply insert_decomp m (by positivity) (by positivity)
  rw [Nat.mul_assoc,show v.indices.card * (2*(K/d)) * (1/2:ℝ)^k =
    v.indices.card * (2*((1/2:ℝ)^k * (K/d))) by ring]
  exact h

end XXZ.Step70.Volume
end
