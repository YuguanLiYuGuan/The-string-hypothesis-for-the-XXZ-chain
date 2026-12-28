import XXZ.BetheReflectionEquation
import Mathlib.Tactic.LinearCombination

/-! Singlets in adjacent pairs of sites. Adapted from
../lean/XXZ/BetheFusion.lean and BetheFusedVector.lean.
Only the stage with all pairs in singlets is needed here. -/

noncomputable section
namespace XXZ.BetheFusion

def singlet (x y : Bool) : ℂ :=
  match x, y with
  | true, false => 1
  | false, true => -1
  | _, _ => 0

/-- A physical singlet scatters as a scalar when the two site parameters
differ by the crossing parameter. -/
theorem scatter_singlet (a b d c : ℂ) (h : b^2 - c^2 = a*d) (w : Bool → ℂ) :
    second a b c (first b d c (fun s x y => w s * singlet x y)) =
      fun s x y => (a*d) * w s * singlet x y := by
  funext s x y
  cases s <;> cases x <;> cases y <;>
    simp [first, second, singlet] <;>
    first | (solve | ring_nf) | (linear_combination (w false)*h) |
      (linear_combination -(w false)*h) | (linear_combination (w true)*h)

abbrev SpinOp (P : Type*) := (Bool → P → ℂ) → Bool → P → ℂ

/-- Add two external physical sites to a double-row monodromy. The incoming
row acts first, followed by the interior double row and then the outgoing row. -/
def wrapPair {P : Type*} (interior : SpinOp P)
    (incoming outgoing : Amplitude → Amplitude) : SpinOp (Bool × Bool × P) :=
  fun v s p => outgoing (fun t x y => interior
    (fun r z => incoming (fun k i j => v k (i,j,z)) r x y) t p.2.2) s p.1 p.2.1

theorem comp_respectsScale {f g : Amplitude → Amplitude}
    (hf : RespectsScale f) (hg : RespectsScale g) : RespectsScale (f ∘ g) := by
  intro v k
  simp [hg v k, hf (g v) k]

/-- Tensoring an arbitrary interior chain with a new pair reduces to three
explicit spins on every product on which the interior acts by a prescribed
auxiliary-spin map. The physical interior may change from v to v'. -/
theorem wrapPair_reduction {P : Type*} (interior : SpinOp P)
    (incoming outgoing : Amplitude → Amplitude)
    (hi : RespectsScale incoming) (ho : RespectsScale outgoing)
    (aux : (Bool → ℂ) → Bool → ℂ) (v v' : P → ℂ)
    (h : ∀ w : Bool → ℂ, interior (fun s p => w s * v p) = fun s p => aux w s * v' p)
    (input : Amplitude) :
    wrapPair interior incoming outgoing (fun s p => input s p.1 p.2.1 * v p.2.2) =
      fun s p => outgoing (fun t x y => aux (fun r => incoming input r x y) t)
        s p.1 p.2.1 * v' p.2.2 := by
  funext s p
  simp only [wrapPair, hi input, h]
  rw [ho (fun t x y => aux (fun r => incoming input r x y) t) (v' p.2.2)]

open Complex
namespace FusedVector

abbrev Aux := Bool → ℂ
def Config : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Bool × Config n

def pairVac (x y : Bool) : ℂ := if x=false ∧ y=false then 1 else 0

/-- The outermost k pairs are in the vacuum, all remaining pairs are singlets. -/
def stage : (n : ℕ) → ℕ → Config n → ℂ
  | 0, _ => fun _ => 1
  | n+1, 0 => fun p => singlet p.1 p.2.1 * stage n 0 p.2.2
  | n+1, k+1 => fun p => pairVac p.1 p.2.1 * stage n k p.2.2

def incoming (η u t : ℂ) :=
  first (sinh (u+t+η+η)) (sinh (u+t+η)) (sinh η) ∘
    second (sinh (u+t+η)) (sinh (u+t)) (sinh η)

def outgoing (η u t : ℂ) :=
  second (sinh (u-t+η)) (sinh (u-t)) (sinh η) ∘
    first (sinh (u-t)) (sinh (u-t-η)) (sinh η)

def row (η : ℂ) : (n : ℕ) → (Fin n → ℂ) → ℂ → SpinOp (Config n)
  | 0, _, _ => id
  | n+1, t, u => wrapPair (row η n (fun i => t i.succ) u)
      (incoming η u (t 0)) (outgoing η u (t 0))

private theorem isc (η u t : ℂ) : RespectsScale (incoming η u t) :=
  comp_respectsScale (first_respectsScale _ _ _) (second_respectsScale _ _ _)

private theorem osc (η u t : ℂ) : RespectsScale (outgoing η u t) :=
  comp_respectsScale (second_respectsScale _ _ _) (first_respectsScale _ _ _)

def inWeight (η u t : ℂ) := sinh (u+t+η+η)*sinh (u+t)
def outWeight (η u t : ℂ) := sinh (u-t+η)*sinh (u-t-η)

private theorem incoming_singlet (η u t : ℂ) (w : Aux) :
    incoming η u t (fun s x y => w s * singlet x y) =
      fun s x y => w s * singlet x y * inWeight η u t := by
  have h := weight_identity (u+t+η) η
  rw [add_sub_cancel_right] at h
  funext s x y
  cases s <;> cases x <;> cases y <;>
    simp [incoming, first, second, singlet, inWeight] <;>
    first | (solve | ring_nf) | linear_combination w true*h |
      linear_combination w false*h | linear_combination -(w true)*h


private theorem outgoing_singlet (η u t : ℂ) (w : Aux) :
    outgoing η u t (fun s x y => w s * singlet x y) =
      fun s x y => w s * singlet x y * outWeight η u t := by
  unfold outgoing outWeight
  rw [Function.comp_apply, scatter_singlet _ _ _ _ (weight_identity (u-t) η)]
  funext s x y
  ring

def scatterWeight (η u : ℂ) : (n : ℕ) → (Fin n → ℂ) → ℂ
  | 0, _ => 1
  | n+1, t => inWeight η u (t 0) * outWeight η u (t 0) *
      scatterWeight η u n (fun i => t i.succ)

theorem row_on_singlets (η u : ℂ) (n : ℕ) (t : Fin n → ℂ) (w : Aux) :
    row η n t u (fun s p => w s * stage n 0 p) =
      fun s p => (w s * scatterWeight η u n t) * stage n 0 p := by
  induction n generalizing w with
  | zero => simp [row, stage, scatterWeight]
  | succ n ih =>
    let t' := fun i : Fin n => t i.succ
    let K := scatterWeight η u n t'
    have red := wrapPair_reduction (row η n t' u) _ _
      (isc η u (t 0)) (osc η u (t 0)) (fun v s => v s * K)
      (stage n 0) (stage n 0) (ih t') (fun s x y => w s * singlet x y)
    simp only [incoming_singlet] at red
    have who := osc η u (t 0) (fun s x y => w s * singlet x y)
      (inWeight η u (t 0)*K)
    simp only [outgoing_singlet] at who
    simp_rw [mul_assoc (w _ * singlet _ _)] at red
    rw [who] at red
    simpa [row, stage, scatterWeight, t', K, mul_assoc, mul_left_comm, mul_comm] using! red

def alternating : (n : ℕ) → Config n
  | 0 => ()
  | n+1 => (true, false, alternating n)

@[simp] theorem singlets_at_alternating (n : ℕ) : stage n 0 (alternating n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [alternating, stage, singlet] using ih

end FusedVector
end XXZ.BetheFusion
