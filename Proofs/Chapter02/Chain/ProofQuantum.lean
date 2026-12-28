import AnnalsGibbs.OVIIIJoin
import AnnalsGibbs.FuseVIIReflection
import XXZ.PhaseFourSiteFusionOne

/-!
02_spectrum.tex:336–350. Compute the antisymmetric matrix element on two
fundamental auxiliary spaces before dividing by the crossing factors.
The first (Bool) coordinate is the additional auxiliary at v+η, the
second coordinate is the original auxiliary at v. Only its levels 0,1
are used. Spin.bridge 1 is the six-vertex R on these two coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin

variable (e : Ends) {I : Type}

/-- The diagonal weight on the additional auxiliary spin. -/
def onNew (g : ℝ) (v : ℂ) (f : Space I) : Space I :=
  fun t l x => (if t then e.b g (-v) else e.b g v) * f t l x

/-- The diagonal weight on the original auxiliary spin. -/
def onOld (g : ℝ) (v : ℂ) (f : Space I) : Space I :=
  fun t l x => (if l = 0 then e.b g v else e.b g (-v)) * f t l x

/-- K⁻(v) R(2v+η) K⁻(v+η), without scalar normalization. -/
def pairMinus (v : ℂ) (f : Space I) :=
  e.onOld e.minus v (bridge 1 e.η (2*v+e.η) (e.onNew e.minus (v+e.η) f))

/-- K⁺(v+η) R(−2v−3η) K⁺(v). K⁺(x) itself uses b₊(x+η). -/
def pairPlus (v : ℂ) (f : Space I) :=
  e.onNew e.plus (v+2*e.η) (bridge 1 e.η (-(2*v+3*e.η)) (e.onOld e.plus (v+e.η) f))

theorem b_pair (g : ℝ) (v : ℂ) :
    sinh (2*v+e.η) * e.b g v - sinh e.η * e.b g (-v) = sinh (2*v) * e.b g (v+e.η) ∧
    sinh (2*v+e.η) * e.b g (-v) - sinh e.η * e.b g v = sinh (2*v) * e.b g (-(v+e.η)) := by
  have h₁ := e.b_minus g (2*v) v e.η
  have h₂ := e.b_switch g (2*v) v e.η
  rw [show v - 2*v = -v by ring] at h₁
  rw [show 2*v - v = v by ring] at h₂
  exact ⟨h₁,h₂⟩

/-- Antisymmetric projection of the inner boundary. No entry is divided out. -/
theorem minus_quotient (v : ℂ) (f : Space I) (x : I → Bool) :
    quot (e.pairMinus v f) 0 x =
      sinh (2*v) * e.b e.minus (-(v+e.η)) * e.b e.minus (v+e.η) * quot f 0 x := by
  obtain ⟨h₁,h₂⟩ := e.b_pair e.minus v
  simp only [quot, pairMinus, onOld, onNew, bridge, S, p, ite_true, Bool.false_eq_true, ite_false,
    Nat.one_ne_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, add_zero]
  linear_combination e.b e.minus (-(v+e.η)) * f true 0 x * h₁ -
    e.b e.minus (v+e.η) * f false 1 x * h₂

/-- The outer crossing supplies the only global minus sign. -/
theorem plus_quotient (v : ℂ) (f : Space I) (x : I → Bool) :
    quot (e.pairPlus v f) 0 x =
      -sinh (2*(v+2*e.η)) * e.b e.plus (-(v+e.η)) * e.b e.plus (v+e.η) * quot f 0 x := by
  have ht := e.b_pair e.plus (-(v+2*e.η))
  rw [neg_neg, show -(v+2*e.η) + e.η = -(v+e.η) by ring, neg_neg,
    show 2 * -(v+2*e.η) + e.η = -(2*v+3*e.η) by ring, mul_neg, sinh_neg (2*(v+2*e.η))] at ht
  obtain ⟨h₁,h₂⟩ := ht
  simp only [quot, pairPlus, onOld, onNew, bridge, S, p, ite_true, Bool.false_eq_true, ite_false,
    Nat.one_ne_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, add_zero]
  linear_combination e.b e.plus (v+e.η) * f true 0 x * h₁ -
    e.b e.plus (-(v+e.η)) * f false 1 x * h₂

/-- The same inner boundary as in the existing fusion calculation for M=1. -/
theorem pairMinus_enter {u : ℂ} (hu : u.re ≠ 0) (j : ℕ) (f : Space I) :
    Eqv 1 (e.pairMinus (e.u u j) f) ((e.ap u j 0 * e.ap u j 1) • e.enter u j 1 f) := by
  have h0 := (e.nz hu j 0).1
  have h1 := (e.nz hu j 1).1
  simp only [ap, Nat.add_zero, u_succ] at h0 h1
  intro a l hl x
  interval_cases l <;> cases a <;>
    simp [pairMinus, onOld, onNew, enter, applyDiag, diagAux, inner, bridge, newD, dl,
      S, p, ap, am, u_succ] <;>
    field_simp [h0,h1]

/-- The crossing in the existing leave map carries a global minus sign. -/
theorem pairPlus_leave {u : ℂ} (hu : u.re ≠ 0) (j : ℕ) (f : Space I) :
    Eqv 1 (e.pairPlus (e.u u j) f) ((-(e.cp u j 1 * e.cp u j 2)) • e.leave u j 1 f) := by
  have h1 := (e.nz hu j 1).2.2.1
  have h2 := (e.nz hu j 2).2.2.1
  have hs : e.u u (j+2) = e.u u j + 2*e.η := by rw [u_succ, u_succ]; ring
  have ht : -(2*e.u u j+3*e.η) + e.η = -(2*e.u u j + 2*e.η) := by ring
  simp only [cp, hs, u_succ] at h1 h2
  intro a l hl x
  interval_cases l <;> cases a <;>
    simp only [pairPlus, onNew, bridge, S, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one, zero_mul,
      one_mul, add_zero, ht, sinh_neg] <;>
    simp [onOld, leave, exit0, outer, newD, dr, bb, Zhou.b, p, cp, cm, hs, u_succ] <;>
    field_simp [h1,h2] <;> ring

/-- The one-site identity for the local determinant. -/
theorem local_determinant (η v : ℂ) :
    sinh (v+η)^2 - sinh η ^2 = sinh v * sinh (v+2*η) := by
  have ht := Spin.difference (v+η) v η
  rw [add_sub_cancel_left, show v+η+η = v+2*η by ring] at ht
  linear_combination ht

/-- The product of the two L matrices at every site acts by the scalar
S₀(v) S₂(v) on the one-dimensional quotient, including the empty pass. -/
theorem pass_quotient [DecidableEq I] (η v : ℂ) (a : List I) (f : Space I) (x : I → Bool) :
    quot (jointPass 1 η (fun _ => v) a f) 0 x =
      sinh (v+2*η) ^ a.length * (sinh v ^ a.length * quot f 0 x) := by
  have h := joint_quot 0 η (fun _ => v) a f 0 le_rfl x
  simpa [Pi.smul_apply, smul_eq_mul, pass_zero, bulk, S, Function.comp_def] using h

/-- Input for the rank-one antisymmetric projector. The output functional
is quot f 0, so the diagonal contraction uses the factor 1/2 exactly once. -/
def singlet (y : (I → Bool) → ℂ) : Space I := fun t l x =>
  if t then (if l = 0 then y x / 2 else 0) else (if l = 1 then -(y x / 2) else 0)

theorem singlet_quot (y : (I → Bool) → ℂ) (x : I → Bool) :
    quot (singlet y) 0 x = y x := by
  simp [quot, singlet]

/-- This is exactly (1 − flip)/2 in the two auxiliary spins. -/
theorem antisymmetric_projection (f : Space I) (a b : Bool) (x : I → Bool) :
    singlet (quot f 0) a b.toNat x = (f a b.toNat x - f b a.toNat x) / 2 := by
  cases a <;> cases b <;> simp [singlet, quot]
  ring

/-- The matrix word with two ordinary, unnormalized reflection boundaries. -/
def pairAction [DecidableEq I] (v : ℂ) (a : List I) (f : Space I) :=
  e.pairPlus v (jointPass 1 e.η (fun _ => v) a
    (e.pairMinus v (jointPass 1 e.η (fun _ => v) a.reverse f)))

/-- The numerator in 02:340–343, before any scalar division. -/
theorem quantum_numerator [DecidableEq I] (v : ℂ) (a : List I) (y : (I → Bool) → ℂ) (x : I → Bool) :
    quot (e.pairAction v a (singlet y)) 0 x =
      -(sinh (2*v) * sinh (2*v + 4*e.η)) * e.B (-(v+e.η)) * e.B (v+e.η) *
        sinh v ^ (2*a.length) * sinh (v+2*e.η) ^ (2*a.length) * y x := by
  rw [pairAction, plus_quotient, pass_quotient, minus_quotient, pass_quotient, List.length_reverse,
    singlet_quot, show 2*(v+2*e.η) = 2*v+4*e.η by ring]
  have hb : ∀ u, e.B u = e.b e.plus u * e.b e.minus u := fun _ => rfl
  rw [hb, hb, two_mul a.length, pow_add, pow_add]
  ring

/-- The factor of Z at the last pair of auxiliary indices, m=j+2. -/
theorem zeta_last (u : ℂ) (j : ℕ) :
    e.zeta u 0 (j+1) =
      (∏ k ∈ range j, -(e.cross u 0 (j+1+k) * e.cross u 0 (j+1+k+2))) *
      (-(sinh (2*e.u u j+e.η) * sinh (2*e.u u (j+1)+e.η))) := by
  change (∏ k ∈ range (j+1), -(e.cross u 0 (j+1+k) * e.cross u 0 (j+1+k+2))) = _
  rw [prod_range_succ, show j+1+j = j+j+1 by omega, show j+j+1+2 = j+1+(j+1)+1 by omega,
    e.cross_odd, e.cross_odd, Nat.zero_add, Nat.zero_add]

/-- At any nonzero crossing denominator, the unscaled matrix element
is the product of that denominator and dⱼ aⱼ₊₁ times the physical vector. -/
theorem quantum_at (u : ℂ) (j L : ℕ)
    (hden : -(e.cross u 0 (j+j+1) * e.cross u 0 ((j+1)+(j+1)+1)) ≠ 0)
    (y : (Fin L → Bool) → ℂ) (x : Fin L → Bool) :
    quot (e.pairAction (e.u u j) (List.finRange L) (singlet y)) 0 x =
      (e.lower L u j * e.upper L u (j+1)) * y x *
      (-(e.cross u 0 (j+j+1) * e.cross u 0 ((j+1)+(j+1)+1))) := by
  rw [← div_eq_iff hden, e.cross_odd, e.cross_odd, Nat.zero_add, Nat.zero_add]
  rw [quantum_numerator, List.length_finRange, ← e.determinant, quantum]
  have hs : e.u u (j+2) = e.u u j + 2*e.η := by rw [u_succ, u_succ]; ring
  rw [hs, u_succ, show 2*(e.u u j + 2*e.η) = 2*e.u u j + 4*e.η by ring]
  ring

/-- Spectral shift v=uⱼ. The numerator is evaluated on every physical
vector, and only then divided by the two crossing factors. -/
theorem quantum_normalized {u : ℂ} (hu : u.re ≠ 0) (j L : ℕ)
    (y : (Fin L → Bool) → ℂ) (x : Fin L → Bool) :
    -(e.cross u 0 (j+j+1) * e.cross u 0 ((j+1)+(j+1)+1)) ≠ 0 ∧
    quot (e.pairAction (e.u u j) (List.finRange L) (singlet y)) 0 x /
      (-(e.cross u 0 (j+j+1) * e.cross u 0 ((j+1)+(j+1)+1))) =
      (e.lower L u j * e.upper L u (j+1)) * y x := by
  have hden : -(e.cross u 0 (j+j+1) * e.cross u 0 ((j+1)+(j+1)+1)) ≠ 0 := by
    rw [e.cross_odd, e.cross_odd, Nat.zero_add, Nat.zero_add]
    exact neg_ne_zero.mpr (mul_ne_zero (e.pivot_ne hu j) (e.pivot_ne hu (j+1)))
  exact ⟨hden, (div_eq_iff hden).2 (e.quantum_at u j L hden y x)⟩

#print axioms antisymmetric_projection
#print axioms pairMinus_enter
#print axioms pairPlus_leave
#print axioms zeta_last
#print axioms quantum_numerator
#print axioms quantum_at
#print axioms quantum_normalized
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
