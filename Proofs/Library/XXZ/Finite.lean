import Mathlib
import XXZ.Jordan
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace XXZ

/-- Sites carrying down spins in the fixed magnetization sector. -/
abbrev Sector (L M : ℕ) := {s : Finset (Fin L) // s.card = M}

/-- The adjacent transposition on the open bond numbered `j`. -/
def bondSwap {L : ℕ} (j : Fin (L - 1)) : Equiv.Perm (Fin L) :=
  Equiv.swap ⟨j.val, by have := j.isLt; omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩

/-- Parallel spins do not hop. Antiparallel spins exchange their positions. -/
def hop {L M : ℕ} (s : Sector L M) (j : Fin (L - 1)) : Option (Sector L M) :=
  let t : Sector L M := ⟨s.val.map (bondSwap j).toEmbedding, by simp [s.property]⟩
  if t = s then none else some t

noncomputable def bondContribution (Δ home : ℂ) : Option ℂ → ℂ
  | none => -(Δ / 2) * home
  | some away => Δ / 2 * home - away

/-- The zero-field open-chain operator -1/2 ∑ (XX + YY + Δ ZZ), in the spin basis.
The sum has exactly L-1 terms for positive length. -/
noncomputable def openXXZ {L M : ℕ} (Δ : ℂ) (v : Sector L M → ℂ) (s : Sector L M) : ℂ :=
  ∑ j : Fin (L - 1), bondContribution Δ (v s) ((hop s j).map v)

def IsPhysicalEP (L M : ℕ) (Δ : ℂ) : Prop :=
  ∃ μ : ℂ, HasJordanChain (openXXZ (L := L) (M := M) Δ) μ

private def state4 : Fin 6 → Sector 4 2 := ![
  ⟨{0,1}, by decide⟩, ⟨{0,2}, by decide⟩, ⟨{0,3}, by decide⟩,
  ⟨{1,2}, by decide⟩, ⟨{1,3}, by decide⟩, ⟨{2,3}, by decide⟩]

private def orbit4 (s : Sector 4 2) : Fin 3 :=
  if s = state4 0 ∨ s = state4 5 then 0 else
  if s = state4 1 ∨ s = state4 4 then 1 else 2

private theorem states4 : ∀ s : Sector 4 2, ∃ i, state4 i = s := by decide
private theorem classes4 : ∀ i, orbit4 (state4 i) = ![0,1,2,2,1,0] i := by decide
private theorem hops4 : ∀ i : Fin 6, ∀ j : Fin 3,
    (hop (state4 i) j).map orbit4 =
    ![![none,some 1,none],![some 2,some 0,some 2],![some 1,none,some 1],
      ![some 1,none,some 1],![some 2,some 0,some 2],![none,some 1,none]] i j := by decide

private def amplitude4 (a b c : ℂ) : Sector 4 2 → ℂ :=
  ![a,b,c] ∘ orbit4

/-- Direct evaluation on the six spin configurations of the length-four half-filled chain. -/
private theorem action4 (Δ a b c : ℂ) : openXXZ Δ (amplitude4 a b c) =
    amplitude4 (-(Δ/2)*a-b) (-a+3*Δ/2*b-2*c) (-2*b+Δ/2*c) := by
  funext s
  obtain ⟨i,rfl⟩ := states4 s
  simp only [openXXZ, amplitude4, Function.comp_apply, ← Option.map_map, classes4, hops4]
  fin_cases i <;> simp [Fin.sum_univ_succ, bondContribution] <;> ring

private theorem amplitude4_smul (k a b c : ℂ) :
    k • amplitude4 a b c = amplitude4 (k*a) (k*b) (k*c) := by
  funext s
  obtain ⟨i,rfl⟩ := states4 s
  fin_cases i <;> rfl

private theorem amplitude4_add (a b c p q r : ℂ) :
    amplitude4 a b c + amplitude4 p q r = amplitude4 (a+p) (b+q) (c+r) := by
  funext s
  obtain ⟨i,rfl⟩ := states4 s
  fin_cases i <;> rfl

private theorem amplitude4_congr {a b c p q r : ℂ} (ha : a=p) (hb : b=q) (hc : c=r) :
    amplitude4 a b c = amplitude4 p q r := by rw [ha,hb,hc]

/-- At a double root of E³-(Δ²+5)E-4Δ the symmetric eigenvector and its E derivative
give a nontrivial Jordan chain in the physical six-dimensional sector. -/
theorem four_site_jordan {Δ E : ℂ} (hE : E ≠ 0)
    (hP : E^3 - (Δ^2+5)*E - 4*Δ = 0) (hP' : 3*E^2 - (Δ^2+5) = 0) :
    HasJordanChain (openXXZ (L := 4) (M := 2) Δ) (E+Δ/2) := by
  refine ⟨amplitude4 E (-(Δ+E)*E) (2*(Δ+E)), amplitude4 1 (-Δ-2*E) 2, ?_, ?_, ?_⟩
  · intro hz
    exact hE (congrFun hz (state4 0))
  · rw [action4, amplitude4_smul]
    apply amplitude4_congr
    · ring
    · linear_combination hP
    · ring
  · rw [action4, amplitude4_smul, amplitude4_add]
    apply amplitude4_congr
    · ring
    · linear_combination hP'
    · ring

private theorem exists_sextic : ∃ s : ℝ, 2 < s ∧ s < 3 ∧ s^6-12*s^2-20=0 := by
  let f : ℝ → ℝ := fun x => x^6-12*x^2-20
  have hc : Continuous f := by dsimp [f]; fun_prop
  have h₀ : 0 ∈ Set.Ioo (f 2) (f 3) := by constructor <;> norm_num [f]
  obtain ⟨s, hs, hf⟩ := intermediate_value_Ioo (by norm_num : (2:ℝ) ≤ 3) hc.continuousOn h₀
  exact ⟨s, hs.1, hs.2, hf⟩

/-- A purely imaginary anisotropy of modulus strictly greater than four is a physical EP
at length four, with exactly two down spins. -/
theorem four_site_exterior_EP : ∃ t : ℝ, 4 < t ∧ IsPhysicalEP 4 2 (Complex.I * (t : ℂ)) := by
  obtain ⟨s, hs, _, hpoly⟩ := exists_sextic
  have hs₀ : 0 < s := by linarith
  have hcube : (2:ℝ)^3 < s^3 := pow_lt_pow_left₀ hs (by norm_num) (by decide)
  refine ⟨s^3/2, by linarith, Complex.I * (s : ℂ) + (Complex.I * ((s^3/2 : ℝ) : ℂ))/2, ?_⟩
  have hpolyC : (s:ℂ)^6-12*(s:ℂ)^2-20=0 := by exact_mod_cast hpoly
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  apply four_site_jordan
  · exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hs₀.ne')
  · push_cast
    linear_combination (Complex.I*s/4)*hpolyC + (Complex.I*s^3-Complex.I*s^7/4)*hI
  · push_cast
    linear_combination hpolyC/4 + (3*s^2-s^6/4)*hI

theorem four_site_EP_norm_gt_four : ∃ Δ : ℂ, 4 < ‖Δ‖ ∧ IsPhysicalEP 4 2 Δ := by
  obtain ⟨t, ht, he⟩ := four_site_exterior_EP
  refine ⟨Complex.I * (t : ℂ), ?_, he⟩
  simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t)] using ht

end XXZ
