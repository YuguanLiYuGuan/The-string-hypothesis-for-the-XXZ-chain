import Bridge.ImpRatio

/-!
(6.9) and (6.10), 13c_distinct.tex:94-109, for the functions Z_d(y, b, z) of (6.7) with the rational, the sine and the hyperbolic
weight, i.e. for all Δ > -1.

* `minorZ`: F_ij(δ) = Z_{j-i}(δ + (i+j)η) for i < j, extended by antisymmetry.  `plucker`: all Plücker relations between the F_ij,
  for real b and z, at every δ where the endpoint factors φ(-δ - 2iη) of the four indices do not vanish.  `plucker_step` is (6.9).
* `one_site`: (6.10).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open Filter Set
open scoped Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Distinct.ColumnTrace.Charge.Grid.Impurity (Z Z_zero)
open Distinct.ColumnTrace.Charge.Grid.Impurity.SeriesEnd (all_sources)
open Distinct (Good)
open Distinct.Impurity (clean)

section Minors
variable {W : Q.Weights} (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t)
  (hw : W.s W.η ≠ 0) (z b : ℝ)

/-- F_ij(δ) = Z_{j-i}(δ + (i+j)η) for i < j, extended by antisymmetry (13c_distinct.tex:94-98). -/
def minorZ (W : Q.Weights) (z b : ℝ) (i j : ℤ) (δ : ℂ) : ℂ :=
  if i < j then Z W z b (j-i).toNat (δ + ((i+j : ℤ) : ℂ) * W.η)
  else if j < i then -Z W z b (i-j).toNat (δ + ((i+j : ℤ) : ℂ) * W.η) else 0

theorem minorZ_anti (i j : ℤ) (δ : ℂ) : minorZ W z b j i δ = -minorZ W z b i j δ := by
  unfold minorZ
  rw [add_comm j i]
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left h]
  · subst h; simp
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left h, neg_neg]

theorem minorZ_le {i j : ℤ} (h : i ≤ j) (δ : ℂ) : minorZ W z b i j δ = Distinct.minor (Z W z b) W.η i j δ := by
  unfold minorZ Distinct.minor
  rcases h.lt_or_eq with h | h
  · rw [ite_eq_left h]
  · subst h; simp [Z_zero]

/-- A Plücker relation between ordered indices holds for all indices if F is antisymmetric. -/
theorem alternating {F : ℤ → ℤ → ℂ} (ha : ∀ i j, F j i = -F i j) {C : ℤ → Prop}
    (h : ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → C i → C j → C k → C l → F i j * F k l = F i k * F j l - F i l * F j k)
    (i j k l : ℤ) (hi : C i) (hj : C j) (hk : C k) (hl : C l) : F i j * F k l = F i k * F j l - F i l * F j k := by
  have h3 : ∀ i j k l, i ≤ j → j ≤ k → C i → C j → C k → C l → F i j * F k l = F i k * F j l - F i l * F j k := by
    intro i j k l h1 h2 hi hj hk hl
    rcases le_total k l with h3 | h3
    · exact h i j k l h1 h2 h3 hi hj hk hl
    rcases le_total j l with h4 | h4
    · have e := h i j l k h1 h4 h3 hi hj hl hk
      rw [ha k l] at e; linear_combination -e
    rcases le_total i l with h5 | h5
    · have e := h i l j k h5 h4 h2 hi hl hj hk
      rw [ha k l, ha j l] at e; linear_combination e
    · have e := h l i j k h5 h1 h2 hl hi hj hk
      rw [ha k l, ha j l, ha i l] at e; linear_combination -e
  have h2 : ∀ i j k l, i ≤ j → C i → C j → C k → C l → F i j * F k l = F i k * F j l - F i l * F j k := by
    intro i j k l h1 hi hj hk hl
    rcases le_total j k with h4 | h4
    · exact h3 i j k l h1 h4 hi hj hk hl
    rcases le_total i k with h5 | h5
    · have e := h3 i k j l h5 h4 hi hk hj hl
      rw [ha j k] at e; linear_combination -e
    · have e := h3 k i j l h5 h1 hk hi hj hl
      rw [ha j k, ha i k] at e; linear_combination e
  rcases le_total i j with h4 | h4
  · exact h2 i j k l h4 hi hj hk hl
  · have e := h2 j i k l h4 hj hi hk hl
    rw [ha i j] at e; linear_combination -e

include hp hw

/-- **The Plücker relations between the functions F_ij** (13c_distinct.tex:98-101), for all integers i, j, k, l, all real b and z,
and every δ at which the endpoint factors φ(-δ - 2iη) of the four indices are not zero. -/
theorem plucker {i j k l : ℤ} {δ : ℂ} (hi : clean W i δ) (hj : clean W j δ) (hk : clean W k δ) (hl : clean W l δ) :
    minorZ W z b i j δ * minorZ W z b k l δ =
      minorZ W z b i k δ * minorZ W z b j l δ - minorZ W z b i l δ * minorZ W z b j k δ := by
  obtain ⟨P, hP, -, hI⟩ := all_sources hp hw (StringsIX.TraceLimit.ends fun t => temperatures z _ t) b
  refine alternating (F := fun i j => minorZ W z b i j δ) (fun i j => minorZ_anti z b i j δ) (C := fun i => clean W i δ)
    (fun i j k l h1 h2 h3 hi hj hk hl => ?_) i j k l hi hj hk hl
  have e := (hI.plucker i j k l h1 h2 h3 δ hi hj hk hl).self_of_nhds
  rw [hP] at e
  rw [minorZ_le z b h1, minorZ_le z b h3, minorZ_le z b (h1.trans h2), minorZ_le z b (h2.trans h3),
    minorZ_le z b ((h1.trans h2).trans h3), minorZ_le z b h2]
  linear_combination -e

/-- **(6.9)**: F_{-1,1}F_{0,d} = F_{-1,d}F_{0,1} + F_{1,d}F_{-1,0}, for all real b and z; the paper uses it for d ≥ 2. -/
theorem plucker_step {d : ℤ} {δ : ℂ} (hm : clean W (-1) δ) (h0 : clean W 0 δ) (h1 : clean W 1 δ) (hd : clean W d δ) :
    minorZ W z b (-1) 1 δ * minorZ W z b 0 d δ =
      minorZ W z b (-1) d δ * minorZ W z b 0 1 δ + minorZ W z b 1 d δ * minorZ W z b (-1) 0 δ := by
  linear_combination -plucker hp hw z b hm h0 h1 hd

/-- **(6.10)**: Z_1(y) = e^{bf(y)} with f(y) = [1](φ'(y+η)/φ(y+η) - φ'(y-η)/φ(y-η)) and [1] = 𝗌(η), for all real b and z. -/
theorem one_site {y : ℂ} (hy : Good W 1 y) : Z W z b 1 y = Complex.exp (b * (W.s W.η *
    (logDeriv (Distinct.phi W) (y + W.η) - logDeriv (Distinct.phi W) (y - W.η)))) := by
  obtain ⟨P, hP, -, hI⟩ := all_sources hp hw (StringsIX.TraceLimit.ends fun t => temperatures z _ t) b
  have e := (hI.one y hy).self_of_nhds
  rw [hP] at e
  exact e

/-- Z_d is real analytic in b on ℝ where g_d(y) ≠ 0 (Lemma 6.3). -/
theorem analytic_Z {d : ℕ} (hd : 1 ≤ d) {y : ℂ} (hy : Good W d y) : AnalyticOnNhd ℝ (fun t => Z W z t d y) univ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  exact fun t _ => (((ImpZ.insertion hp hw t z).2 m).2 y hy).1

end Minors

#print axioms plucker
#print axioms plucker_step
#print axioms one_site
#print axioms analytic_Z
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
