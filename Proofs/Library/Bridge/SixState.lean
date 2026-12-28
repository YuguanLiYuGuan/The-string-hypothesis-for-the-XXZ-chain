import AnnalsGibbs.ClaudeTBAMainI
import AnnalsGibbs.ClaudeTBAMainI6
import AnnalsGibbs.ClaudeTBAMainE3

/-!
The statements of Theorem 6.1 (thm:strong, 13b_precision.tex, l. 5-14) and Theorem 6.2 (thm:fixed, 13c_distinct.tex, l. 2-7) in
the notation of the statement files.

The setting is that of Theorem A(ii), `Regime.StringsCover` in `ClaudeTBAMainH`: laws P_n, boundary terms e, the roots w_n(ω) of a
chain of L = n+2 sites, types with the lengths u_j, the angles θ_{j,k} and the densities ρ_j, and strings S_n(ω).

* `rowPsi`, `endPsi`: the functions Ψ_U of an ordinary row and of a terminal type (l. 29-43), formed with the sums (2.8)
  `Regime.F` and the edge factors (2.7) `Regime.h`;
* `Avail`: x is an available position of Ψ, rL Re p(x) ∈ ℤ + 1/2 with p = σ log Ψ/(2πi rL) (l. 60-61, `avail_iff_phase`);
* `posAxis`, `posPlane`, `posLarge`: the available positions of the type j for Δ ≥ 1, for 0 < α ≤ 1/2, and for 1/2 < α < 1;
* `Laws`: the two laws of Theorem A, conditioned on N = M_L with M_L/L → ν, and the full Gibbs law;
* `StrongStrings`: the first sentence of Theorem 6.1 for a given sequence h;
* `ExpWith c`: the second sentence, for rational angles, with the exponents c(a₁,a₂) for the intervals [a₁,a₂];
* `HasDensity`, `occupiedBy`: the third sentence, on the densities of the available and of the occupied positions;
* `FixedWith c`: Theorem 6.2 with the exponents c(j,a₁,a₂) for the types j and the intervals [a₁,a₂].

Theorem 6.1 is the following assertion.  For every law P in `Laws` and every h : ℕ → ℝ with h_L → ∞ and h_L/L → 0 there are
strings S with `StrongStrings`.  At a rational angle there is a function c > 0 of the interval, which depends neither on the law
nor on h, such that S can be chosen with `ExpWith c`.  `HasDensity` holds for the available positions of the type j with T_j,
and for the occupied positions `occupiedBy S j` with ρ_j.  Theorem 6.2 is the assertion that for Δ ≥ 1 and at irrational angles
there is a function c > 0 of the type and the interval, which depends neither on the law nor on h, such that the strings S can be
chosen with `FixedWith c` at the same time.

Comparison with the text.
* "In Theorem A one can require": S has all properties of Theorem A(ii), and it may depend on the law and on the sequence h.
* "Maximum deviation at most e^{-h_L} with probability tending to one": all members of all strings are considered, also those
  whose centre is near 0.  The distance is that of ℂ/pℤ, L = n+2.
* "On each fixed compact interval avoiding zero, with c > 0 depending on the interval": the order is c, P, h, S, and in
  `ExpWith` the exponent does not depend on the type.  The intervals lie in the set of the centres of physical roots; on the
  circle, where the centres are represented by 0 < x ≤ 2π, they do not contain π and 2π.
* The text does not say in the theorem that the centres are available positions; it says that the available and the occupied
  positions have the densities T_j and ρ_j.  Here the occupied positions are the centres of the strings.  They are available by
  `StrongStrings.pos`, and strings of one type have different centres by `StrongStrings.sep`.  Nothing is asserted about two
  strings of different types, so that the two terminal types may share a position.
* The density of random sets A_n of positions is the limit in probability of the number of the points of A_n in [a₁,a₂], divided
  by rL, for every compact interval on which the phases are defined in the text, that is, without 0 and, on the circle, π.
* The phases are defined at a point x even if Ψ has a removable singularity there: at the length one this is the case exactly at
  the roots w = x.
* For 1/2 < α < 1 the text refers to the transformed convention.  `posLarge` translates its positions to the original rapidities.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main

/-! ### The available positions -/

/-- The point x is an available position of the function Ψ: the value of Ψ at x, by continuity at a removable singularity, is a
negative number. -/
def Avail (Ψ : ℂ → ℂ) (x : ℝ) : Prop := ∃ y : ℝ, 0 < y ∧ Tendsto Ψ (𝓝[≠] (x : ℂ)) (𝓝 (-(y : ℂ)))

theorem avail_iff {Ψ Φ : ℂ → ℂ} {x : ℝ} (h : Ψ =ᶠ[𝓝[≠] (x : ℂ)] Φ) (hc : ContinuousAt Φ x) :
    Avail Ψ x ↔ ∃ y : ℝ, 0 < y ∧ Φ x = -(y : ℂ) := by
  have h1 : Tendsto Ψ (𝓝[≠] (x : ℂ)) (𝓝 (Φ x)) := (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm
  exact exists_congr fun y => and_congr_right fun _ => ⟨fun h2 => tendsto_nhds_unique h1 h2, fun h2 => h2 ▸ h1⟩

/-- `Avail` is the condition rL Re p(x) ∈ ℤ + 1/2 of 13b_precision.tex, l. 60-61, for p = σ log Ψ/(2πiN), N = rL, σ = ±1. -/
theorem avail_iff_phase {Ψ : ℂ → ℂ} {x : ℝ} (hc : ContinuousAt Ψ x) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {N : ℝ} (hN : 0 < N) :
    Avail Ψ x ↔ ∃ k : ℤ, N * (σ * Complex.log (Ψ x) / (2 * π * Complex.I * N)).re = k + 1/2 := by
  have hpi := Real.pi_pos
  have h1 : N * (σ * Complex.log (Ψ x) / (2 * π * Complex.I * N)).re = σ * (Complex.arg (Ψ x) / (2 * π)) := by
    have h2 : (σ : ℂ) * Complex.log (Ψ x) / (2 * π * Complex.I * N) =
        ((σ / (2 * π * N) : ℝ) : ℂ) * (-Complex.I * Complex.log (Ψ x)) := by
      have h3 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have h4 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      push_cast
      field_simp
      rw [Complex.I_sq]; ring
    rw [h2, Complex.re_ofReal_mul]
    have h5 : (-Complex.I * Complex.log (Ψ x)).re = Complex.arg (Ψ x) := by simp [Complex.log_im]
    rw [h5]; field_simp
  rw [avail_iff EventuallyEq.rfl hc, h1]
  have h6 : (∃ y : ℝ, 0 < y ∧ Ψ x = -(y : ℂ)) ↔ Complex.arg (Ψ x) = π := by
    rw [Complex.arg_eq_pi_iff]
    constructor
    · rintro ⟨y, hy, h⟩
      rw [h]; simp [hy]
    · rintro ⟨h2, h3⟩
      exact ⟨-(Ψ x).re, by linarith, Complex.ext (by simp) (by simp [h3])⟩
  have h7 := Complex.neg_pi_lt_arg (Ψ x)
  have h8 := Complex.arg_le_pi (Ψ x)
  rw [h6]
  constructor
  · intro h
    rw [h]
    rcases hσ with rfl | rfl
    · exact ⟨0, by field_simp; norm_num⟩
    · exact ⟨-1, by push_cast; field_simp; norm_num⟩
  · rintro ⟨k, hk⟩
    have h9 : σ * Complex.arg (Ψ x) = (2 * k + 1) * π := by
      field_simp at hk
      linarith
    rcases hσ with rfl | rfl
    · have h10 : (-1 : ℝ) < k := by nlinarith
      have h11 : (k : ℝ) < 1 := by nlinarith
      have h12 : k = 0 := by
        have a1 : (-1 : ℤ) < k := by exact_mod_cast h10
        have a2 : k < (1 : ℤ) := by exact_mod_cast h11
        omega
      rw [h12] at h9; push_cast at h9; linarith
    · have h10 : (-2 : ℝ) < k := by nlinarith
      have h11 : (k : ℝ) < 0 := by nlinarith
      have h12 : k = -1 := by
        have a1 : (-2 : ℤ) < k := by exact_mod_cast h10
        have a2 : k < (0 : ℤ) := by exact_mod_cast h11
        omega
      rw [h12] at h9; push_cast at h9; linarith

section Phases
variable (R : Regime) (e : Bdry) (L : ℕ) (Q : ℂ → ℂ)

/-- Ψ_U = L_U L_Z W₊/(h_u h_{u+v} W₋) of an ordinary row with L_U = F_{0,u}, L_Z = F_{-v,u+v}, W₊ = F_{u+1,u+v+1} and
W₋ = F_{-v,0} at the point w of the line of the centres (l. 17-36): edge i has the argument (w - it')/2 + iη, i ≥ -v.  In (2.7)
and (2.8) the edges have the numbers 0, 1, …; therefore edge i has here the number i + v and w - it' is replaced by
w - i(t' + 2vt).  A change of the numbering multiplies all h_i by a common factor, which cancels in Ψ_U. -/
def rowPsi (t' : ℝ) (u v : ℕ) (w : ℂ) : ℂ :=
  let ζ := w - ((t' + 2 * v * R.t : ℝ) : ℂ) * Complex.I
  R.F e L Q v (u+v) ζ * R.F e L Q 0 (u+2*v) ζ * R.F e L Q (u+v+1) (u+2*v+1) ζ /
    (R.h L (u+v) ζ e * R.h L (u+2*v) ζ e * R.F e L Q 0 v ζ)

/-- Ψ_U = ω_* L_U/L_V of a terminal type with L_U = F_{0,u}, L_V = F_{u,s}, s = u + v (l. 37-43). -/
def endPsi (ω : ℂ) (t' : ℝ) (u v : ℕ) (w : ℂ) : ℂ :=
  let ζ := w - (t' : ℂ) * Complex.I
  ω * R.F e L Q 0 u ζ / R.F e L Q u (u+v) ζ

/-- The available positions of the strings of length j for Δ ≥ 1: t' = jt, u = j, v = 1 (l. 19). -/
def posAxis (j : ℕ) : Set ℝ := {x | Avail (rowPsi R e L Q (j * R.t) j 1) x}

end Phases

open Classical in
/-- The length v of the second triple at the stage of Definition 1.1 that records the j-th triple (u, A, σ). -/
def other (α : ℝ) (j : ℕ) : ℕ := if Reached α j then (pair α j).v else (pair α (j-1)).u

/-- t' = π(1 - σA) for the j-th recorded triple (u, A, σ), so that θ_{j,r} = -t' + (2r-1)a. -/
def height (α : ℝ) (j : ℕ) : ℝ := π * (1 - (entry α j).σ * (entry α j).A)

open Classical in
/-- The available positions of the j-th recorded type for 0 < α ≤ 1/2 and a Baxter polynomial Q with m roots, those at the ends
included.  The type is an ordinary row if the algorithm goes on after stage j, that is, if A > B there; otherwise it is terminal,
α = p/s with s = u + v, and ω_* = (-1)^{pm} is the factor in Q_{i+s} = ω_*Q_i. -/
def posPlane (α : ℝ) (e : Bdry) (L : ℕ) (Q : ℂ → ℂ) (m j : ℕ) : Set ℝ :=
  {x | Avail (if Reached α (j+1) then rowPsi (hyperbolic α) e L Q (height α j) (entry α j).u (other α j) else
    endPsi (hyperbolic α) e L Q ((-1) ^ (⌊α * ((entry α j).u + other α j : ℕ)⌋₊ * m)) (height α j) (entry α j).u (other α j)) x}

/-- The available positions of the j-th type for 1/2 < α < 1.  The conjugation of 01_statement.tex, l. 32-34, gives a chain at the
angle 1-α with the boundary terms `e` and the roots iπ - w, hence with the Baxter polynomial Q(iπ - w) up to a constant.  The
centre x of a string at α is the centre -x of a string of the transformed chain.  For open chains the roots of both chains occur
in pairs ±w, and the mirror images of these roots form a string with the centre x. -/
def posLarge (α : ℝ) (e : Bdry) (L : ℕ) (Q : ℂ → ℂ) (m j : ℕ) : Set ℝ :=
  {x | (if e.r = 1 then -x else x) ∈ posPlane (1-α) e L (fun w => Q (π * Complex.I - w)) m j}

/-! ### The laws -/

section Laws
variable {J h Δ : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h Δ e n) (b z ν : ℝ)

/-- **The two laws of Theorem A** for the chains of the lengths L = n+2 at (b,z): the Gibbs law conditioned on N = M_L, for all
sequences M_L ≤ L with M_L/L → ν, and the full Gibbs law. -/
def Laws : Set (∀ n, Measure (Spins (n+2))) :=
  {P | (∃ M : ℕ → ℕ, (∀ n, M n ≤ n+2) ∧ Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) ∧
    P = fun n => (B n).sector b z (M n)) ∨ P = fun n => (B n).gibbs b z}

end Laws

/-! ### The assertions -/

section Statements
variable (R : Regime) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) (e : Bdry) {m : ∀ n, Ω n → ℕ}
  (w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E) {ι : Type*} (u : ι → ℕ) (θ : ι → ℕ → ℝ) (ρ : ι → ℝ → ℝ)

/-- **Theorem 6.1, first sentence, for the sequence h and the strings S**, where A_n(ω,j) is the set of the available positions of
the type j.  The strings satisfy Theorem A(ii); with probability tending to one, every member of every string has a distance at
most e^{-h_L} from its ideal position, L = n+2, every centre is an available position of the type of its string, and strings of
one type have different centres. -/
structure StrongStrings (A : ∀ n, Ω n → ι → Set ℝ) (h : ℕ → ℝ) (S : ∀ n ω, Choice u (m n ω)) : Prop where
  cover : R.StringsCover P e w u θ ρ S
  dev : Tendsto (fun n => P n {ω | ¬ ∀ s, R.Tight θ (w n ω) (S n ω) (Real.exp (-h (n+2))) s}) atTop (𝓝 0)
  pos : Tendsto (fun n => P n {ω | ¬ ∀ s, (S n ω).cen s ∈ A n ω ((S n ω).typ s)}) atTop (𝓝 0)
  sep : Tendsto (fun n => P n {ω | ¬ ∀ s s', (S n ω).typ s = (S n ω).typ s' → (S n ω).cen s = (S n ω).cen s' → s = s'})
    atTop (𝓝 0)

/-- **Theorem 6.1, second sentence** (rational easy-plane angles), with the exponents c: for every compact interval [a₁,a₂] of
centres of physical roots that does not contain 0, with probability tending to one, all strings with centre in [a₁,a₂] have a
deviation at most e^{-c(a₁,a₂)L}. -/
def ExpWith (c : ℝ → ℝ → ℝ) (S : ∀ n ω, Choice u (m n ω)) : Prop :=
  ∀ a₁ a₂ : ℝ, Icc a₁ a₂ ⊆ R.inner e → Tendsto (fun n => P n {ω | ¬ ∀ s, (S n ω).cen s ∈ Icc a₁ a₂ →
    R.Tight θ (w n ω) (S n ω) (Real.exp (-(c a₁ a₂ * (n+2 : ℕ)))) s}) atTop (𝓝 0)

/-- **Theorem 6.2** with the exponents c: for every type j and every compact interval [a₁,a₂] of centres of physical roots that
does not contain 0 and, on the circle, π, with probability tending to one, all strings of the type j with centre in [a₁,a₂] have a
deviation at most e^{-c(j,a₁,a₂)L}. -/
def FixedWith (c : ι → ℝ → ℝ → ℝ) (S : ∀ n ω, Choice u (m n ω)) : Prop :=
  ∀ j, 1 ≤ u j → ∀ a₁ a₂ : ℝ, Icc a₁ a₂ ⊆ R.inner e → Tendsto (fun n => P n {ω | ¬ ∀ s, (S n ω).typ s = j →
    (S n ω).cen s ∈ Icc a₁ a₂ → R.Tight θ (w n ω) (S n ω) (Real.exp (-(c j a₁ a₂ * (n+2 : ℕ)))) s}) atTop (𝓝 0)

/-- **Theorem 6.1, third sentence**: the random sets A_n of positions have the density T per rL.  For every compact interval
[a₁,a₂] of centres of physical roots that does not contain 0 and, on the circle, π, the number of the points of A_n in [a₁,a₂]
divided by rL converges to ∫_{a₁}^{a₂} T in probability. -/
def HasDensity (A : ∀ n, Ω n → Set ℝ) (T : ℝ → ℝ) : Prop :=
  ∀ a₁ a₂ : ℝ, a₁ ≤ a₂ → Icc a₁ a₂ ⊆ R.inner e → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ¬ ((A n ω ∩ Icc a₁ a₂).Finite ∧
    |((A n ω ∩ Icc a₁ a₂).ncard : ℝ) / (e.r * (n+2) : ℕ) - ∫ x in a₁..a₂, T x| ≤ ε)}) atTop (𝓝 0)

variable {u}

/-- The occupied positions of the type j: the centres of the strings of this type. -/
def occupiedBy (S : ∀ n ω, Choice u (m n ω)) (j : ι) (n : ℕ) (ω : Ω n) : Set ℝ := {x | ∃ s, (S n ω).typ s = j ∧ (S n ω).cen s = x}

end Statements

section Relations
variable {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
  {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {S : ∀ n ω, Choice u (m n ω)}

/-- Larger sets of positions. -/
theorem StrongStrings.mono {ρ : ι → ℝ → ℝ} {A A' : ∀ n, Ω n → ι → Set ℝ} {h : ℕ → ℝ} (hS : StrongStrings R P e w u θ ρ A h S)
    (hA : ∀ n ω j, A n ω j ⊆ A' n ω j) : StrongStrings R P e w u θ ρ A' h S :=
  ⟨hS.cover, hS.dev, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS.pos (fun _ => zero_le) fun _ =>
    measure_mono fun _ hω h2 => hω fun s => hA _ _ _ (h2 s), hS.sep⟩

/-- With exponents that depend neither on the law nor on h, `Regime.FixedTypes` holds. -/
theorem FixedWith.fixedTypes {c : ι → ℝ → ℝ → ℝ} (h : FixedWith R P e w u θ c S) (hc : ∀ j a₁ a₂, 0 < c j a₁ a₂) :
    R.FixedTypes P e w u θ S := fun j hj a₁ a₂ ha => ⟨c j a₁ a₂, hc j a₁ a₂, h j hj a₁ a₂ ha⟩

/-- At rational angles the assertion of Theorem 6.2 is contained in the second sentence of Theorem 6.1. -/
theorem ExpWith.fixedWith {c : ℝ → ℝ → ℝ} (h : ExpWith R P e w u θ c S) : FixedWith R P e w u θ (fun _ => c) S :=
  fun _ _ a₁ a₂ ha => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h a₁ a₂ ha) (fun _ => zero_le) fun _ =>
    measure_mono fun _ hω h2 => hω fun s _ hs => h2 s hs

end Relations

#print axioms avail_iff_phase
#print axioms FixedWith.fixedTypes
#print axioms ExpWith.fixedWith
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
