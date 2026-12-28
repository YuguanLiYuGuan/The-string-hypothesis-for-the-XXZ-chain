import Bridge.LinesThm
import Bridge.SixChainEvents
import Bridge.SixChainRev
import Bridge.SixState
import AnnalsGibbs.ClaudeTBAHot
import AnnalsGibbs.ClaudeTBAMainI6

/-!
The sets 𝒢_L(ε) of Section 1.1 (01_introduction.tex, l. 52-72, 78-81, 241-247) for the finite chains, in every regime.

A vector with M = min(N, L-N) belongs to 𝒢_L(ε) if at most εL of the M roots can be omitted such that the others form disjoint
strings with a maximum deviation at most e^{-√L}.  The deviation is the distance in the rapidity plane.

* `Within`, `InG`: the definition for a list of roots; `InG.fraction`: the fraction 1 - 3ε for M ≥ L/3.
* `inG_of_strong`: Theorem 6.1 for h_L = √L (`StrongStrings`) implies that the probability of 𝒢_L(ε) tends to one.
* `exists_density`, `rootNumber_gibbs`: the limit ν of N/L and the number of roots at a field z ≤ 0.
* `all_fields`: the passage from z ≤ 0 to all real z by the spin reversal of `Bridge.SixChainRev`.
* `AlmostAll`, `almostAll_of`, `number_binomial`: the assertions of Section 1.1 on the Gibbs law and on the number of vectors.

The theorems for the finite chains are in `Bridge.SixChainAll`.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis
open Gibbs.Bond (pressure)

/-! ### The sets 𝒢_L(ε) -/

section Sets
variable (R : Regime) (e : Bdry) {ι : Type*} {u : ι → ℕ} (θ : ι → ℕ → ℝ)

/-- The strings S among the roots r have a maximum deviation at most δ: all centres are centres of physical roots, and every
member is a physical root with a distance at most δ, in the plane ℂ/pℤ, from its ideal position. -/
def Within {m : ℕ} (r : Fin m → ℂ ⊕ R.E) (S : Choice u m) (δ : ℝ) : Prop :=
  ∀ s, S.cen s ∈ R.centres e ∧ ∀ k, ∃ x, r (S.mem s k) = .inl x ∧ R.Phys e x ∧
    ∃ l : ℤ, ‖x - (S.cen s + (θ (S.typ s) (k+1) : ℂ) * Complex.I) - l * R.p‖ ≤ δ

variable (u)

/-- **The vectors of 𝒢_L(ε)** (01_introduction.tex, l. 57-62) in terms of the m = rM roots r of the Baxter polynomial,
M = min(N, L-N): after omitting at most εL of the M roots, counted with multiplicity, one per reflected pair, the others form
disjoint strings with a maximum deviation at most e^{-√L}.  Strings consist of physical roots; hence the roots on the dividing
lines and those at infinity, the losses of degree, are among the omitted ones. -/
def InG (L : ℕ) (ε : ℝ) {m : ℕ} (r : Fin m → ℂ ⊕ R.E) : Prop :=
  ∃ S : Choice u m, Within R e θ r S (Real.exp (-√L)) ∧ (m : ℝ) / e.r - ∑ s, (u (S.typ s) : ℝ) ≤ ε * L

variable {R e u θ}

theorem InG.mono {L : ℕ} {ε ε' : ℝ} {m : ℕ} {r : Fin m → ℂ ⊕ R.E} (h : InG R e u θ L ε r) (hε : ε ≤ ε') : InG R e u θ L ε' r :=
  let ⟨S, h1, h2⟩ := h
  ⟨S, h1, h2.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg L))⟩

/-- In a vector of 𝒢_L(ε) with M ≥ L/3 the strings contain at least the fraction 1 - 3ε of the M roots. -/
theorem InG.fraction {L : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} {r : Fin m → ℂ ⊕ R.E} (h : InG R e u θ L ε r)
    (hm : (L : ℝ) / 3 ≤ (m : ℝ) / e.r) :
    ∃ S : Choice u m, Within R e θ r S (Real.exp (-√L)) ∧ (1 - 3 * ε) * ((m : ℝ) / e.r) ≤ ∑ s, (u (S.typ s) : ℝ) :=
  let ⟨S, h1, h2⟩ := h
  ⟨S, h1, by nlinarith⟩

end Sets

/-! ### From Theorem 6.1 to 𝒢_L(ε) -/

section Strong
variable {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
  {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {ρ : ι → ℝ → ℝ}

open Classical in
/-- **The probability of 𝒢_L(ε) tends to one** for every ε > 0, if the strings of Theorem 6.1 for h_L = √L exist
(`StrongStrings`), the number of roots divided by rL tends to ν, and Σ_j u_jr∫ρ_j = ν. -/
theorem inG_of_strong {A : ∀ n, Ω n → ι → Set ℝ} {S : ∀ n ω, Choice u (m n ω)}
    (h : StrongStrings R P e w u θ ρ A (fun L => √(L:ℝ)) S) {ν : ℝ} (hν : Regime.RootNumber P e m ν)
    (hs : HasSum (fun j => (u j : ℝ) * (e.r * ∫ x in R.centres e, ρ j x)) ν) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ¬ InG R e u θ (n+2) ε (w n ω)}) atTop (𝓝 0) := by
  set g : ι → ℝ := fun j => e.r * ∫ x in R.centres e, ρ j x with hg
  obtain ⟨I, hI⟩ : ∃ I : Finset ι, ν - ε/4 < ∑ j ∈ I, (u j : ℝ) * g j := by
    have h1 : Tendsto (fun I : Finset ι => ∑ j ∈ I, (u j : ℝ) * g j) atTop (𝓝 ν) := by simpa [HasSum] using hs
    exact (h1.eventually (lt_mem_nhds (by linarith : ν - ε/4 < ν))).exists
  set I' := I.filter fun j => 1 ≤ u j with hI'
  have hI2 : ∑ j ∈ I', (u j : ℝ) * g j = ∑ j ∈ I, (u j : ℝ) * g j := Finset.sum_filter_of_ne fun j _ hj => by
    refine Nat.one_le_iff_ne_zero.2 fun h0 => hj ?_
    rw [h0, Nat.cast_zero, zero_mul]
  set A' : ℝ := ∑ j ∈ I', (u j : ℝ) with hA
  have hA0 : 0 ≤ A' := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  set δ : ℝ := ε / (4 * (A' + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδA : A' * δ ≤ ε / 4 := by
    rw [hδ, show A' * (ε / (4 * (A' + 1))) = ε / 4 * (A' / (A' + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  have hbad := (tendsto_finsetSum I' fun j hj => h.cover.cen j (Finset.mem_filter.1 hj).2 (fun _ => 1) continuous_const
    ⟨1, fun _ => by simp⟩ (fun _ => rfl) δ hδ0).add ((h.cover.dev 1 one_pos).add (h.dev.add (hν (ε/4) (by positivity))))
  simp only [Finset.sum_const_zero, add_zero] at hbad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad (fun _ => zero_le) fun n => ?_
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans (add_le_add (measure_biUnion_finset_le I' _)
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))))
  by_contra hω'
  simp only [mem_union, mem_iUnion, not_or, not_exists, mem_ofPred_eq, not_not, not_le, one_mul] at hω'
  obtain ⟨h2, h3, h4, h5⟩ := hω'
  refine hω ⟨S n ω, fun s => ⟨(h3 s).1, fun k => ?_⟩, ?_⟩
  · obtain ⟨x, h6, h7⟩ := h4 s k
    obtain ⟨x', h8, h9, -⟩ := (h3 s).2 k
    obtain rfl : x = x' := Sum.inl_injective (h6.symm.trans h8)
    exact ⟨x, h6, h9, h7⟩
  · have hL : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
    have h6 := (Regime.count_ge (S n ω) I' (K := univ) (C := univ) (g := fun _ => 1) (fun _ => mem_univ _)
      fun x _ => ⟨zero_le_one, le_rfl, fun h => (h (mem_univ x)).elim⟩).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _)
    have h8 : ν - ε/4 - A' * δ ≤ (∑ i ∈ I', (u i : ℝ) * (∑ s, if (S n ω).typ s = i then (1:ℝ) else 0)) / ((n+2 : ℕ) : ℝ) := by
      calc ν - ε/4 - A' * δ ≤ ∑ i ∈ I', (u i : ℝ) * g i - A' * δ := by linarith
        _ = ∑ i ∈ I', (u i : ℝ) * (g i - δ) := by
            rw [hA, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ I', (u i : ℝ) * ((∑ s, if (S n ω).typ s = i then (1:ℝ) else 0) / ((n+2 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 (h2 i hi)).1]) (Nat.cast_nonneg _)
        _ = _ := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ => by ring
    rw [le_div_iff₀ hL] at h8
    have h9 : (m n ω : ℝ) / e.r < (ν + ε/4) * ((n+2 : ℕ) : ℝ) := by
      have h10 : (m n ω : ℝ) / (e.r * (n+2) : ℕ) < ν + ε/4 := by linarith [(abs_lt.1 h5).2]
      rw [Nat.cast_mul, ← div_div, div_lt_iff₀ hL] at h10
      exact h10
    linarith [mul_le_mul_of_nonneg_right hδA hL.le, mul_pos hε hL]
end Strong

/-! ### The field and the number of roots -/

section Field

/-- The pressure is even in z, hence its derivative is odd. -/
theorem deriv_neg {b Δ z a : ℝ} (h : HasDerivAt (pressure b Δ) a z) : HasDerivAt (pressure b Δ) (-a) (-z) := by
  have h1 : HasDerivAt (fun x => pressure b Δ (-x)) (-a) (-z) := by
    have h2 := HasDerivAt.comp (-z) (by rwa [neg_neg] : HasDerivAt (pressure b Δ) a (- -z)) (hasDerivAt_neg (-z))
    rw [mul_neg_one] at h2
    exact h2
  rwa [show (fun x => pressure b Δ (-x)) = pressure b Δ from funext fun x => Gibbs.Bond.pressure_even b Δ x] at h1

/-- For every real b and z ≤ 0 there is 0 < ν ≤ 1/2 with p_z(b,z) = ν - 1/2; ν < 1/2 for z < 0, and ν = 1/2 for z = 0. -/
theorem exists_density (b Δ : ℝ) {z : ℝ} (hz : z ≤ 0) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ 1/2 ∧ HasDerivAt (pressure b Δ) (ν - 1/2) z ∧ (z < 0 → ν < 1/2) ∧ (z = 0 → ν = 1/2) := by
  obtain ⟨h1, h2⟩ := Gibbs.Bond.physical_derivative b Δ
  have hd : ∀ x, HasDerivAt (pressure b Δ) (deriv (pressure b Δ) x) x := fun x =>
    ((StringsIX.SlopeIX.differentiable (Gibbs.Bond.pressure_convex b Δ) (Gibbs.Bond.pressure_unique b Δ)) x).hasDerivAt
  have h0 : deriv (pressure b Δ) 0 = 0 := by
    have h3 := deriv_neg (hd 0)
    rw [neg_zero] at h3
    linarith [h3.unique (hd 0)]
  have h6 : deriv (pressure b Δ) z ∈ Ioo (-(1/2) : ℝ) (1/2) := h2 ▸ mem_range_self z
  have h7 := h1.monotone hz
  refine ⟨deriv (pressure b Δ) z + 1/2, by linarith [h6.1], by linarith, by simpa using hd z, fun h => ?_, fun h => ?_⟩
  · linarith [h1 h]
  · rw [h, h0, zero_add]

variable {J h' Δ b z ν : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h' Δ e n)

/-- The number of roots divided by rL tends to ν under the full Gibbs law, if N/L does and ν ≤ 1/2. -/
theorem rootNumber_gibbs (hν : ν ≤ 1/2)
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs b z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
    {d : Bdry} (hd : d.r = e.r) : Regime.RootNumber (fun n => (B n).gibbs b z) d (fun n i => e.r * (B n).minority i) ν := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc ε hε) (fun _ => zero_le) fun n =>
    measure_mono fun i hi => le_trans (α := ℝ) hi ?_
  have hL : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
  have hr : (0:ℝ) < e.r := by exact_mod_cast rowNumber_pos e
  have h1 : ((e.r * (B n).minority i : ℕ) : ℝ) / (d.r * (n+2) : ℕ) = ((B n).minority i : ℝ) / (n+2 : ℕ) := by
    rw [hd, Nat.cast_mul, Nat.cast_mul]
    exact mul_div_mul_left _ _ hr.ne'
  rw [h1]
  have hM : ((B n).M i : ℝ) ≤ ((n+2 : ℕ) : ℝ) := by exact_mod_cast (B n).M_le i
  unfold JointBasis.minority
  rcases le_total ((B n).M i) (n+2 - (B n).M i) with h2 | h2
  · rw [min_eq_left h2]
  · rw [min_eq_right h2, Nat.cast_sub ((B n).M_le i), sub_div, div_self hL.ne']
    have h3 : ((n+2 : ℕ) : ℝ) ≤ 2 * (B n).M i := by
      have := (B n).M_le i
      exact_mod_cast (by omega : n+2 ≤ 2 * (B n).M i)
    have h4 : 1/2 ≤ ((B n).M i : ℝ) / ((n+2 : ℕ) : ℝ) := by rw [le_div_iff₀ hL]; linarith
    rw [abs_le]
    constructor
    · linarith [le_abs_self (((B n).M i : ℝ) / ((n+2 : ℕ) : ℝ) - ν)]
    · linarith [le_abs_self (((B n).M i : ℝ) / ((n+2 : ℕ) : ℝ) - ν)]

end Field

/-! ### All real z -/

section Reversal
variable {R : Regime} {J h' Δ : ℝ} {neg : Bool} {e : Boundary}

/-- The set 𝒢_L(ε) depends on the ends only through their kind. -/
theorem InG.congr {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {d d' : Bdry} (h : d.r = d'.r) {L : ℕ} {ε : ℝ} {m : ℕ}
    {r : Fin m → ℂ ⊕ R.E} (hr : InG R d u θ L ε r) : InG R d' u θ L ε r := by
  cases d <;> cases d' <;> first | exact hr | exact absurd h (by simp [Bdry.r])

/-- **From z ≤ 0 to all real z.**  Let G be a set of lists of roots that depends on the ends only through their kind.  If its
probability tends to one for all boundary terms and z ≤ 0, then also for z > 0, by a spin reversal: the vectors with M_i > L/2
have the roots and the weights of a basis for the reversed boundary terms at -z, and N/L tends to a number larger than 1/2. -/
theorem all_fields (K : Rules R) (hJ : J ≠ 0) (hK : ∀ n, ∃ (A : JointBasis J h' (turn neg Δ) e.rvs n)
      (a : ∀ i, Fin (e.rvs.r * A.minority i) → ℂ ⊕ R.E), K.Admits A a) {b : ℝ} {G : Bdry → ℕ → RootList R → Prop}
    (hG : ∀ d d' : Bdry, d.r = d'.r → ∀ n x, G d n x → G d' n x)
    (h : ∀ (e : Boundary) (B : ∀ n, JointBasis J h' (turn neg Δ) e n) (r : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E),
      (∀ n, K.Admits (B n) (r n)) → ∀ z ≤ 0,
        Tendsto (fun n => (B n).gibbs (turn neg b) z {i | ¬ G (e.conv J neg 0) n ⟨_, r n i⟩}) atTop (𝓝 0))
    (B : ∀ n, JointBasis J h' (turn neg Δ) e n) {r : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E}
    (hr : ∀ n, K.Admits (B n) (r n)) (z : ℝ) :
    Tendsto (fun n => (B n).gibbs (turn neg b) z {i | ¬ G (e.conv J neg 0) n ⟨_, r n i⟩}) atTop (𝓝 0) := by
  rcases le_or_gt z 0 with hz | hz
  · exact h e B r hr z hz
  choose A a ha using hK
  choose B' r' hr' hB using fun n => exists_reversed K hJ (B n) (hr n) (A n) (ha n)
  obtain ⟨ν, -, -, h1, h2, -⟩ := exists_density b Δ (neg_nonpos.2 hz.le)
  have hν : ν < 1/2 := h2 (neg_lt_zero.2 hz)
  have h3 : HasDerivAt (pressure b Δ) ((1 - ν) - 1/2) z := by
    have h4 := deriv_neg h1
    rw [neg_neg] at h4
    convert h4 using 1
    ring
  have h5 := (h e.rvs B' r' hr' (-z) (neg_nonpos.2 hz.le)).add (number_limit hJ B h3 (1/2 - ν) (by linarith))
  rw [add_zero] at h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le) fun n => ?_
  set S : Set (Spins (n+2)) := {i | n+2 < 2 * (B n).M i ∧ ¬ G (e.conv J neg 0) n ⟨_, r n i⟩}
  have h6 : (B n).gibbs (turn neg b) z S ≤ (B' n).gibbs (turn neg b) (-z) {i | ¬ G (e.rvs.conv J neg 0) n ⟨_, r' n i⟩} := by
    rw [gibbs_reversed hJ (B n) (B' n) _ z (S := S) fun i hi => ⟨(hB n i hi.1).1, (hB n i hi.1).2.1⟩]
    refine measure_mono fun i hi h7 => hi.2 ?_
    rw [← (hB n i hi.1).2.2]
    refine hG _ _ ?_ n _ h7
    cases e <;> rfl
  refine (measure_mono fun i hi => ?_).trans ((measure_union_le S _).trans (add_le_add_left h6 _))
  by_cases hM : n+2 < 2 * (B n).M i
  · exact .inl ⟨hM, hi⟩
  · refine .inr ?_
    have hL : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
    have h7 : ((B n).M i : ℝ) / ((n+2 : ℕ) : ℝ) ≤ 1/2 := by
      rw [div_le_iff₀ hL]
      have h8 : 2 * ((B n).M i : ℝ) ≤ ((n+2 : ℕ) : ℝ) := by exact_mod_cast not_lt.1 hM
      linarith
    change 1/2 - ν ≤ |_|
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)

end Reversal

/-! ### The uniform law -/

section Uniform
variable {R : Regime} {J h' Δ : ℝ} {neg : Bool} {e : Boundary} {ι : Type*}

/-- **Almost all eigenvectors** (01_introduction.tex, l. 52-72, 78-81, 241-247), for the vectors of the bases B with the roots w,
as L = n+2 → ∞.  For all real b, z and every ε > 0 the Gibbs probability of 𝒢_L(ε) tends to one.  There are ε_L ↓ 0 with
|𝒢_L(ε_L)|/2^L → 1, also after restriction to the vectors with at least L/3 minority spins, and in each of the latter the strings
contain at least the fraction 1 - 3ε_L of the min(N, L-N) roots. -/
def AlmostAll (B : ∀ n, JointBasis J h' Δ e n) (d : Bdry) (u : ι → ℕ) (θ : ι → ℕ → ℝ)
    (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E) : Prop :=
  (∀ b z ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs b z {i | InG R d u θ (n+2) ε (w n i)}) atTop (𝓝 1)) ∧
  ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    Tendsto (fun n => ({i | InG R d u θ (n+2) (ε n) (w n i)}.ncard : ℝ) / 2^(n+2)) atTop (𝓝 1) ∧
    Tendsto (fun n => ({i | InG R d u θ (n+2) (ε n) (w n i) ∧ ((n+2 : ℕ) : ℝ) / 3 ≤ (B n).minority i}.ncard : ℝ) / 2^(n+2))
      atTop (𝓝 1) ∧
    ∀ n i, InG R d u θ (n+2) (ε n) (w n i) → ((n+2 : ℕ) : ℝ) / 3 ≤ (B n).minority i →
      ∃ S : Choice u (e.r * (B n).minority i), Within R d θ (w n i) S (Real.exp (-√((n+2 : ℕ) : ℝ))) ∧
        (1 - 3 * ε n) * (B n).minority i ≤ ∑ s, (u (S.typ s) : ℝ)

/-- **N is binomial** with the parameters L and 1/2 under the uniform law (01_introduction.tex, l. 68). -/
theorem number_binomial {n : ℕ} (B : JointBasis J h' Δ e n) (m : ℕ) :
    ({i | B.M i = m}.ncard : ℝ) / 2^(n+2) = ((n+2).choose m : ℝ) / 2^(n+2) :=
  (Chain.law_zero B.toLib _).symm.trans (Chain.binomial B.toLib m)

/-- If for every ε > 0 the probability of 𝒢_L(ε) tends to one under all Gibbs laws, the assertions of Section 1.1 hold. -/
theorem almostAll_of (hJ : J ≠ 0) (B : ∀ n, JointBasis J h' (turn neg Δ) e n) {d : Bdry} (hd : d.r = e.r) {u : ι → ℕ}
    {θ : ι → ℕ → ℝ} {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E} (h : ∀ b z ε : ℝ, 0 < ε →
      Tendsto (fun n => (B n).gibbs (turn neg b) z {i | ¬ InG R d u θ (n+2) ε (w n i)}) atTop (𝓝 0)) :
    AlmostAll B d u θ w := by
  have hm : ∀ n (T : Set (Spins (n+2))), MeasurableSet T := fun n T => .of_discrete
  have h0 : ∀ b z ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs b z {i | ¬ InG R d u θ (n+2) ε (w n i)}) atTop (𝓝 0) :=
    fun b z ε hε => by simpa only [turn_turn] using h (turn neg b) z ε hε
  refine ⟨fun b z ε hε => ?_, ?_⟩
  · have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) (h0 b z ε hε) (.inl ENNReal.one_ne_top)
    rw [tsub_zero] at h1
    refine h1.congr fun n => ?_
    rw [← prob_compl_eq_one_sub (hm n _)]
    congr 1
    ext i
    simp
  obtain ⟨ε, h1, h2, h3, h4⟩ := Chain.antitone_diagonal (u := fun ε n => (B n).gibbs 0 0 {i | ¬ InG R d u θ (n+2) ε (w n i)})
    (fun n ε ε' hε => measure_mono fun i hi h' => hi (h'.mono hε)) (h0 0 0)
  have hmin : Tendsto (fun n => (B n).gibbs 0 0 {i | ¬ ((n+2 : ℕ) : ℝ) / 3 ≤ (B n).minority i}) atTop (𝓝 0) := by
    obtain ⟨ν, -, -, h5, -, h6⟩ := exists_density 0 Δ le_rfl
    rw [h6 rfl] at h5
    have h7 := number_limit hJ B h5 (1/6) (by norm_num)
    rw [show turn neg 0 = 0 by cases neg <;> simp [turn]] at h7
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 (fun _ => zero_le) fun n =>
      measure_mono fun i hi => ?_
    have hL : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
    have h8 : ((B n).minority i : ℝ) < ((n+2 : ℕ) : ℝ) / 3 := not_le.1 hi
    have h9 : ((B n).M i : ℝ) ≤ ((n+2 : ℕ) : ℝ) := by exact_mod_cast (B n).M_le i
    unfold JointBasis.minority at h8
    change 1/6 ≤ |((B n).M i : ℝ) / ((n+2 : ℕ) : ℝ) - 1/2|
    rcases min_choice ((B n).M i) (n+2 - (B n).M i) with h10 | h10 <;> rw [h10] at h8
    · rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      have : ((B n).M i : ℝ) / ((n+2 : ℕ) : ℝ) ≤ 1/3 := by rw [div_le_iff₀ hL]; linarith
      linarith
    · rw [Nat.cast_sub ((B n).M_le i)] at h8
      refine le_trans ?_ (le_abs_self _)
      have : 2/3 ≤ ((B n).M i : ℝ) / ((n+2 : ℕ) : ℝ) := by rw [le_div_iff₀ hL]; linarith
      linarith
  have hN : ∀ n (T : Set (Spins (n+2))), (T.ncard : ℝ) / 2^(n+2) = 1 - ((B n).gibbs 0 0 Tᶜ).toReal := fun n T => by
    rw [← Chain.law_zero (B n).toLib, ← JointBasis.gibbs_eq]
    have h5 := probReal_add_probReal_compl (μ := (B n).gibbs 0 0) (hm n T)
    change ((B n).gibbs 0 0).real T = 1 - ((B n).gibbs 0 0).real Tᶜ
    linarith
  have key : ∀ T : ∀ n, Set (Spins (n+2)), Tendsto (fun n => (B n).gibbs 0 0 (T n)ᶜ) atTop (𝓝 0) →
      Tendsto (fun n => ((T n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 1) := fun T h5 => by
    have h6 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h5).const_sub 1
    rw [ENNReal.toReal_zero, sub_zero] at h6
    exact h6.congr fun n => (hN n (T n)).symm
  have hr : (0:ℝ) < e.r := by exact_mod_cast rowNumber_pos e
  refine ⟨ε, h1, h2, h3, key _ h4, key _ ?_, fun n i h5 h6 => ?_⟩
  · have h5 := h4.add hmin
    rw [add_zero] at h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le) fun n =>
      (measure_mono fun i hi => ?_).trans (measure_union_le _ _)
    exact not_and_or.1 hi
  · have h7 : ((e.r * (B n).minority i : ℕ) : ℝ) / d.r = (B n).minority i := by
      rw [hd, Nat.cast_mul, mul_div_cancel_left₀ _ hr.ne']
    have h8 := h5.fraction (h2 n).le (by rw [h7]; exact h6)
    rwa [h7] at h8

end Uniform

#print axioms inG_of_strong
#print axioms exists_density
#print axioms rootNumber_gibbs
#print axioms all_fields
#print axioms number_binomial
#print axioms almostAll_of
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
