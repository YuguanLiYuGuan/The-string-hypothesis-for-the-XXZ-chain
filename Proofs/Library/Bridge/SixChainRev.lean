import Bridge.SixChainClass
import AnnalsGibbs.ClaudeTBAGapD2
import AnnalsGibbs.ClaudeTBAHot

/-!
Spin reversal of a joint eigenbasis with the roots of its Baxter polynomials (01_statement.tex, l. 30-32).

Conjugation by ∏_jσ_j^x maps the vectors with N = M of a chain to vectors with N = L - M of the chain with the reversed boundary
terms, (φ,g_±) → (-φ,-g_±), and the Gibbs law at (b,z) to the one at (b,-z).  In the transformed convention, which has at most L/2
down spins, the vectors with M > L/2 keep their Baxter polynomials.  At M = L/2 both chains are described without a reversal, and
the polynomials of a vector and of its image belong to different boundary terms.

* `exists_reversed`: for a basis with roots, admitted by a rule (`Rules`), there is an admitted basis with roots for the reversed
  boundary terms that has the energies and the roots of the given one at all i with M_i > L/2; the other vectors are those of any
  admitted basis.
* `gibbs_reversed`: the probabilities at (b,z) and (b,-z) of a set of such i agree.
* `ruleZ_roots`: for |Δ| ≥ 1 the roots of an admitted basis are roots in the sense of `RootsZ`.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Matrix

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Q.Generic
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff)

section Reverse
variable {R : Regime} {J h' Δ : ℝ} {neg : Bool} {e : Boundary} {n : ℕ}

/-- For N = M > L/2 the boundary terms of the transformed chain are, up to a twist 2πm, those for N = L - M of the chain with the
reversed boundary terms. -/
theorem same_rvs (J : ℝ) (neg : Bool) (e : Boundary) {L M : ℕ} (h : L < 2 * M) :
    Same ((e.conv J neg fun _ => M).at L) ((e.rvs.conv J neg fun _ => L - M).at L) := by
  rw [conv_at, conv_at]
  have h1 : ¬ L < 2 * (L - M) := by omega
  cases neg <;> cases e <;>
    simp only [h, h1, Bool.false_eq_true, ite_false, ite_true, Boundary.unit, Boundary.alt, Boundary.rvs, neg_div]
  · exact ⟨0, by push_cast; ring⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨-L, by push_cast; ring⟩
  · exact ⟨rfl, rfl⟩

/-- The eigenvectors of two chains can be numbered such that N = L - M_i for the one and N = M_i for the other. -/
theorem exists_perm {Δ' : ℝ} {e' : Boundary} (A : JointBasis J h' Δ' e' n) (B : JointBasis J h' Δ e n) :
    ∃ κ : Spins (n+2) ≃ Spins (n+2), ∀ i, A.M (κ i) = n+2 - B.M i := by
  classical
  have h1 : ∀ m, Fintype.card {i // n+2 - B.M i = m} = Fintype.card {i // A.M i = m} := fun m => by
    have a1 : Fintype.card {i // A.M i = m} = (n+2).choose m := by
      rw [Fintype.card_subtype]; exact Chain.card_sec A.toLib m
    by_cases hm : m ≤ n+2
    · have a2 : Fintype.card {i // B.M i = n+2-m} = (n+2).choose (n+2-m) := by
        rw [Fintype.card_subtype]; exact Chain.card_sec B.toLib (n+2-m)
      rw [a1, ← Nat.choose_symm hm, ← a2]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
      have := B.M_le i
      omega
    · rw [a1, Nat.choose_eq_zero_of_lt (by omega), Fintype.card_eq_zero_iff]
      exact ⟨fun i => hm (by have := i.2; omega)⟩
  exact ⟨Equiv.ofFiberEquiv fun m => Fintype.equivOfCardEq (h1 m), fun i => Equiv.ofFiberEquiv_map _ i⟩

/-- Vectors with different numbers of down spins are orthogonal. -/
theorem orth_of_supp {v v' : Spins (n+2) → ℂ} {m m' : ℕ} (h : ∀ σ, v σ ≠ 0 → Bethe.numberDown σ = m)
    (h1 : ∀ σ, v' σ ≠ 0 → Bethe.numberDown σ = m') (hm : m ≠ m') : star v ⬝ᵥ v' = 0 := by
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_contra h2
  have h3 : v σ ≠ 0 := fun h4 => (left_ne_zero_of_mul h2) (by rw [Pi.star_apply, h4, star_zero])
  exact hm ((h σ h3).symm.trans (h1 σ (right_ne_zero_of_mul h2)))

theorem turn_turn (neg : Bool) (x : ℝ) : turn neg (turn neg x) = x := by cases neg <;> simp [turn]

/-- **Spin reversal of the basis** (01_statement.tex, l. 30-32).  Let the vectors ψ_i with the roots r_i be admitted by a rule,
for the chain with the boundary terms e, and let there be an admitted basis for the reversed boundary terms.  Then there is an
admitted basis ψ'_i with the roots r'_i for the reversed boundary terms such that, for every i with M_i > L/2, it has
M'_i = L - M_i, the same energy and the same roots. -/
theorem exists_reversed (K : Rules R) (hJ : J ≠ 0) (B : JointBasis J h' (turn neg Δ) e n)
    {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ R.E} (hr : K.Admits B r) (A : JointBasis J h' (turn neg Δ) e.rvs n)
    {a : ∀ i, Fin (e.rvs.r * A.minority i) → ℂ ⊕ R.E} (ha : K.Admits A a) :
    ∃ (B' : JointBasis J h' (turn neg Δ) e.rvs n) (r' : ∀ i, Fin (e.rvs.r * B'.minority i) → ℂ ⊕ R.E), K.Admits B' r' ∧
      ∀ i, n+2 < 2 * B.M i → B'.M i = n+2 - B.M i ∧ B'.E i = B.E i ∧ (⟨_, r' i⟩ : RootList R) = ⟨_, r i⟩ := by
  classical
  obtain ⟨κ, hκ⟩ := exists_perm A B
  have her : e.rvs.r = e.r := by cases e <;> rfl
  let ψ : Spins (n+2) → Spins (n+2) → ℂ := fun i =>
    if n+2 < 2 * B.M i then back neg false (turned neg true (B.ψ i)) else A.ψ (κ i)
  have hd : ∀ i, n+2 < 2 * B.M i → decide (n+2 < 2 * (n+2 - B.M i)) = false := fun i h => decide_eq_false (by omega)
  have hψ : ∀ i σ, ψ i σ ≠ 0 → Bethe.numberDown σ = n+2 - B.M i := fun i σ h => by
    by_cases hi : n+2 < 2 * B.M i
    · have h1 := turned_supp (basis_supp B i) (B.M_le i) neg
      rw [decide_eq_true hi] at h1
      refine back_supp (neg := neg) (M := n+2 - B.M i) (φ := turned neg true (B.ψ i)) (Nat.sub_le _ _) (fun σ h2 => ?_) σ ?_
      · rw [h1 σ h2, Nat.sub_sub_self (B.M_le i), min_comm]
      · rw [hd i hi]
        simpa only [ψ, hi, ite_true] using h
    · rw [← hκ i]
      refine basis_supp A (κ i) σ ?_
      simpa only [ψ, hi, ite_false] using h
  let B' : JointBasis J h' (turn neg Δ) e.rvs n :=
    { ψ := ψ
      E := fun i => if n+2 < 2 * B.M i then B.E i else A.E (κ i)
      M := fun i => n+2 - B.M i
      orth := fun i j => by
        by_cases hi : n+2 < 2 * B.M i <;> by_cases hj : n+2 < 2 * B.M j
        · simp only [ψ, hi, hj, ite_true]
          rw [← turned_inner neg false, turned_back, turned_back, turned_inner, B.orth]
        · rw [ite_eq_right fun h : i = j => hj (h ▸ hi)]
          exact orth_of_supp (hψ i) (hψ j) (by have := B.M_le i; have := B.M_le j; omega)
        · rw [ite_eq_right fun h : i = j => hi (h ▸ hj)]
          exact orth_of_supp (hψ i) (hψ j) (by have := B.M_le i; have := B.M_le j; omega)
        · simp only [ψ, hi, hj, ite_false]
          rw [A.orth]
          exact if_congr κ.injective.eq_iff rfl rfl
      energy := fun i => by
        by_cases hi : n+2 < 2 * B.M i
        · have h1 := boldH_turned (neg := neg) (M := fun _ => B.M i) hJ (B.energy i)
          rw [(same_rvs J neg e hi).ham] at h1
          have h2 := boldH_back (h' := h') hJ h1
          rw [hd i hi, decide_eq_true hi, turn_turn] at h2
          simpa only [ψ, hi, ite_true] using h2
        · simpa only [ψ, hi, ite_false] using A.energy (κ i)
      number := fun i => numN_action (hψ i) }
  have cast : ∀ i (x : RootList R), x.1 = e.rvs.r * B'.minority i →
      ∃ y : Fin (e.rvs.r * B'.minority i) → ℂ ⊕ R.E, (⟨_, y⟩ : RootList R) = x := by
    rintro i ⟨k, x⟩ rfl
    exact ⟨x, rfl⟩
  have hx : ∀ i, ∃ y : Fin (e.rvs.r * B'.minority i) → ℂ ⊕ R.E,
      (⟨_, y⟩ : RootList R) = if n+2 < 2 * B.M i then ⟨_, r i⟩ else ⟨_, a (κ i)⟩ := fun i => by
    refine cast i _ ?_
    by_cases hi : n+2 < 2 * B.M i
    · rw [ite_eq_left hi, her]
      change e.r * min (B.M i) (n+2 - B.M i) = e.r * min (n+2 - B.M i) (n+2 - (n+2 - B.M i))
      rw [Nat.sub_sub_self (B.M_le i), min_comm]
    · rw [ite_eq_right hi]
      change e.rvs.r * min (A.M (κ i)) (n+2 - A.M (κ i)) = e.rvs.r * min (n+2 - B.M i) (n+2 - (n+2 - B.M i))
      rw [hκ]
  choose r' hr' using hx
  refine ⟨B', r', fun M hM => ?_, fun i hi => ⟨rfl, ite_eq_left hi, (hr' i).trans (ite_eq_left hi)⟩⟩
  have hQ : ∀ i (x : RootList R), (⟨_, r' i⟩ : RootList R) = x → ∀ y, R.Q (r' i) y = R.Q x.2 y := fun i x h y =>
    congrArg (fun x : RootList R => R.Q x.2 y) h
  by_cases h2 : 2 * M < n+2
  · have h := hr (n+2-M) (Nat.sub_le _ _)
    have hk : min (n+2-M) (n+2-(n+2-M)) = min M (n+2-M) := by omega
    rw [hk] at h
    obtain ⟨σ, V, f, q, h3, h4⟩ := h
    have hlt : n+2 < 2 * (n+2-M) := by omega
    have hs := same_rvs J neg e hlt
    rw [Nat.sub_sub_self hM] at hs
    let σ' : Sector (n+2) (min M (n+2-M)) ≃ {i // B'.M i = M} := σ.trans (Equiv.subtypeEquivRight fun i => by
      change B.M i = n+2-M ↔ n+2 - B.M i = M
      have := B.M_le i
      omega)
    refine ⟨σ', V, f, q, K.same hs h3, fun s => ?_⟩
    have hi : n+2 < 2 * B.M (σ s) := by rw [(σ s).2]; exact hlt
    obtain ⟨h5, C, hC, h6⟩ := h4 s
    refine ⟨?_, C, hC, fun x => ?_⟩
    · rw [h5]
      change restr _ (turned neg _ (B.ψ (σ s))) = restr _ (turned neg _ (ψ (σ s)))
      simp only [ψ, hi, ite_true]
      rw [decide_eq_true hlt, decide_eq_false (by omega : ¬ n+2 < 2*M), turned_back]
    · rw [← poly_same hs, h6]
      congr 1
      exact (hQ (σ s) _ ((hr' _).trans (ite_eq_left hi)) x).symm
  · obtain ⟨σ, V, f, q, h3, h4⟩ := ha M hM
    let σ' : Sector (n+2) (min M (n+2-M)) ≃ {i // B'.M i = M} := σ.trans (κ.subtypeEquiv fun i => by
      change n+2 - B.M i = M ↔ A.M (κ i) = M
      rw [hκ]).symm
    refine ⟨σ', V, f, q, h3, fun s => ?_⟩
    have e1 : κ (σ' s).1 = (σ s).1 := κ.apply_symm_apply _
    have hi : ¬ n+2 < 2 * B.M (σ' s) := by
      have h5 : n+2 - B.M (σ' s) = M := (σ' s).2
      have := B.M_le (σ' s)
      omega
    obtain ⟨h5, C, hC, h6⟩ := h4 s
    refine ⟨?_, C, hC, fun x => ?_⟩
    · rw [h5]
      change restr _ (turned neg _ (A.ψ (σ s))) = restr _ (turned neg _ (ψ (σ' s)))
      simp only [ψ, hi, ite_false]
      rw [e1]
    · rw [h6, hQ (σ' s) _ ((hr' _).trans (ite_eq_right hi)) x, e1]

/-- The Gibbs weights at (b,z) of the chain are those at (b,-z) of the chain with the reversed boundary terms. -/
theorem gibbs_reversed (hJ : J ≠ 0) (B : JointBasis J h' Δ e n) (B' : JointBasis J h' Δ e.rvs n) (b z : ℝ)
    {S : Set (Spins (n+2))} (h : ∀ i ∈ S, B'.M i = n+2 - B.M i ∧ B'.E i = B.E i) : B.gibbs b z S = B'.gibbs b (-z) S := by
  have h1 : partZ J h' Δ e.rvs b (-z) n = partZ J h' Δ e b z n := by
    have h2 : partZ J h' Δ e.rvs b (-z) n = partZ J (-h') Δ e.rvs b (-z) n := by
      unfold partZ gibbsExp
      rw [boldH_unit hJ, boldH_unit hJ (-h')]
    rw [h2, partZ_eq, partZ_eq, Chain.Zp_rev J h']
    cases e <;> simp [Boundary.rvs, Boundary.hm, Boundary.hp, Boundary.ang, Boundary.per]
  unfold JointBasis.gibbs
  rw [_root_.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.smul_apply, _root_.smul_apply]
  by_cases hi : i ∈ S
  · obtain ⟨h3, h4⟩ := h i hi
    rw [h1, h3, h4, Nat.cast_sub (B.M_le i)]
    congr 4
    ring
  · rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, indicator_of_notMem hi, smul_zero, smul_zero]

/-- The roots of a basis that is admitted by `ruleZ` are the roots of its vectors in the sense of `RootsZ`. -/
theorem ruleZ_roots {z₀ : ℂ} (W : LinesAxis.Model z₀ R Δ) {B : JointBasis J h' (turn neg Δ) e n}
    {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ R.E} (h : (ruleZ W).Admits B r) : RootsZ z₀ R B r := by
  intro i
  obtain ⟨σ, U, f, q, h1, h2⟩ := h (B.M i) (B.M_le i)
  obtain ⟨s, hs⟩ : ∃ s, σ s = ⟨i, rfl⟩ := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨h3, C, hC, h4⟩ := h2 s
  obtain ⟨h5, h6⟩ := h1 s
  rw [hs] at h3 h4
  simp only [h3] at h5
  have h7 := turned_supp (basis_supp B i) (B.M_le i) neg
  refine ⟨_, q s, C, tau_of_joint h7 h5, tq_of_equation h6, hC, fun x => ?_⟩
  refine (eval_eqZ (L := n+2) (k := min (B.M i) (n+2 - B.M i)) z₀ (Complex.I * R.t) _ _ (q s) x).trans ?_
  rw [W.s_eq, W.c_eq]
  exact h4 x

end Reverse

#print axioms same_rvs
#print axioms exists_perm
#print axioms exists_reversed
#print axioms gibbs_reversed
#print axioms ruleZ_roots
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
