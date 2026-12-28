import Bridge.SixChainClass
import AnnalsGibbs.ClaudeTBAMainI7

/-!
Probabilities under the two laws of Theorem A from probabilities for chains with fixed boundary terms.

`Laws B b z ν` contains the Gibbs law conditioned on N = M_L for every sequence M_L/L → ν and the full Gibbs law.

* `laws_common`: if for every sequence M_L one of the events F_k has a probability tending to zero, then one k serves for all laws
  in `Laws` (14_limits.tex, l. 12-22).
* `laws_nested`: the same for families F_{k,a,l} with the quantifiers "there is k such that for every a there is l"; k stands for
  an exponent that has to be chosen first.
* `On`: the event that the roots of the i-th eigenvector lie in a set that depends on the boundary terms of the transformed chain
  and on L.
* `on_tendsto`, `on_nested`: the probability of such events tends to zero for all laws in `Laws` if it does for all chains with
  fixed boundary terms (`Chains`).
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis

/-! ### One index for all laws -/

section Common
variable {J h' Δ : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h' Δ e n) {b z ν : ℝ}
  (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs b z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
  (h0 : 0 ≤ ν) (h1 : ν < 1)
include hc h0 h1

/-- **One index for all laws** (14_limits.tex, l. 12-22).  If for every sequence M_L ≤ L with M_L/L → ν the probability of one of
the events F_k under the law conditioned on N = M_L tends to zero, then there is one k such that the probability of F_k tends to
zero for all these laws and for the full Gibbs law. -/
theorem laws_common {F : ℕ → ∀ n, Set (Spins (n+2))}
    (hF : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∃ k, Tendsto (fun n => (B n).sector b z (M n) (F k n)) atTop (𝓝 0)) :
    ∃ k, ∀ P ∈ Laws B b z ν, Tendsto (fun n => P n (F k n)) atTop (𝓝 0) := by
  obtain ⟨k, hk, -, hk'⟩ := Chain.sectors_uniform (fun n => (B n).toLib) (b := b) h0 (F := F) fun M hM => by
    have h2 : ∀ᶠ n in atTop, min (M n) (n+2) = M n := by
      filter_upwards [hM.eventually (gt_mem_nhds h1)] with n hn
      rw [div_lt_one (by positivity)] at hn
      exact min_eq_left (by exact_mod_cast hn.le)
    obtain ⟨k, hk⟩ := hF (fun n => min (M n) (n+2)) (fun n => min_le_right _ _)
      (hM.congr' (h2.mono fun n hn => by simp only [hn]))
    refine ⟨k, hk.congr' (h2.mono fun n hn => ?_)⟩
    simp only [hn]
    rw [(B n).sector_eq b z (M n)]
  refine ⟨k, ?_⟩
  rintro P (⟨M, -, h3, rfl⟩ | rfl)
  · refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    obtain ⟨κ, h4, h5⟩ := hk δ hδ
    filter_upwards [h5, h3.eventually (Metric.closedBall_mem_nhds ν h4)] with n h6 h7
    rw [(B n).sector_eq b z (M n)]
    exact h6 (M n) h7
  · refine (hk' z fun ε hε => (hc ε hε).congr fun n => ?_).congr fun n => ?_
    · rw [(B n).gibbs_eq b z]; rfl
    · rw [← (B n).gibbs_eq b z]

/-- The same for events F_{k,a,l}: if for every sequence M_L there is k such that for every a one of the events F_{k,a,l} has a
probability tending to zero, then k and the function a ↦ l can be chosen for all laws in common. -/
theorem laws_nested {β : Type*} {F : ℕ → β → ℕ → ∀ n, Set (Spins (n+2))}
    (hF : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∃ k, ∀ a, ∃ l, Tendsto (fun n => (B n).sector b z (M n) (F k a l n)) atTop (𝓝 0)) :
    ∃ k, ∀ a, ∃ l, ∀ P ∈ Laws B b z ν, Tendsto (fun n => P n (F k a l n)) atTop (𝓝 0) := by
  by_contra hn
  push Not at hn
  choose a ha using hn
  obtain ⟨j, hj⟩ := laws_common B hc h0 h1 (F := fun j => F j.unpair.1 (a j.unpair.1) j.unpair.2) fun M h2 h3 => by
    obtain ⟨k, hk⟩ := hF M h2 h3
    obtain ⟨l, hl⟩ := hk (a k)
    exact ⟨Nat.pair k l, by simpa only [Nat.unpair_pair] using hl⟩
  obtain ⟨P, hP, h4⟩ := ha j.unpair.1 j.unpair.2
  exact h4 (hj P hP)

end Common

/-! ### Events for the roots -/

section Transfer
variable {R : Regime} {K : Rules R} {J h' Δ b z ν : ℝ} {neg : Bool} {e : Boundary}

/-- The event that the roots of the i-th eigenvector of the chain with L = n+2 sites lie in G(e_i,L), where e_i are the boundary
terms of the transformed chain, which depend on M_i. -/
def On (B : ∀ n, JointBasis J h' (turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E)
    (G : Lim.Ends → ℕ → Set (RootList R)) (n : ℕ) : Set (Spins (n+2)) :=
  {i | (⟨_, w n i⟩ : RootList R) ∈ G ((e.conv J neg fun _ => (B n).M i).toEnds (n+2)) (n+2)}

/-- Under the law conditioned on N = M the boundary terms are those with M_i = M. -/
theorem sector_on (B : ∀ n, JointBasis J h' (turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E)
    (G : Lim.Ends → ℕ → Set (RootList R)) (n M : ℕ) (b z : ℝ) : (B n).sector b z M (On B w G n) =
      (B n).sector b z M {i | (⟨_, w n i⟩ : RootList R) ∈ G ((e.conv J neg fun _ => M).toEnds (n+2)) (n+2)} := by
  unfold JointBasis.sector
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
  congr 2
  ext i
  refine and_congr_right fun h => ?_
  have h2 : (B n).M i = M := h
  unfold On
  simp only [mem_ofPred_eq, h2]

variable (hJ : J ≠ 0) (B : ∀ n, JointBasis J h' (turn neg Δ) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E}
  (hw : ∀ n, K.Admits (B n) (w n)) (h0 : 0 ≤ ν) (h1 : ν ≤ 1/2)
  (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs (turn neg b) z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
include hJ hw h0 h1 hc

/-- **From chains with fixed boundary terms to the laws of Theorem A**, for events G_{k,a,l} that decrease in k and l: if for all
such chains there is k such that for every a the probability of one of the events G_{k,a,l} tends to zero, then k and the function
a ↦ l can be chosen for all laws in common. -/
theorem on_nested {β : Type*} {G : ℕ → β → ℕ → Lim.Ends → ℕ → Set (RootList R)}
    (mono : ∀ {k k' : ℕ} (a : β) {l l' : ℕ}, k ≤ k' → l ≤ l' → ∀ d L, G k' a l' d L ⊆ G k a l d L)
    (hG : ∀ C : Chains K ν, C.e.r = e.r → ∃ k, ∀ a, ∃ l,
      Tendsto (fun L => C.law Δ b L {i | C.list L i ∈ G k a l C.e L}) atTop (𝓝 0)) :
    ∃ k, ∀ a, ∃ l, ∀ P ∈ Laws B (turn neg b) z ν, Tendsto (fun n => P n (On B w (G k a l) n)) atTop (𝓝 0) := by
  refine laws_nested B hc h0 (by linarith) (F := fun k a l n => On B w (G k a l) n) fun M h2 h3 => ?_
  obtain ⟨C, hr, hC⟩ := classes (b := b) K hJ B hw h1 h2 h3 z
  choose k hk using fun x => hG (C x) (hr x)
  refine ⟨Finset.univ.sup k, fun a => ?_⟩
  choose l hl using fun x => hk x a
  refine ⟨Finset.univ.sup l, ?_⟩
  have hs := tendsto_finsetSum Finset.univ fun x _ => (tendsto_add_atTop_iff_nat 2).2 (hl x)
  rw [Finset.sum_const_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) fun n => ?_
  dsimp only
  obtain ⟨x, h4, h5⟩ := hC n
  rw [sector_on, h4, h5]
  refine le_trans (measure_mono fun i hi => ?_)
    (Finset.single_le_sum (f := fun x => (C x).law Δ b (n+2) {i | (C x).list (n+2) i ∈ G (k x) a (l x) (C x).e (n+2)})
      (fun x _ => zero_le) (Finset.mem_univ x))
  exact mono a (Finset.le_sup (f := k) (Finset.mem_univ x)) (Finset.le_sup (f := l) (Finset.mem_univ x)) _ _ hi

/-- **From chains with fixed boundary terms to the laws of Theorem A**, for one event G. -/
theorem on_tendsto {G : Lim.Ends → ℕ → Set (RootList R)}
    (hG : ∀ C : Chains K ν, C.e.r = e.r → Tendsto (fun L => C.law Δ b L {i | C.list L i ∈ G C.e L}) atTop (𝓝 0)) :
    ∀ P ∈ Laws B (turn neg b) z ν, Tendsto (fun n => P n (On B w G n)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := on_nested hJ B hw h0 h1 hc (β := Unit) (G := fun _ _ _ => G) (fun _ _ _ _ _ _ _ => Subset.rfl)
    fun C hC => ⟨0, fun _ => ⟨0, hG C hC⟩⟩
  obtain ⟨l, hl⟩ := hk ()
  exact hl

end Transfer

#print axioms laws_common
#print axioms laws_nested
#print axioms on_nested
#print axioms on_tendsto
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
