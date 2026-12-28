import Bridge.SixCount

/-! Terminal pair in Section 6.3. We keep the equality before deducing
the bound on the allocated copies. Counts are sums of analytic orders. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
open Trunc Lim
open Har (PsiO PsiT EdgeReg c₀_good)
open Inv (HolExt)
open XXZ.Step70.Angles XXZ.Step70.Angles.Contour XXZ.Paper117B.LocalCount

section
open Rouche XXZ.StringsIX.LastPair
variable {K : Set ℂ} {u s : ℕ} {z ω : ℂ} {P : ℂ → ℂ} {H : ℕ → ℝ} {ε : ℝ}
  (D : Segment K 0 s)

theorem segment_balance (left : Endpoints H 0 u) (right : Endpoints H u s)
    (h : D.Dominates H ε) (he : 0 ≤ ε) (hε : ((s:ℝ)+1)*ε < 1)
    (ha : AnalyticOnNhd ℂ P K)
    (hp : ∀ z ∈ frontier K, D.Q s z = ω * D.Q 0 z)
    (hP : ∀ z ∈ frontier K, P z * D.T u s z = ω * D.T 0 u z)
    (hn : ∀ z ∈ frontier K, 1+P z ≠ 0)
    (hdiv : count (D.Q 0) K ≤ count (D.T 0 s) K) :
    (∀ i, 0 < i → i ≤ u → D.q u ≤ D.q i) ∧
    (D.q 0:ℤ) ≤ count (D.T 0 s) K ∧
    count (D.T 0 s) K = count (fun z => 1+P z) K + D.q 0 - D.q u ∧
    (D.q u:ℤ) ≤ count (fun z => 1+P z) K := by
  have hu := left.ordered
  have hv := right.ordered
  have hcount := D.countInequality h he hε
  have hj := right.neighbors hcount (Nat.zero_le _) (Nat.lt_succ_self s)
  refine ⟨fun i hi hi' => (left.lower hcount le_rfl (by omega) hi hi').2, ?_⟩
  have ha' : AnalyticOnNhd ℂ (fun z => 1+P z) K := fun z hz => analyticAt_const.add (ha z hz)
  have hm := D.count_formula le_rfl (by omega : s ≤ s+1) hu.le hv ha'
    (fun z hz => comparison D left right h he hε hz (hp z hz) (hP z hz) (hn z hz))
  have h0 : (D.q 0:ℤ) = count (D.Q 0) K :=
    Int.toNat_of_nonneg (count_nonneg (D.vertex 0 le_rfl (by omega)))
  omega

end

variable {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} {t ε η : ℝ} {V K : Set ℂ} {a : ℂ} {u v : ℕ}

/-- The formula labelled eq:winding, on a compact component. The first
steps follow Bridge.SixCount.last_counts and StringsIX.LastFactor. -/
theorem last_balance (G : Good h Q F t V) (hK : IsCompact K) (ha : ∀ z ∈ K, z + a ∈ V) (hu : 1 ≤ u) (hv : 1 ≤ v) (hε : 0 ≤ ε)
    (h2 : (((u+v : ℕ) : ℝ) + 1) * ε < 1) {ς : ℂ} (hς : ς ≠ 0)
    (hQ : ∀ w, Q (w + (2 * (u+v : ℕ) * t : ℝ) * Complex.I) = ς * Q w)
    (hl : ∀ z ∈ frontier K, LocalT h Q F t ς u v ε η (z + a)) (hP : AnalyticOnNhd ℂ (fun z => PsiT ς F u v (z + a)) K)
    (hP0 : ∀ z ∈ frontier K, PsiT ς F u v (z + a) ≠ 0)
    (hdiv : Rouche.count (fun z => Q (z + a + sh t 0)) K ≤ Rouche.count (fun z => F 0 (u+v) (z + a)) K) :
    (∀ i, 0 < i → i ≤ u → cntQ Q t a K u ≤ cntQ Q t a K i) ∧
    (cntQ Q t a K 0 : ℤ) ≤ Rouche.count (fun z => F 0 (u+v) (z + a)) K ∧
    Rouche.count (fun z => F 0 (u+v) (z + a)) K =
      Rouche.count (fun z => 1 + PsiT ς F u v (z + a)) K + cntQ Q t a K 0 - cntQ Q t a K u ∧
    (cntQ Q t a K u : ℤ) ≤ Rouche.count (fun z => 1 + PsiT ς F u v (z + a)) K := by
  have hper : ∀ (w : ℂ) (l : ℕ), Q (w + sh t (l + (u+v))) = ς * Q (w + sh t l) := fun w l => by
    rw [← hQ]; congr 1; unfold sh; push_cast; ring
  have hne : ∀ z ∈ frontier K, ∀ l ≤ u+v+1, Q (z + a + sh t l) ≠ 0 := fun z hz l hl' => by
    rcases Nat.lt_or_ge (u+v) l with h4 | h4
    · obtain rfl : l = 1 + (u+v) := by omega
      rw [hper]; exact mul_ne_zero hς ((hl z hz).1.1 1 (by omega))
    · exact (hl z hz).1.1 l h4
  let D := seg G hK ha (u+v) hne
  have hY : ∀ z ∈ frontier K, ∀ l ≤ u+v, term h Q t l (z + a) ≠ 0 := fun z hz l hl' =>
    div_ne_zero ((G.site l).2 _ (ha z (hK.isClosed.frontier_subset hz)))
      (mul_ne_zero (hne z hz l (by omega)) (hne z hz (l+1) (by omega)))
  have L1 : Endpoints (lastH u (u+v)) 0 u := ⟨hu, fun i h4 h5 => by
    rw [lastH_zero (by omega), lastH_one (by omega), lastH_one (by omega)]; norm_num⟩
  have L2 : Endpoints (lastH u (u+v)) u (u+v) := ⟨by omega, fun i h4 h5 => by
    rw [lastH_zero (by omega), lastH_one (by omega), lastH_one (by omega)]; norm_num⟩
  have hdom : D.Dominates (lastH u (u+v)) ε := by
    intro i j _ hi _ hj hij z hz
    have h5 : lastH u (u+v) i < lastH u (u+v) j := hij.2 i left_mem_uIcc hij.1
    have h6 : j = 0 ∨ j = u ∨ j = u+v := by
      by_contra h7
      rw [lastH_zero h7] at h5
      unfold lastH at h5; split_ifs at h5 <;> norm_num at h5
    have h7 : ∀ k ∈ uIcc i j, k ≠ j → ¬ (k = 0 ∨ k = u ∨ k = u+v) := fun k hk hkj h8 => by
      have := hij.2 k hk hkj
      rw [lastH_one h8, lastH_one h6] at this; exact lt_irrefl _ this
    have h8 := h7 i left_mem_uIcc hij.1
    have h9 : ¬ (i < u ∧ u < j) := fun h9 => h7 u (mem_uIcc.2 (.inl ⟨h9.1.le, h9.2.le⟩)) h9.2.ne (by omega)
    have h10 : ¬ (j < u ∧ u < i) := fun h9 => h7 u (mem_uIcc.2 (.inr ⟨h9.1.le, h9.2.le⟩)) h9.1.ne' (by omega)
    refine div_le_of (hY z hz _ hj) ?_
    rcases Nat.lt_or_ge i u with h11 | h11
    · have h12 := (hl z hz).1.2 (0, u) (by simp [twoArcs]) i (by simp only; omega) h11
      rcases (show j = 0 ∨ j = u by omega) with rfl | rfl
      · exact h12.1
      · exact h12.2
    · have h12 := (hl z hz).1.2 (u, u+v) (by simp [twoArcs]) i (by simp only; omega) (by simp only; omega)
      rcases (show j = u ∨ j = u+v by omega) with h13 | h13
      · rw [h13]; exact h12.1
      · rw [h13]; exact h12.2
  have hp : ∀ z ∈ frontier K, D.Q (u+v) z = ς * D.Q 0 z := fun z _ => by
    have := hper (z + a) 0
    rwa [zero_add] at this
  have hphase : ∀ z ∈ frontier K, PsiT ς F u v (z+a) * D.T u (u+v) z = ς * D.T 0 u z := fun z hz => by
    have h4 : F u (u+v) (z + a) ≠ 0 := fun h4 => hP0 z hz (by unfold PsiT; rw [h4, div_zero])
    change PsiT ς F u v (z + a) * F u (u+v) (z + a) = ς * F 0 u (z + a)
    exact div_mul_cancel₀ _ h4
  exact segment_balance D L1 L2 hdom hε h2 hP hp hphase (fun z hz => (hl z hz).2.one) hdiv

#print axioms AF.segment_balance
#print axioms AF.last_balance

end XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
end
