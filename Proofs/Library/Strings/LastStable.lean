import StringsIX.LastOrdinary

/-! One counting statement for all multipliers. The number of roots
of the approximating solutions need not be constant in any enumeration. -/
noncomputable section
namespace XXZ.StringsIX.LastPair
open XXZ.Step70.Angles XXZ.Step70.Angles.Contour Set Rouche Filter
variable {K : Set ℂ} {u s : ℕ} {z ω : ℂ} {P : ℂ → ℂ} {H : ℕ → ℝ} {ε : ℝ}
  (D : Segment K 0 s)
set_option maxHeartbeats 1000000

def Approximable : Prop :=
  ∃ E : ℕ → Segment K 0 s,
    TendstoUniformlyOn (fun i => (E i).Q 0) (D.Q 0) atTop (frontier K) ∧
    TendstoUniformlyOn (fun i => (E i).T 0 s) (D.T 0 s) atTop (frontier K) ∧
    ∀ᶠ i in atTop, (∃ c, ∀ x ∈ frontier K, (E i).Q s x = c * (E i).Q 0 x) ∧
      (∀ x ∈ K, (E i).Q 0 x = 0 → (E i).Q 1 x ≠ 0)

theorem stable (hs : 1 < s) (ha : Approximable D) (hb : ∀ x ∈ frontier K, D.T 0 s x ≠ 0) :
    count (D.Q 0) K ≤ count (D.T 0 s) K := by
  obtain ⟨E,hq,ht,hn⟩ := ha
  have he := eventually_count D.compact (D.vertex 0 le_rfl (by omega))
    (D.vertex_ne 0 le_rfl (by omega)) hq (.of_forall fun i => (E i).vertex 0 le_rfl (by omega))
  have hf := eventually_count D.compact (D.analytic 0 s le_rfl (by omega) (by omega))
    hb ht (.of_forall fun i => (E i).analytic 0 s le_rfl (by omega) (by omega))
  obtain ⟨i,⟨⟨c,hc⟩,ha'⟩,hq',ht'⟩ := (hn.and (he.and hf)).exists
  rw [← hq'.1,← ht'.1]
  exact first_order (E i) hs hc ht'.2 ha'

theorem all_parameters (left : Endpoints H 0 u) (right : Endpoints H u s)
    (h : D.Dominates H ε) (he : 0 ≤ ε) (hε : ((s:ℝ)+1)*ε < 1)
    (ha : AnalyticOnNhd ℂ P K)
    (hp : ∀ z ∈ frontier K, D.Q s z = ω * D.Q 0 z)
    (hP : ∀ z ∈ frontier K, P z * D.T u s z = ω * D.T 0 u z)
    (hn : ∀ z ∈ frontier K, 1+P z ≠ 0)
    (hnr : Approximable D) :
    D.q 1 = D.q u ∧ D.q (u+1) = D.q s ∧
    (∀ i, 0 < i → i ≤ u → D.q u ≤ D.q i) ∧
    (∀ i, u < i → i ≤ s → D.q s ≤ D.q i) ∧
    (D.q u:ℤ) ≤ count (fun z => 1+P z) K := by
  apply terminal D left right h he hε ha hp hP hn
  have hu := left.ordered
  have hv := right.ordered
  apply stable D (by omega) hnr
  intro z hz hf
  have hh := comparison D left right h he hε hz (hp z hz) (hP z hz) (hn z hz)
  simp only [Segment.ratio,hf,zero_div,zero_sub,norm_neg,lt_self_iff_false] at hh

#print axioms stable
#print axioms all_parameters
end XXZ.StringsIX.LastPair
end
