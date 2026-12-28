import XXZ.PhaseFourGAngleRoucheJensen
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Step 70, step70_assignment.md §4. Isolate the finitely many
zeros by disjoint discs. A uniform perturbation estimate on the
remaining compact set preserves the sum of their multiplicities. -/
noncomputable section
open Filter MeromorphicAt MeromorphicOn Metric Real Set
open scoped Topology
namespace XXZ.Step70.Angles.Rouche

variable {f g : ℂ → ℂ} {K : Set ℂ} {s : Finset ℂ} {r : ℝ}

theorem order_finite (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K)
    (hb : ∀ z ∈ frontier K, f z ≠ 0) : ∀ z ∈ K, meromorphicOrderAt f z ≠ ⊤ := by
  let S := {z : K | meromorphicOrderAt f z = ⊤}
  have hs : IsClopen S := hf.meromorphicOn.isClopen_setOfPred_meromorphicOrderAt_eq_top
  let V := Subtype.val '' S
  have hv : IsClosed V := hK.isClosed.isClosedMap_subtype_val _ hs.isClosed
  have hi : V ⊆ interior K := by
    rintro _ ⟨⟨z,hz⟩,he,rfl⟩
    change meromorphicOrderAt f z = ⊤ at he
    change z ∈ interior K
    by_contra hn
    have hu := hb z ⟨subset_closure hz,hn⟩
    have ht := (hf z hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hu
    exact WithTop.zero_ne_top (ht.symm.trans he)
  have ho : IsOpen V := by
    obtain ⟨U,hU,he⟩ := isOpen_induced_iff.mp hs.isOpen
    have heq : V = interior K ∩ U := by
      ext z
      constructor
      · intro hz
        refine ⟨hi hz,?_⟩
        obtain ⟨x,hx,rfl⟩ := hz
        rw [← he] at hx
        exact hx
      · rintro ⟨hz,hzu⟩
        refine ⟨⟨z,interior_subset hz⟩,?_,rfl⟩
        rw [← he]
        exact hzu
    rw [heq]
    exact isOpen_interior.inter hU
  have hsub : V ⊆ K := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have he := (isClopen_iff.mp (show IsClopen V from ⟨hv,ho⟩)).resolve_right
    (hK.of_isClosed_subset hv hsub).ne_univ
  intro z hz ht
  have hz' : z ∈ V := ⟨⟨z,hz⟩,ht,rfl⟩
  exact Set.notMem_empty z (he ▸ hz')

theorem zeros_finite (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K)
    (hb : ∀ z ∈ frontier K, f z ≠ 0) : (K ∩ f ⁻¹' {0}).Finite := by
  rw [hf.meromorphicNFOn.zero_set_eq_divisor_support
    (fun z => order_finite hK hf hb z z.property)]
  exact (divisor f K).finiteSupport hK

theorem count_mul (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K) (hg : AnalyticOnNhd ℂ g K)
    (hb : ∀ z ∈ frontier K, f z ≠ 0) (hc : ∀ z ∈ frontier K, g z ≠ 0) :
    count (f*g) K = count f K + count g K := by
  unfold count
  rw [divisor_mul hf.meromorphicOn hg.meromorphicOn
    (order_finite hK hf hb) (order_finite hK hg hc)]
  exact finsum_add_distrib ((divisor f K).finiteSupport hK) ((divisor g K).finiteSupport hK)

def outside (s : Finset ℂ) (r : ℝ) := ⋂ a ∈ s, (ball a r)ᶜ

theorem mem_outside {z : ℂ} :
    z ∈ outside s r ↔ ∀ a ∈ s, r ≤ dist z a := by simp [outside]

theorem outside_compact (hK : IsCompact K) (s : Finset ℂ) (r : ℝ) :
    IsCompact (K ∩ outside s r) :=
  hK.inter_right (isClosed_iInter (fun _ => isClosed_iInter (fun _ => isOpen_ball.isClosed_compl)))

structure Discs (K : Set ℂ) (s : Finset ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  sub : ∀ a ∈ s, closedBall a (2*r) ⊆ K
  sep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 4*r < dist a b

theorem discs_exist (hs : ∀ a ∈ s, a ∈ interior K) : ∃ r : ℝ, Discs K s r := by
  have hi : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ a ∈ s, closedBall a (2*r) ⊆ K := by
    refine (eventually_all_finset _).mpr fun a ha => ?_
    obtain ⟨d,hd,hd'⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp (hs a ha))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos hd))] with r hr
    change r < d/2 at hr
    exact (closedBall_subset_closedBall (by linarith : 2*r ≤ d)).trans hd'
  have hd : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 4*r < dist a b := by
    refine (eventually_all_finset _).mpr fun a _ => (eventually_all_finset _).mpr fun b _ => ?_
    by_cases h : a = b
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have hp : 0 < dist a b / 4 := div_pos (dist_pos.mpr h) (by norm_num)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)] with r hr _
    change r < dist a b/4 at hr
    linarith
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hr',hr''⟩ := (hp.and (hi.and hd)).exists
  exact ⟨r,hr,hr',hr''⟩

namespace Discs

theorem inner (h : Discs K s r) (a : ℂ) (ha : a ∈ s) : closedBall a r ⊆ K :=
  (closedBall_subset_closedBall (by linarith [h.pos] : r ≤ 2*r)).trans (h.sub a ha)

theorem annulus (h : Discs K s r) (a : ℂ) (ha : a ∈ s)
    (z : ℂ) (hz : z ∈ closedBall a (2*r)) (hd : r ≤ dist z a) :
    z ∈ K ∩ outside s r := by
  refine ⟨h.sub a ha hz,mem_outside.mpr ?_⟩
  intro b hb
  by_cases he : a = b
  · rwa [← he]
  linarith [mem_closedBall.mp hz,dist_comm z a,dist_triangle a z b,h.sep a ha b hb he,h.pos]

theorem split (h : Discs K s r) (hf : AnalyticOnNhd ℂ f K)
    (hb : ∀ z ∈ K ∩ outside s r, f z ≠ 0) :
    count f K = ∑ a ∈ s, count f (closedBall a r) := by
  classical
  let D := fun a : ℂ => (divisor f (closedBall a r):ℂ → ℤ)
  have hD (a : ℂ) (_ha : a ∈ s) : (D a).HasFiniteSupport :=
    (divisor f _).finiteSupport (isCompact_closedBall a r)
  unfold count
  rw [sum_finsum_comm s D hD]
  refine finsum_congr fun z => ?_
  by_cases hz : z ∈ K ∧ f z = 0
  · have hnot : z ∉ outside s r := fun h0 => hb z ⟨hz.1,h0⟩ hz.2
    rw [mem_outside] at hnot
    push Not at hnot
    obtain ⟨a,ha,hd⟩ := hnot
    rw [Finset.sum_eq_single_of_mem a ha]
    · unfold D
      rw [hf.divisor_apply hz.1,(hf.mono (h.inner a ha)).divisor_apply
        (mem_closedBall.mpr hd.le)]
    intro b hb' hne
    have hnb : z ∉ closedBall b r := by
      intro hh
      linarith [h.sep a ha b hb' hne.symm,dist_triangle a z b,
        dist_comm z a,mem_closedBall.mp hh,h.pos]
    exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnb
  by_cases hu : f z = 0
  · have hn : z ∉ K := fun hh => hz ⟨hh,hu⟩
    rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hn]
    exact (Finset.sum_eq_zero fun a ha => Function.locallyFinsuppWithin.apply_eq_zero_of_notMem
      (divisor f (closedBall a r)) (fun hh => hn (h.inner a ha hh))).symm
  rw [divisor_zero hf hu]
  exact (Finset.sum_eq_zero fun a ha => divisor_zero (hf.mono (h.inner a ha)) hu).symm

theorem compare (h : Discs K s r) (hf : AnalyticOnNhd ℂ f K) (hg : AnalyticOnNhd ℂ g K)
    (hu : ∀ z ∈ K ∩ outside s r, Near f g z) : count g K = count f K := by
  rw [h.split hf (fun z hz => (hu z hz).1),h.split hg (fun z hz => (hu z hz).ne)]
  refine Finset.sum_congr rfl fun a ha => count_ball_eq (hf.mono (h.sub a ha))
    (hg.mono (h.sub a ha)) h.pos ?_
  exact fun z hz hd => hu z (h.annulus a ha z hz hd)

end Discs

theorem stability (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K)
    (hb : ∀ z ∈ frontier K, f z ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g K →
      (∀ z ∈ K, ‖g z-f z‖ ≤ ε) → count g K = count f K := by
  classical
  let s := (zeros_finite hK hf hb).toFinset
  have hs (a : ℂ) (ha : a ∈ s) : a ∈ interior K := by
    have ha' : a ∈ K ∩ f ⁻¹' {0} := (Set.Finite.mem_toFinset _).mp ha
    by_contra hn
    exact hb a ⟨subset_closure ha'.1,hn⟩ ha'.2
  obtain ⟨r,hr⟩ := discs_exist hs
  have h0 (z : ℂ) (hz : z ∈ K ∩ outside s r) : 0 < ‖f z‖/5 := by
    have hn : f z ≠ 0 := by
      intro he
      have hin : z ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨hz.1,he⟩
      have hu := mem_outside.mp hz.2 z hin
      rw [dist_self] at hu
      exact hr.pos.not_ge hu
    exact div_pos (norm_pos_iff.mpr hn) (by norm_num)
  have hc := outside_compact hK s r
  have hd : ContinuousOn (fun z => ‖f z‖/5) (K ∩ outside s r) :=
    (hf.continuousOn.mono inter_subset_left).norm.div_const _
  have hu : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K ∩ outside s r, ε ≤ ‖f z‖/5 := by
    rcases (K ∩ outside s r).eq_empty_or_nonempty with he|hne
    · exact ⟨1,one_pos,by simp [he]⟩
    obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn hne hd
    exact ⟨_,h0 z hz,fun _ hx => hmin hx⟩
  obtain ⟨ε,hε,he⟩ := hu
  refine ⟨ε,hε,fun g hg hnear => hr.compare hf hg ?_⟩
  intro z hz
  refine ⟨?_,(hnear z hz.1).trans (he z hz)⟩
  intro hh
  have hh' := h0 z hz
  simp [hh] at hh'

end XXZ.Step70.Angles.Rouche
end

/-! Step 70, step70_assignment.md §4. Rouché's theorem for compact
sets. A linear homotopy preserves the boundary condition. The
integer count is locally constant by the two-radius Jensen estimate.
No connectedness or smoothness of the boundary is required. -/
noncomputable section
open Filter Metric Real Set
open scoped Topology
namespace XXZ.Step70.Angles.Rouche

variable {f g : ℂ → ℂ} {K : Set ℂ}

theorem compare (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K)
    (hg : AnalyticOnNhd ℂ g K)
    (hb : ∀ z ∈ frontier K, ‖g z-f z‖ < ‖f z‖) :
    count g K = count f K := by
  let H := fun (t : ℝ) (z : ℂ) => f z + (t:ℂ)*(g z-f z)
  have ha (t : ℝ) : AnalyticOnNhd ℂ (H t) K :=
    fun z hz => (hf z hz).add (analyticAt_const.mul ((hg z hz).sub (hf z hz)))
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z : ℂ) (hz : z ∈ frontier K) : H t z ≠ 0 := by
    intro he
    have hu : (t:ℂ)*(g z-f z) = -f z := eq_neg_of_add_eq_zero_right he
    have he' := congrArg norm hu
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,norm_neg] at he'
    exact (hb z hz).not_ge (he' ▸ mul_le_of_le_one_left (norm_nonneg _) ht.2)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.sub hf.continuousOn)
  let N := fun t => count (H t) K
  have hc : ContinuousOn N (Icc (0:ℝ) 1) := by
    intro t ht
    obtain ⟨ε,hε,hd⟩ := stability hK (ha t) (hn t ht)
    have hu : 0 < max C 1 := zero_lt_one.trans_le (le_max_right C _)
    have hnear : N =ᶠ[𝓝 t] fun _ => N t := by
      filter_upwards [ball_mem_nhds t (div_pos hε hu)] with u htu
      apply hd (H u) (ha u)
      intro z hz
      rw [show H u z-H t z = ((u:ℂ)-t)*(g z-f z) by unfold H; ring,
        norm_mul,← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left ((hC z hz).trans (le_max_left _ _)) dist_nonneg).trans
        ((lt_div_iff₀ hu).mp (mem_ball.mp htu)).le
    exact ((continuousAt_const (y:=N t)).congr_of_eventuallyEq hnear).continuousWithinAt
  have he := isPreconnected_Icc.constant hc (right_mem_Icc.mpr zero_le_one)
    (left_mem_Icc.mpr zero_le_one)
  have h1 : H 1 = g := by funext z; simp [H]
  have h0 : H 0 = f := by funext z; simp [H]
  unfold N at he
  rwa [h1,h0] at he

/-- Compare after clearing denominators. The denominators may
vanish inside the compact set. -/
theorem compare_quotient {A B U V : ℂ → ℂ}
    (hK : IsCompact K) (hA : AnalyticOnNhd ℂ A K) (hB : AnalyticOnNhd ℂ B K)
    (hU : AnalyticOnNhd ℂ U K) (hV : AnalyticOnNhd ℂ V K)
    (hn : ∀ z ∈ frontier K, B z ≠ 0 ∧ U z ≠ 0 ∧ V z ≠ 0)
    (hb : ∀ z ∈ frontier K, ‖A z/(B z/U z)-V z‖ < ‖V z‖) :
    count A K + count U K = count B K + count V K := by
  have ha (z : ℂ) (hz : z ∈ frontier K) : A z ≠ 0 := by
    intro he
    have hh := hb z hz
    rw [he,zero_div,zero_sub,norm_neg] at hh
    exact lt_irrefl _ hh
  have hc (z : ℂ) (hz : z ∈ frontier K) :
      ‖(A*U) z-(B*V) z‖ < ‖(B*V) z‖ := by
    obtain ⟨h1,_,_⟩ := hn z hz
    have hu := hb z hz
    rw [div_div_eq_mul_div,div_sub' h1,norm_div,div_lt_iff₀ (norm_pos_iff.mpr h1)] at hu
    simpa only [Pi.mul_apply,mul_comm (V z) (B z),norm_mul,
      mul_comm ‖V z‖ ‖B z‖] using hu
  rw [← count_mul hK hA hU ha (fun z hz => (hn z hz).2.1),
    ← count_mul hK hB hV (fun z hz => (hn z hz).1) (fun z hz => (hn z hz).2.2)]
  exact compare hK (hB.mul hV) (hA.mul hU) hc

end XXZ.Step70.Angles.Rouche
end
