import XXZ.PhaseFourGAngleRoucheCounts

/-! Step 70, step70_assignment.md §§4–5. Count the simple zeros
of 1+Ψ on a compact component and assign their real half-integer
levels. The derivative bound excludes two such levels on a
component of diameter O(n exp(−log² n)). -/
noncomputable section
open Real Set Metric Filter
open scoped Topology
namespace XXZ.Step70.Angles

variable {K : Set ℂ} {f : ℂ → ℂ}

namespace Rouche
open MeromorphicOn

theorem exists_zero (hf : AnalyticOnNhd ℂ f K) (hp : 0 < (count f K).toNat) :
    ∃ z ∈ K, f z = 0 := by
  by_contra! hn
  rw [count_zero hf hn] at hp
  exact lt_irrefl _ hp

theorem count_simple (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K)
    (hb : ∀ z ∈ frontier K, f z ≠ 0)
    (hs : ∀ z ∈ K, f z = 0 → deriv f z ≠ 0) :
    ∃ E : Finset ℂ, E.card = (count f K).toNat ∧ ∀ z, z ∈ E ↔ z ∈ K ∧ f z = 0 := by
  classical
  let E := (zeros_finite hK hf hb).toFinset
  have he (z : ℂ) : z ∈ E ↔ z ∈ K ∧ f z = 0 := Set.Finite.mem_toFinset _
  have hd (z : ℂ) (hz : z ∈ E) : divisor f K z = 1 := by
    obtain ⟨hk,h0⟩ := (he z).mp hz
    rw [hf.divisor_apply hk,
      (hf z hk).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 (hs z hk h0)]
    simp
  have hsub : Function.support (divisor f K) ⊆ E := by
    intro z hz
    refine (he z).mpr ⟨(divisor f K).supportWithinDomain hz,?_⟩
    by_contra hn
    exact hz (divisor_zero hf hn)
  have hc : count f K = E.card := by
    rw [count,finsum_eq_sum_of_support_subset _ hsub]
    calc
      _ = ∑ _z ∈ E, (1:ℤ) := Finset.sum_congr rfl hd
      _ = _ := by simp
  exact ⟨E,by rw [hc,Int.toNat_natCast],he⟩

end Rouche

namespace Phase
open Assignment Rouche

variable {σ l M r c C δ D : ℝ} {n : ℕ}

theorem Band.numbering (h : Band f σ n l M r c C)
    (hK : IsCompact K) (hδ : 0 < δ) (hr : δ < r)
    (hloc : ∀ z ∈ K, ∃ a ∈ Icc (l+δ) (M-δ), z ∈ closedBall (a:ℂ) (min δ (c*δ/C)))
    (hb : ∀ z ∈ frontier K, 1+f z ≠ 0) :
    ∃ (E : Finset ℂ) (x : ℂ → ℝ), E.card = (count (fun w => 1+f w) K).toNat ∧
      (∀ z, z ∈ E ↔ z ∈ K ∧ 1+f z = 0) ∧ Spaced E (fun _ => ()) x (n*C) ∧
      ∀ z ∈ E, x z ∈ Icc l M ∧ Booking.Numbered (realPhase σ n l f) n (x z) ∧
        dist z (x z:ℂ) ≤ fusionError n := by
  classical
  have hf : AnalyticOnNhd ℂ (fun w => 1+f w) K := by
    intro z hz
    obtain ⟨a,ha,hd⟩ := hloc z hz
    have hm : a ∈ Icc l M := ⟨by linarith [ha.1],by linarith [ha.2]⟩
    have hn := closedBall_subset_ball ((min_le_left δ (c*δ/C)).trans_lt hr) hd
    exact analyticAt_const.add (h.regular a hm z hn).1
  have hs (z : ℂ) (hz : z ∈ K) (he : 1+f z = 0) :
      deriv (fun w => 1+f w) z ≠ 0 ∧ ∃! x : ℝ, x ∈ Icc l M ∧
        Booking.Numbered (realPhase σ n l f) n x ∧ dist z (x:ℂ) ≤ fusionError n := by
    obtain ⟨a,ha,hd⟩ := hloc z hz
    exact h.cover hδ hr ha hd he
  obtain ⟨E,hc,hE⟩ := count_simple hK hf hb (fun z hz he => (hs z hz he).1)
  have hm (z : ℂ) (hz : z ∈ E) : ∃ x : ℝ, x ∈ Icc l M ∧
      Booking.Numbered (realPhase σ n l f) n x ∧ dist z (x:ℂ) ≤ fusionError n := by
    obtain ⟨h1,h2⟩ := (hE z).mp hz
    exact (hs z h1 h2).2.exists
  choose! x hx using hm
  have hi : InjOn x (↑E : Set ℂ) := by
    intro z hz w hw he
    obtain ⟨hz1,hz2,hz3⟩ := hx z hz
    obtain ⟨_,_,_,_,hu⟩ := h.zero_near_center hz1 hz2
    have hw3 := (hx w hw).2.2
    rw [← he] at hw3
    exact (hu z (hz3.trans h.error) ((hE z).mp hz).2).trans
      (hu w (hw3.trans h.error) ((hE w).mp hw).2).symm
  refine ⟨E,x,hc,hE,?_,hx⟩
  exact phase_spaced (Nat.cast_pos.mp h.size) h.interval (fun z hz => (hx z hz).1) hi
    (fun z hz => (hx z hz).2.1)

theorem Band.count_le_one (h : Band f σ n l M r c C)
    (hK : IsCompact K) (hδ : 0 < δ) (hr : δ < r)
    (hloc : ∀ z ∈ K, ∃ a ∈ Icc (l+δ) (M-δ), z ∈ closedBall (a:ℂ) (min δ (c*δ/C)))
    (hb : ∀ z ∈ frontier K, 1+f z ≠ 0)
    (hd : ∀ z ∈ K, ∀ w ∈ K, dist z w ≤ D)
    (hsmall : n*C*(D+2*fusionError n) < 1) :
    (count (fun w => 1+f w) K).toNat ≤ 1 := by
  obtain ⟨E,x,hc,hE,hspace,hx⟩ := h.numbering hK hδ hr hloc hb
  rw [← hc,Finset.card_le_one]
  intro z hz w hw
  by_contra hne
  have hu := hspace z hz w hw rfl hne
  have hv : |x z-x w| ≤ D+2*fusionError n := by
    rw [← Real.dist_eq,dist_eq_norm,← Complex.norm_real,Complex.ofReal_sub,← dist_eq_norm]
    have h1 := (hx z hz).2.2
    have h2 := (hx w hw).2.2
    have h3 := hd z ((hE z).mp hz).1 w ((hE w).mp hw).1
    linarith [dist_triangle (x z:ℂ) z (x w:ℂ),dist_triangle z w (x w:ℂ),dist_comm z (x z:ℂ)]
  exact hsmall.not_ge (hu.trans (mul_le_mul_of_nonneg_left hv (mul_pos h.size h.upper).le))

theorem small_diameter (A C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, n*C*(A*n*minRadius n+2*fusionError n) < 1 := by
  have h1 : Tendsto (fun n : ℕ => (A*C)*((n:ℝ)^2*minRadius n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (minRadius_power_limit 2).const_mul (A*C)
  have h2 : Tendsto (fun n : ℕ => (2*C)*((n:ℝ)*minRadius n)) atTop (𝓝 0) := by
    simpa only [mul_zero,pow_one] using (minRadius_power_limit 1).const_mul (2*C)
  have h0 := h1.add h2
  rw [add_zero] at h0
  filter_upwards [h0.eventually_lt_const zero_lt_one,fusionError_le] with n hn he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he zero_le_two))
    (mul_nonneg (Nat.cast_nonneg _) hC.le)) (by linarith)

end Phase
end XXZ.Step70.Angles
end

/-! Step 70, step70_assignment.md §§4–5. Recover one real center
and a zero of every internal vertex function in a small component
with a positive endpoint count difference. Distances to the center
are bounded by the actual diameter plus the inversion error. -/
noncomputable section
open Real Metric Set Filter
open scoped Topology
namespace XXZ.Step70.Angles.Phase
open Assignment Contour Contour.Extension Rouche

variable {K : Set ℂ} {L b e R j n : ℕ} {H : ℕ → ℝ} {f : ℂ → ℂ}
  {α σ l M r c C δ A κ : ℝ} {F : ℕ → Factors}

theorem Band.component (h : Band f σ n l M r c C)
    (D : Segment K L R) (g : Geometry H L b e R) (hδ : 0 < δ) (hr : δ < r)
    (hloc : ∀ z ∈ K, ∃ a ∈ Icc (l+δ) (M-δ), z ∈ closedBall (a:ℂ) (min δ (c*δ/C)))
    (hb : ∀ z ∈ frontier K, 1+f z ≠ 0)
    (hq : CountInequality D.q H L (R+1))
    (hc : count (D.T b (e+1)) K + D.q e = count (fun z => 1+f z) K + D.q (e+1))
    (hsmall : n*C*(A*n*minRadius n+2*fusionError n) < 1)
    (hsize : A*n*minRadius n+fusionError n ≤ assignmentError n) :
    let N := (count (fun z => 1+f z) K).toNat
    D.q (e+1) ≤ D.q e ∧ D.q e ≤ D.q (e+1) + N ∧
      ((∀ z ∈ K, ∀ w ∈ K, dist z w ≤ A*n*minRadius n) →
        N ≤ 1 ∧ (D.q (e+1) < D.q e → ∃ x ∈ Icc l M,
          Booking.Numbered (realPhase σ n l f) n x ∧
          ∀ i, b < i → i ≤ e → ∃ w ∈ K, D.Q i w = 0 ∧ dist w (x:ℂ) ≤ assignmentError n)) := by
  have h1 := g.inner.ordered
  have h2 := g.right.ordered
  have h3 := count_nonneg (D.analytic b (e+1) g.left.ordered.le (by omega) (by omega))
  have hp := (g.counts hq).2.2.1
  refine ⟨hp,by omega,fun hd => ⟨h.count_le_one D.compact hδ hr hloc hb hd hsmall,?_⟩⟩
  intro hpos
  obtain ⟨E,x,hE,hm,_,hx⟩ := h.numbering D.compact hδ hr hloc hb
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  have hk := ((hm z).mp hz).1
  refine ⟨x z,(hx z hz).1,(hx z hz).2.1,?_⟩
  intro i hi hi'
  have hl := g.left.ordered
  obtain ⟨w,hw,hw'⟩ := exists_zero (D.vertex i (by omega) (by omega)) (g.supply hq hpos hi hi')
  exact ⟨w,hw,hw',(dist_triangle _ z _).trans
    ((add_le_add (hd w hw z hk) (hx z hz).2.2).trans hsize)⟩

theorem component_size (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A*n*minRadius n+fusionError n ≤ assignmentError n := by
  have h1 : Tendsto (fun n : ℕ => A*((n:ℝ)*assignmentError n)) atTop (𝓝 0) := by
    simpa only [pow_one,mul_zero] using (assignmentError_limit 1).const_mul A
  have h2 : Tendsto (fun n : ℕ => assignmentError n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using assignmentError_limit 0
  have ht := h1.add h2
  rw [add_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one,fusionError_le] with n hn he
  have hp : 0 < assignmentError n := exp_pos _
  have hh := mul_lt_mul_of_pos_right hn hp
  rw [← assignmentError_sq] at he ⊢
  linarith

/-- Conditional only on the indicated phase estimates and boundary
comparisons. This theorem uses no component zero-count hypothesis. -/
theorem Limits.components (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (h : Limits (atRow hα hi j) F (Icc l M)) (hl : l ≤ M)
    (hr : 0 < r) (hC : 0 < C) (hκ : 0 < κ) (hδ : 0 < δ) (A : ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, ∀ z ∈ ball (a:ℂ) r,
      AnalyticAt ℂ (F n).psi z ∧ (F n).psi z ≠ 0 ∧
      ‖scale (atRow hα hi j).σ n (logDeriv (F n).psi z)‖ ≤ C)
    (hinv : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M,
      ‖inversion ((F n).U a) ((F n).T a)-1‖ ≤ B*fusionError n ∧
      ‖inversion ((F n).Z a) ((F n).G a)-1‖ ≤ B*fusionError n) :
    let t := atRow hα hi j
    let R := t.u+2*t.v
    let b := t.v
    let e := t.u+t.v
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, ∀ (K : Set ℂ) (D : Segment K 0 R),
      (∀ w ∈ K, ∃ a ∈ Icc (l+δ) (M-δ), w ∈ closedBall (a:ℂ) ρ) →
      (∀ w ∈ frontier K, D.psi b e w = (F n).psi w) →
      (∀ w ∈ frontier K, ∀ z : ℂ, 1+(F n).psi z = 0 → minRadius n ≤ dist z w) →
      D.Dominates t.H (exp (-κ*n)) →
      let N := (count (fun z => 1+(F n).psi z) K).toNat
      D.q (e+1) ≤ D.q e ∧ D.q e ≤ D.q (e+1)+N ∧
        ((∀ z ∈ K, ∀ w ∈ K, dist z w ≤ A*n*minRadius n) →
          N ≤ 1 ∧ (D.q (e+1) < D.q e → ∃ x ∈ Icc l M,
            Booking.Numbered (realPhase t.σ n l (F n).psi) n x ∧
            ∀ i, b < i → i ≤ e → ∃ w ∈ K, D.Q i w = 0 ∧ dist w (x:ℂ) ≤ assignmentError n)) := by
  let t := atRow hα hi j
  obtain ⟨b,hb,hcount⟩ := h.counts hα hi hl hr hC hκ hd
  obtain ⟨ρ,c,hρ,hc,hband⟩ := h.band_of_inversion hα hi hl hr hC hB hd hinv
  let d := min (ρ/2) δ
  let s := min d (c*d/C)
  have hp : 0 < d := lt_min (half_pos hρ) hδ
  have h1 : d ≤ δ := min_le_right _ _
  have h2 : d < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have h3 : 0 < s := lt_min hp (div_pos (mul_pos hc hp) hC)
  refine ⟨min (b/2) s,lt_min (half_pos hb) h3,?_⟩
  filter_upwards [hcount,hband,small_diameter A C hC,component_size A]
    with n hn hbn hs hsize K D hloc heq hsep hdom
  have hv (z : ℂ) (hz : z ∈ K) : ∃ a ∈ Icc l M, z ∈ ball (a:ℂ) b := by
    obtain ⟨a,ha,hd'⟩ := hloc z hz
    exact ⟨a,⟨by linarith [ha.1],by linarith [ha.2]⟩,
      closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hb)) hd'⟩
  obtain ⟨hq,hc'⟩ := hn K D hv heq hsep hdom
  refine hbn.component D (t.geometry hi) hp h2 ?_ ?_ hq hc' hs hsize
  · intro z hz
    obtain ⟨a,ha,hd'⟩ := hloc z hz
    exact ⟨a,⟨by linarith [ha.1],by linarith [ha.2]⟩,
      closedBall_subset_closedBall (min_le_right _ _) hd'⟩
  · intro z hz hz'
    have hh := hsep z hz z hz'
    rw [dist_self] at hh
    exact (exp_pos _).not_ge hh

end XXZ.Step70.Angles.Phase
end
