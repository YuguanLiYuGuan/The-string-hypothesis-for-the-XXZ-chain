import XXZ.PhaseFourGAngleWeakCompare
import XXZ.PhaseFourGAngleWeakTruncate

/-! Step 70, step70_assignment.md §6. The logarithmic derivative
comparison holds on every retained string. A bounded error in the
self-interaction term does not affect the order n lower bound. -/
noncomputable section
open Real Set Filter Metric Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Fusion Contour Contour.Extension Phase

variable {α a l M x c B : ℝ} {n k : ℕ} {Z : ℕ → Finset ℝ}
  {P : ℂ[X]} {z : Member (ordinaryRow α) k Z → ℂ}
  {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α}

def quotient (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (n : ℕ) (P : ℂ[X])
    (a : ℝ) (z : Member (ordinaryRow α) k Z → ℂ) (u : StringIndex k Z) :=
  smoothed (atRow hα hi u.1) n P a (displaced a z (lastMark hα hi u))
    (displaced a z (firstMark hα hi u))

def Compared (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (d : Step65.Physical.Data n a)
    (w : Word n) (z : Member (ordinaryRow α) k Z → ℂ) :=
  ∀ u : StringIndex k Z,
    CircleComparison n u.2.val (actualFactors (atRow hα hi u.1) d w).psi
      (quotient hα hi n (Q n (d.w w)) a z u) (displaced a z (lastMark hα hi u))
        (displaced a z (firstMark hα hi u))

def controlled (σ c l M B : ℝ) (n : ℕ) (f : ℂ → ℂ) :=
  OnSegment f l M ∧ ∀ x ∈ Icc l M, c < deriv (realPhase σ n l f) x ∧
    ∀ g a b, CircleComparison n x f g a b → ∀ L : ℂ,
      ‖L - logDeriv (fun y => (-1:ℂ) / g y) x‖ ≤ B → c*n < ‖L‖

theorem linear_bound {σ : ℝ} {f : ℂ → ℂ} (hs : σ = 1 ∨ σ = -1)
    (h : OnSegment f l M) (hx : x ∈ Icc l M) (hn : 0 < n)
    (hd : c < deriv (realPhase σ n l f) x)
    (he : 12*assignmentError n ≤ circleRadius n)
    (hδ : 12*assignmentError n / (circleRadius n)^2 < 1)
    (hb : B+1 < c*n) {g : ℂ → ℂ} {A D : ℂ} (hg : CircleComparison n x f g A D)
    {L : ℂ} (hh : ‖L - logDeriv (fun y => (-1:ℂ) / g y) x‖ ≤ B) :
    c*n < ‖L‖ := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₀ : c < (1/π)*|(logDeriv f x).im|/(2*n) := by
    rw [h.phase_deriv hx] at hd
    refine hd.trans_le ((le_abs_self _).trans_eq ?_)
    rw [rate,abs_mul,abs_neg,abs_div,abs_of_pos pi_pos,abs_div,abs_neg,
      abs_of_pos (by positivity : 0 < 2*(n:ℝ)),←mul_div_assoc]
    rcases hs with rfl|rfl <;> simp
  have h₁ : 2*c*n < ‖logDeriv f x‖ := by
    rw [lt_div_iff₀ (by positivity : 0 < 2*(n:ℝ))] at h₀
    have h₂ : (1:ℝ)/π ≤ 1 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])
    linarith [mul_le_mul_of_nonneg_right h₂ (abs_nonneg (logDeriv f x).im),
      Complex.abs_im_le_norm (logDeriv f x)]
  have hu := (hg.error ⟨(h x hx).2,(h x hx).1.differentiableAt⟩ hn he).trans_lt hδ
  let D := logDeriv (fun y => (-1:ℂ) / g y) x
  have h₂ := norm_sub_norm_le D L
  rw [norm_sub_rev] at h₂
  have h₃ := norm_sub_norm_le (logDeriv f x) (-D)
  rw [norm_neg,sub_neg_eq_add] at h₃
  unfold D at h₂ h₃
  linarith

structure Witness (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (d : Step65.Physical.Data n a)
    (w : Word n) (l B c : ℝ) (z : Member (ordinaryRow α) k Z → ℂ) : Prop where
  lifted : Lifted n (ordinaryRow α) k Z a (Q n (d.w w)) z
  separated : Separated n (ordinaryRow α) k Z a l
  isolated : Isolated n (ordinaryRow α) k Z (Q n (d.w w)) z
  radius : SmallRadius n l
  vertices : ∀ j < k, VertexSeparated n (atRow hα hi j) a
  compared : Compared hα hi d w z
  lower : ∀ u : StringIndex k Z, ∀ L : ℂ,
    ‖L - logDeriv (fun y => (-1:ℂ) / quotient hα hi n (Q n (d.w w)) a z u y) u.2.val‖ ≤ B →
      c*n < ‖L‖

theorem Witness.discs {d : Step65.Physical.Data n a} {w : Word n}
    (h : Witness hα hi d w l B c z) (u : StringIndex k Z) :
    DiscVertices (atRow hα hi u.1) n (Q n (d.w w)) a u.2.val
      (displaced a z (lastMark hα hi u)) (displaced a z (firstMark hα hi u)) :=
  h.isolated.disc h.lifted h.separated (Q_leading _ _).1.ne_zero h.radius u (h.vertices _ u.1.isLt)

theorem Witness.restrict {d : Step65.Physical.Data n a} {w : Word n} {T : ℕ → Finset ℝ}
    (h : Witness hα hi d w l B c z) (ht : ∀ j < k, T j ⊆ Z j) :
    Witness hα hi d w l B c (z ∘ includeMember le_rfl ht) :=
  ⟨h.lifted.restrict le_rfl ht, h.separated.restrict le_rfl ht,
    h.isolated.restrict h.lifted h.separated le_rfl ht,h.radius,h.vertices,
    fun u => h.compared (includeString le_rfl ht u),
    fun u => h.lower (includeString le_rfl ht u)⟩

namespace WindowRows

variable {β : ℕ → ℝ} {E : ∀ n, Finset (Word n)}
  {d : ∀ n, Step65.Physical.Data n (β n)} {S : CentreSets}
  {N : ℕ → ℕ} {w : ∀ i, Word (N i)}
  (h : WindowRows d hα hi l M E S)
  (hn : Tendsto N atTop atTop) (hw : ∀ᶠ i in atTop, w i ∉ E (N i))
  (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
  (hi' : ∀ n, Irrational (β n))

include h hn hw hβ hm hi'

theorem analytic (j : ℕ) :
    let t := atRow hα hi j
    ∀ᶠ i in atTop, OnSegment (actualFactors t (d (N i)) (w i)).psi (l/2) (M+l/2) ∧
      ∀ x ∈ Icc l M, ∀ y ∈ closedBall (x:ℂ) (circleRadius (N i)),
        AnalyticAt ℂ (actualFactors t (d (N i)) (w i)).psi y := by
  let t := atRow hα hi j
  have H : ∀ᶠ n in atTop, ∀ v, v ∉ E n →
      OnSegment (actualFactors t (d n) v).psi (l/2) (M+l/2) ∧
      ∀ x ∈ Icc l M, ∀ y ∈ closedBall (x:ℂ) (circleRadius n),
        AnalyticAt ℂ (actualFactors t (d n) v).psi y := by
    refine all_characters h.negligible ?_
    intro v hv
    have hf := (h.regular v hv).1
    have hM : l/2 ≤ M+l/2 := by linarith [h.lower,h.ordered]
    obtain ⟨r,_,hr,_,hb⟩ := psi_bounds d v t hi hβ hm hi' (localError_of_small d v hf)
      h.lower h.ordered.le
    have ht : Tendsto circleRadius atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (α:=ℝ) (by norm_num : (5:ℕ) ≠ 0)).comp
        tendsto_natCast_atTop_atTop)
    filter_upwards [hb,ht.eventually_lt_const hr,
      on_segment d v t hi hβ hm hi' hf (half_pos h.lower) hM] with n hb ht hs
    exact ⟨hs,fun x hx y hy => ((hb x hx).2.2 y (closedBall_subset_ball ht hy)).1⟩
  filter_upwards [hn.eventually H,hw] with i hi₁ hi₂ using hi₁ _ hi₂

theorem comparison (k : ℕ) :
    ∀ᶠ i in atTop, ∀ (Z : ℕ → Finset ℝ), (∀ j < k, Z j ⊆ S j (N i) (w i)) →
      ∀ z, Lifted (N i) (ordinaryRow α) k Z (β (N i)) (Q (N i) ((d (N i)).w (w i))) z →
        Separated (N i) (ordinaryRow α) k Z (β (N i)) l →
        Isolated (N i) (ordinaryRow α) k Z (Q (N i) ((d (N i)).w (w i))) z →
        Compared hα hi (d (N i)) (w i) z := by
  have h₁ := (eventually_all_finset (Finset.range k)).mpr
    (fun j _ => h.analytic hn hw hβ hm hi' j)
  have h₂ := (eventually_all_finset (Finset.range k)).mpr
    (fun j _ => vertex_separated hi hβ (atRow hα hi j))
  have h₃ := (eventually_all_finset (Finset.range k)).mpr
    (fun j _ => h.inside j)
  have h₄ := (eventually_all_finset (Finset.range k)).mpr
    (fun j _ => circle_scale ((atRow hα hi j).u+2*(atRow hα hi j).v))
  filter_upwards [h₁,hn.eventually h₂,hn.eventually h₃,hn.eventually h₄,
    hn.eventually (smallRadius h.lower),hw] with i h₁ h₂ h₃ h₄ hr hw Z hZ z hz hs hu u
  have hj := Finset.mem_range.mpr u.1.isLt
  obtain ⟨hx,_,hb⟩ := h₃ _ hj _ hw _ (hZ _ u.1.isLt u.2.property)
  exact DiscVertices.compare (d (N i)) (w i) (hm _) (hi' _) hi
    (hu.disc hz hs (Q_leading _ _).1.ne_zero hr u (h₂ _ hj)) hb
    ((h₁ _ hj).2 _ (Ioc_subset_Icc_self hx)) hr.approx hr.real (h₄ _ hj).1 (h₄ _ hj).2

theorem lower_control (B : ℝ) (j : ℕ) :
    let t := atRow hα hi j
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, controlled t.σ c (l/2) (M+l/2) B (N i)
      (actualFactors t (d (N i)) (w i)).psi := by
  let t := atRow hα hi j
  obtain ⟨c,_,hc,_,hd⟩ := phaseDerivative_bounds hα hi j
    (show l/2 ≤ M+l/2 by linarith [h.lower,h.ordered]) (h.derivative j N hn w hw)
  have he : ∀ᶠ n : ℕ in atTop, 12*assignmentError n / (circleRadius n)^2 < 1 := by
    simpa only [pow_zero,one_mul,circleRadius] using
      (derivative_error_limit 0).eventually_lt_const zero_lt_one
  have hh := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hn).const_mul_atTop hc
  refine ⟨c,hc,?_⟩
  filter_upwards [h.analytic hn hw hβ hm hi' j,hd,hn.eventually radius_comparison,
    hn.eventually (eventually_gt_atTop 0),hn.eventually he,hh.eventually (eventually_gt_atTop (B+1))]
    with i ha hd h₁ h₂ h₃ h₄
  exact ⟨ha.1,fun x hx => ⟨(hd x hx).1,fun _ _ _ hg _ hL =>
    linear_bound t.sign ha.1 hx h₂ (hd x hx).1 h₁ h₃ h₄ hg hL⟩⟩

theorem witnesses (k : ℕ) (B : ℝ) (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n)) :
    ∃ (C : ℝ) (Z : ℕ → ℕ → Finset ℝ), 0 < C ∧
      (∀ j < k, Tendsto (fun i => ((Z i j).card:ℝ)/N i) atTop (𝓝 (targetRow α l M j))) ∧
      ∀ᶠ i in atTop, (∀ j < k, Z i j ⊆ S j (N i) (w i)) ∧
        ∃ z : Member (ordinaryRow α) k (Z i) → ℂ, Witness hα hi (d (N i)) (w i) l B C z := by
  obtain ⟨Y,δ,hδ,hr⟩ := h.retained hn hw k hβ hm hi' hc ht
  choose b hb hb' using h.lower_control hn hw hβ hm hi' B
  let p : (Finset.range (k+1)).Nonempty := ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  let C := (Finset.range (k+1)).inf' p b
  have hC : 0 < C := by
    unfold C
    rw [Finset.lt_inf'_iff]
    exact fun j _ => hb j
  refine ⟨C,Y,hC,h.retained_count hn hw hδ hr,?_⟩
  have h₁ := (eventually_all_finset (Finset.range k)).mpr (fun j _ => hb' j)
  have h₂ := (eventually_all_finset (Finset.range k)).mpr (fun j _ => h.labelled hn hw j)
  have hv := (eventually_all_finset (Finset.range k)).mpr
    (fun j _ => vertex_separated hi hβ (atRow hα hi j))
  filter_upwards [hr,h₁,h₂,h.comparison hn hw hβ hm hi' k,
    hn.eventually (smallRadius h.lower),hn.eventually hv] with i hr h₁ h₂ h₃ h₅ h₆
  obtain ⟨z,hz,hu⟩ := hr.roots
  have h₄ := h₃ (Y i) hr.subset z hz hr.separated hu
  refine ⟨hr.subset,z,hz,hr.separated,hu,h₅,fun j hj => h₆ j (Finset.mem_range.mpr hj),h₄,?_⟩
  intro u L hL
  have hj := Finset.mem_range.mpr u.1.isLt
  have hx := (h₂ _ hj _ (hr.subset _ u.1.isLt u.2.property)).1
  have hle : C ≤ b u.1 := Finset.inf'_le _ (Finset.mem_range.mpr (u.1.isLt.trans (Nat.lt_succ_self _)))
  exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans_lt
    (((h₁ _ hj).2 _ hx).2 _ _ _ (h₄ u) _ hL)

end WindowRows
end XXZ.Step70.Angles.Potential
end
