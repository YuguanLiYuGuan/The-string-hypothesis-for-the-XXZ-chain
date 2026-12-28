import AFZBase
import AnnalsGibbs.ClaudeTBAGapC30
import AnnalsGibbs.ClaudeTBATruncK

/-!
On the real interval used in the Jensen estimate we only need a fixed error 1/2.
We use (P1), without a rate. The changes of variables and the induction on the
table follow Inv.RateP.arc and Inv.rateT_row. The four offsets are those of
Inv.zeroFree_ordinary. We keep both factors of every inversion product.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Axis Lim Seg Plane Smooth Har Ang TBA.Inv TBA.Trunc
open Raw (likely)

set_option autoImplicit false

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}

section Arbitrary
variable {s c : ℂ → ℂ} {t φ T : ℝ} {ε : ℂ} {E : Set ℝ} {Q : ∀ L, Ω L → ℂ → ℂ}
  (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (e : Lim.Ends)
  (hQ : ∀ L ω, MidGeo s c t φ ε E (Q L ω))
  (hF : ∀ L ω, HolExt (e.h s c (t * Complex.I) L) (Q L ω) t E (F L ω))
include hs hc hQ hF

theorem close_shift {D : ℕ} (hD : 0 < D)
    (hP : EstP P t φ T E (fun L => e.h s c (t * Complex.I) L) F D) (i : ℕ) {K : Set ℂ} (hK : IsCompact K)
    (hKT : ∀ w ∈ K, w.re ∉ E ∧ |w.im + 2*i*t - (φ - D*t)| < T) :
    ∀ᶠ a : Σ L, Ω L in likely P, ∀ w ∈ K, BothClose (e.h s c (t * Complex.I) a.1) (F a.1 a.2) i (i+D) w := by
  let g : ℂ → ℂ := fun w => w + ((2*i*t - (φ - D*t) : ℝ) : ℂ) * Complex.I
  have gre : ∀ w, (g w).re = w.re := fun w => by simp [g]
  have gim : ∀ w, (g w).im = w.im + 2*i*t - (φ - D*t) := fun w => by simp [g]; ring
  have gsh : ∀ w, shiftD t φ D (g w) = w + 2*i*(t * Complex.I) := fun w => by unfold shiftD g; push_cast; ring
  have h1 := hP (g '' K) (hK.image (by unfold g; fun_prop)) (by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨by rw [gim]; exact (hKT w hw).2, by rw [gre]; exact (hKT w hw).1⟩) (1/2) one_half_pos
  change Tendsto (fun L => P L {ω | ¬ ∀ w ∈ K, BothClose (e.h s c (t * Complex.I) L) (F L ω) i (i+D) w}) atTop (𝓝 0)
  refine Inv.prob_mono h1 (Eventually.of_forall fun L ω hω => ?_)
  by_contra bad
  refine hω fun w hw => ?_
  change ‖relP _ _ _ _ _ - 1‖ ≤ 1/2
  rw [relP_shift (hQ L ω) hs hc e L (hF L ω) i hD (hKT w hw).1]
  exact le_of_not_ge fun h => bad ⟨g w, mem_image_of_mem _ hw, by beta_reduce; rw [gsh]; exact h⟩

theorem close_edge (i : ℕ) {K : Set ℂ} (hK : ∀ w ∈ K, w.re ∉ E) :
    ∀ᶠ a : Σ L, Ω L in likely P, ∀ w ∈ K, BothClose (e.h s c (t * Complex.I) a.1) (F a.1 a.2) i (i+1) w := by
  refine Eventually.of_forall fun a w hw => ?_
  change ‖relP _ _ _ _ _ - 1‖ ≤ 1/2
  rw [relP_edge (hQ a.1 a.2) hs hc e a.1 (hF a.1 a.2) i (hK w hw), sub_self, norm_zero]
  exact one_half_pos.le

end Arbitrary

theorem close_axis {s c : ℂ → ℂ} {t : ℝ} {ε : ℂ} {E : Set ℝ} {Q : ∀ L, Ω L → ℂ → ℂ}
    (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (e : Lim.Ends) (ht : 0 < t)
    (hQ : ∀ L ω, MidGeo s c t 0 ε E (Q L ω))
    (hF : ∀ L ω, HolExt (e.h s c (t * Complex.I) L) (Q L ω) t E (F L ω))
    (hP : ∀ D, 2 ≤ D → EstP P t 0 t E (fun L => e.h s c (t * Complex.I) L) F D)
    {x₁ x₂ : ℝ} (hx : ∀ x ∈ Icc x₁ x₂, x ∉ E) {j : ℕ} (hj : 1 ≤ j) :
    ∀ᶠ a : Σ L, Ω L in likely P, ∀ x ∈ Icc x₁ x₂,
      RowClose (e.h s c (t * Complex.I) a.1) (F a.1 a.2) j 1 (x + rowSh t j) := by
  let K := lineK (((j:ℝ)+2)*t) x₁ x₂
  have hK : IsCompact K := lineK_compact _ _ _
  have k1 : ∀ w ∈ K, w.re ∉ E := fun w hw => hx _ (mem_lineK hw).1
  have k2 : ∀ w ∈ K, w.im = -(((j:ℝ)+2)*t) := fun w hw => (mem_lineK hw).2
  have edge := fun i => close_edge (P := P) hs hc e hQ hF i k1
  have a1 : ∀ᶠ a : Σ L, Ω L in likely P, ∀ w ∈ K, BothClose (e.h s c (t * Complex.I) a.1) (F a.1 a.2) 1 (j+1) w := by
    rcases hj.eq_or_lt with h | h
    · subst j; exact edge 1
    · rw [add_comm j 1]
      exact close_shift hs hc e hQ hF hj (hP j h) 1 hK fun w hw => ⟨k1 w hw, by
        refine lt_of_eq_of_lt ?_ ht
        rw [abs_eq_zero, k2 w hw]; push_cast; ring⟩
  have a2 := close_shift hs hc e hQ hF (by omega) (hP (j+2) (by omega)) 0 hK fun w hw => ⟨k1 w hw, by
    refine lt_of_eq_of_lt ?_ ht
    rw [abs_eq_zero, k2 w hw]; push_cast; ring⟩
  rw [zero_add] at a2
  filter_upwards [a1, a2, edge (j+1), edge 0] with a h1 h2 h3 h4 x hx'
  have hw : (x:ℂ) + rowSh t j ∈ K := ⟨x, hx', by simp [rowSh, sub_eq_add_neg]⟩
  exact ⟨h1 _ hw, h2 _ hw, h3 _ hw, h4 _ hw⟩

section Table
variable {α : ℝ} {Λ : ℕ∞} {n : ∀ L, Ω L → ℕ} {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool}

/-- Simultaneous control of the inversion product on a compact subset of a translated strip. -/
def CloseT (P : ∀ L, Measure (Ω L)) (e : Lim.Ends) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) (α : ℝ) (m : ℕ) (δ T : ℝ) : Prop :=
  ∀ (i : ℕ) (k : ℤ) (K : Set ℂ), IsCompact K → (∀ w ∈ K, w.re ≠ 0 ∧ |w.im - π + 2*i*(π*α) - δ - k*(2*π)| < T) →
    ∀ᶠ a : Σ L, Ω L in likely P, ∀ w ∈ K,
      BothClose (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) i (i+m) w

theorem CloseT.mono {e : Lim.Ends} {m : ℕ} {δ T T' : ℝ} (h : CloseT P e F α m δ T) (hT : T' ≤ T) : CloseT P e F α m δ T' :=
  fun i k K hK hw => h i k K hK fun w hw' => ⟨(hw w hw').1, (hw w hw').2.trans_le hT⟩

variable (e : Lim.Ends) (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
include hr hF

theorem closeT_one (δ T : ℝ) : CloseT P e F α 1 δ T := fun i _ _ _ hw =>
  close_edge Complex.differentiable_sinh Complex.differentiable_cosh e (fun L ω => geo_plane (π*α) 0 (hr L ω)) hF i
    fun w hw' => (hw w hw').1

/-- The length D_j, by Proposition 3.2 for the row j. -/
theorem closeT_D {j : ℕ} (h1 : 1 ≤ j)
    (hR : EstP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j)) :
    CloseT P e F α (dimR α j) ((row α j).σ * π * (row α j).d) (π * (row α j).c) := fun i k K hK hw => by
  obtain ⟨m, hm⟩ := phD_int α j
  have hD : 0 < dimR α j := Nat.add_pos_left (u_pos α j h1) _
  have hG : ∀ L ω, MidGeo Complex.sinh Complex.cosh (π*α) (Ang.phD α j) ((-1)^m) {0} (Qplane (r L ω)) := fun L ω => by
    rw [hm]; exact geo_plane (π*α) m (hr L ω)
  have h3 : ((dimR α j : ℕ) : ℝ) * (π * α) = π * (1 - (row α j).σ * (row α j).d) - m * π := by
    rw [← hm]; unfold Ang.phD dimR; push_cast; ring
  let g : ℂ → ℂ := fun w => w + ((m - 1 - k : ℤ) : ℂ) * ((2 * π : ℝ) * Complex.I)
  have gre : ∀ w, (g w).re = w.re := fun w => by simp [g]
  have gim : ∀ w, (g w).im = w.im + (m - 1 - k) * (2*π) := fun w => by simp [g]
  have h4 := close_shift (K := g '' K) Complex.differentiable_sinh Complex.differentiable_cosh e hG hF hD hR i
    (hK.image (by unfold g; fun_prop)) (by
      rintro _ ⟨w, hw', rfl⟩
      refine ⟨by rw [gre]; exact (hw w hw').1, ?_⟩
      have h5 := (hw w hw').2
      rw [gim, h3, hm]
      rwa [show w.im + (m - 1 - k) * (2*π) + 2*i*(π*α) - (m * π - (π * (1 - (row α j).σ * (row α j).d) - m * π)) =
        w.im - π + 2*i*(π*α) - (row α j).σ * π * (row α j).d - k*(2*π) by ring])
  filter_upwards [h4] with a h5 w hw'
  have h6 := h5 (g w) (mem_image_of_mem _ hw')
  change ‖relP _ _ _ _ (g w) - 1‖ ≤ 1/2 at h6
  unfold g at h6
  rw [relP_zper e a.1 (r a.1 a.2) (hF a.1 a.2) (by omega) (m - 1 - k) (hw w hw').1] at h6
  exact h6

/-- The lengths u_j and v_j: they are 1 or the dimension of an earlier row. -/
theorem closeT_row (hL : IsLen α Λ)
    (hR : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → EstP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j)) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ) :
    CloseT P e F α (row α j).u ((row α j).σ * π * (row α j).A) (π * (row α j).c) ∧
    CloseT P e F α (row α j).v (-((row α j).σ * π * (row α j).c)) (π * (row α j).A) := by
  induction j, h1 using Nat.le_induction with
  | base => exact ⟨closeT_one e hr hF _ _, closeT_one e hr hF _ _⟩
  | succ j h1 ih =>
    have h3 := (lt_of_succ h2).le
    obtain ⟨tU, tV⟩ := ih h3
    have tD : CloseT P e F α ((row α j).u + (row α j).v) ((row α j).σ * π * (row α j).d) (π * (row α j).c) :=
      closeT_D e hr hF h1 (hR j h1 h3)
    have hc := hL.c_pos h1 h3
    have hdA : π * (row α j).d ≤ π * (row α j).A :=
      mul_le_mul_of_nonneg_left (by unfold Step.d; linarith) Real.pi_pos.le
    by_cases hs : (row α j).d < (row α j).c
    · obtain ⟨⟨e1, e2, e3, e4, e5⟩, -⟩ := nxt_sw (H := fun _ _ => 0) (V := fun _ => 0) h1 hs
      rw [e1, e2, e3, e4, e5, show -(row α j).σ * π * (row α j).c = -((row α j).σ * π * (row α j).c) by ring,
        show -(-(row α j).σ * π * (row α j).d) = (row α j).σ * π * (row α j).d by ring]
      exact ⟨tV.mono hdA, tD⟩
    · obtain ⟨⟨e1, e2, e3, e4, e5⟩, -⟩ := nxt_not (H := fun _ _ => 0) (V := fun _ => 0) h1 hs
      rw [e1, e2, e3, e4, e5]
      exact ⟨tD, tV.mono hdA⟩


theorem close_ordinary (hL : IsLen α Λ)
    (hP1 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → EstP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j)) {R : ℕ} (h1 : 1 ≤ R)
    (h2 : ((R+1:ℕ):ℕ∞) ≤ Λ) {x₁ x₂ : ℝ} (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    ∀ᶠ a : Σ L, Ω L in likely P, ∀ x ∈ Icc x₁ x₂,
      RowClose (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2)
        (row α R).u (row α R).v (x + rowTau α R) := by
  have hτ := mul_pos Real.pi_pos (hL.c_pos h1 (lt_of_succ h2).le)
  have hτ' := mul_pos Real.pi_pos (hL.c_pos (show 1 ≤ R+1 by omega) h2)
  have h3 := (lt_of_succ h2).le
  obtain ⟨tU, tV⟩ := closeT_row e hr hF hL hP1 h1 h3
  have tD := closeT_D e hr hF (show 1 ≤ R+1 by omega) (hP1 (R+1) (by omega) h2)
  obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := phase_int α R
  obtain ⟨hc, hd, hA, -⟩ := row_data hL h1 h3
  obtain ⟨n1, n2⟩ := next_D α h1
  have hπ := Real.pi_pos
  have hdd : (row α R).d = (row α R).A - (row α R).c := rfl
  have bd : |(row α R).σ * π * (row α R).d| = π * (row α R).d := by rw [mul_assoc, sg_abs', abs_of_nonneg (by positivity)]
  have dD : dimR α (R+1) = (row α R).u + 2 * (row α R).v := n1
  rw [dD, n2] at tD
  let K := lineK (hgtO α R) x₁ x₂
  have hK : IsCompact K := lineK_compact _ _ _
  have k1 : ∀ w ∈ K, w.re ≠ 0 := fun w hw => hx _ (mem_lineK hw).1
  have k2 : ∀ w ∈ K, |w.im + hgtO α R| ≤ 0 := fun w hw => by rw [(mem_lineK hw).2, neg_add_cancel, abs_zero]
  have eh : hgtO α R = π * (1 - (row α R).σ * (row α R).A) + 2 * (row α R).v * (π*α) := rfl
  have a1 := tU (row α R).v (-1) K hK fun w hw => ⟨k1 w hw, by
    refine lt_of_eq_of_lt ?_ ((k2 w hw).trans_lt hτ)
    rw [eh]; congr 1; push_cast; ring⟩
  have a2 := tD 0 (-(1+k)) K hK fun w hw => ⟨k1 w hw, by
    refine lt_of_eq_of_lt ?_ ((k2 w hw).trans_lt hτ')
    rw [eh, hdd]; congr 1; push_cast; linear_combination (-(2 * π)) * hk⟩
  have a3 := tV ((row α R).u + (row α R).v) (m-1) K hK fun w hw => ⟨k1 w hw, by
    have h4 : |w.im + hgtO α R - (row α R).σ * π * (row α R).d| < π * (row α R).A := by
      refine (abs_sub _ _).trans_lt ?_
      rw [bd, hA, mul_add]; linarith [k2 w hw]
    refine lt_of_eq_of_lt ?_ h4
    rw [eh, hdd]; congr 1; push_cast; linear_combination (2 * π) * hm⟩
  have a4 := tV 0 (-(1+k)) K hK fun w hw => ⟨k1 w hw, by
    have h4 : |w.im + hgtO α R + (row α R).σ * π * (row α R).d| < π * (row α R).A := by
      refine (abs_add_le _ _).trans_lt ?_
      rw [bd, hA, mul_add]; linarith [k2 w hw]
    refine lt_of_eq_of_lt ?_ h4
    rw [eh, hdd]; congr 1; push_cast; linear_combination (-(2 * π)) * hk⟩
  rw [add_comm (row α R).v] at a1
  rw [zero_add] at a2 a4
  rw [show (row α R).u + (row α R).v + (row α R).v = (row α R).u + 2 * (row α R).v by omega] at a3
  filter_upwards [a1, a2, a3, a4] with a b1 b2 b3 b4 x hx'
  have hw : (x:ℂ) + rowTau α R ∈ K := ⟨x, hx', by simp [rowTau, Plane.tU, hgtO, sub_eq_add_neg]; ring⟩
  exact ⟨b1 _ hw, b2 _ hw, b3 _ hw, b4 _ hw⟩

/-- For the second type the initial edge is u, and the two arcs have lengths v and u. -/
theorem close_terminal {J : ℕ} (hJ : Complete α J)
    (hP : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ J → EstP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j))
    {x₁ x₂ : ℝ} (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (b' : Bool) :
    ∀ᶠ a : Σ L, Ω L in likely P, ∀ x ∈ Icc x₁ x₂,
      TerminalClose (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2)
        (lastTy α J b').2.1 (lastTy α J b').2.2 (x + (lastTy α J b').1) := by
  have hL := hJ.isLen
  obtain ⟨u, v⟩ := closeT_row e hr hF hL hP hJ.one_le le_rfl
  obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := phase_int α J
  have hA : (row α J).A = (row α J).c := sub_eq_zero.mp hJ.d_last
  have hc := mul_pos Real.pi_pos (hL.c_pos hJ.one_le le_rfl)
  rw [hA] at hm
  let K := (fun x : ℝ => (x:ℂ) + (lastTy α J b').1) '' Icc x₁ x₂
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have h1 : ∀ w ∈ K, w.re ≠ 0 ∧ w.im = (lastTy α J b').1.im := by
    rintro _ ⟨x, hx', rfl⟩
    cases b' <;> simp [lastTy, lastTau, lastTauV, hx x hx']
  have h2 : ∀ x ∈ Icc x₁ x₂, (x:ℂ) + (lastTy α J b').1 ∈ K := fun x hx' => mem_image_of_mem _ hx'
  cases b' with
  | false =>
    have a1 := u 0 (-1) _ hK fun w hw => ⟨(h1 w hw).1, by
      refine lt_of_eq_of_lt ?_ hc
      rw [abs_eq_zero, (h1 w hw).2]
      simp only [lastTy, lastTau, tU, Complex.im_ofReal_mul, Complex.I_im]; push_cast; ring⟩
    have a2 := v (row α J).u (m-1) _ hK fun w hw => ⟨(h1 w hw).1, by
      rw [hA]
      refine lt_of_eq_of_lt ?_ hc
      rw [abs_eq_zero, (h1 w hw).2]
      simp only [lastTy, lastTau, tU, Complex.im_ofReal_mul, Complex.I_im, hA]
      push_cast; linear_combination (2 * π) * hm⟩
    rw [zero_add] at a1
    filter_upwards [a1, a2] with a hu hv x hx'
    exact ⟨hu _ (h2 x hx'), hv _ (h2 x hx')⟩
  | true =>
    have a1 := v 0 (m-1) _ hK fun w hw => ⟨(h1 w hw).1, by
      rw [hA]
      refine lt_of_eq_of_lt ?_ hc
      rw [abs_eq_zero, (h1 w hw).2]
      simp only [lastTy, lastTauV, tU, Complex.im_ofReal_mul, Complex.I_im, hA]
      push_cast; linear_combination (2 * π) * hm⟩
    have a2 := u (row α J).v (m+k-1) _ hK fun w hw => ⟨(h1 w hw).1, by
      refine lt_of_eq_of_lt ?_ hc
      rw [abs_eq_zero, (h1 w hw).2]
      simp only [lastTy, lastTauV, tU, Complex.im_ofReal_mul, Complex.I_im, hA]
      push_cast; linear_combination (2 * π) * hm + (2 * π) * hk⟩
    rw [zero_add] at a1
    filter_upwards [a1, a2] with a hv hu x hx'
    exact ⟨hv _ (h2 x hx'), hu _ (h2 x hx')⟩

end Table

#print axioms close_axis
#print axioms close_ordinary
#print axioms close_terminal
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
