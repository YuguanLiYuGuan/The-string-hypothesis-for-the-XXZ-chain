import AFOSixPlaneGap
import Original56.LawProb
import Bridge.StepsNode
import AnnalsGibbs.ClaudeTBATruncN

/-! Section 6.3, easy plane. As in Bridge.StepsContour the phase
zeros are listed first. The strict gap is obtained on the real line
and extended to a single open rectangle before applying the estimates
for the truncated potentials. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Trunc.AF
open Seg Lim Axis Raw Ang Plane Smooth
open Har (Rect Rect_open)
open Inv (HolExt CRect CRect_compact SecEst UnitTwist dimR)

/-! ### One margin for all sequences h_L -/

section FromEst
variable {α : ℝ} {J : ℕ}
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (ℙ L)] {x₁ x₂ C₂ : ℝ} {n : ∀ L, Ω L → ℕ} {K : Set ℂ}
  {ι' : (Σ L, Ω L) → Type*} [∀ a, Fintype (ι' a)]

/-- `local_irrational_of_est` with τ, γ and p' chosen before h. -/
theorem local_irrational_unif (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
    (e : Ends) (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → SecEst ℙ (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j))
    (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (e.r * L) (cylP ∘ r L ω)) - ∫ y, f (zeta y) ∂(cylE α b z)|}) atTop (𝓝 0))
    (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (N : ℕ) :
    ∃ (τ : ℝ) (k' : (Σ L, Ω L) → ℕ) (p' : ∀ a, Fin (k' a) → ℂ) (γ : ℝ), 0 < τ ∧ 0 < γ ∧
      ZeroList ℙ (Finset.Icc 1 N) (fun j a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) α j)
        (Rect x₁ x₂ 0 (2*τ)) p' ∧
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ (k : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ),
          (∀ a i, ∃ σ ∈ arcShifts (π*α) (rowsN α N), Qplane (r a.1 a.2) (p₀ a i + σ) = 0) ∧
          (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ a) u : ℕ∞) =
            ∑ σ ∈ arcShifts (π*α) (rowsN α N), analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) ∧
          Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) (CRect x₁ x₂ 0 τ) γ fun a ε η w =>
            ∀ j ∈ Icc 1 N, LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2)
              (π*α) (row α j).u (row α j).v ε η (w + rowTau α j) := by
  have hL := inf_of_irrational h0 h1 hi
  have c1 := mul_pos Real.pi_pos (hL.c_pos (Nat.succ_pos N) le_top)
  obtain ⟨δ, d2, hreg, hgap⟩ := Original.AF.rowsN_gap hL b hz h12 hx N
  obtain ⟨τ₀, t0, t1, t2⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx (lt_min c1 d2)
  obtain ⟨τ, k', p', C₂, c₃, g1, g2, g3, g4, g5, g6, g7⟩ := rect_zeros ℙ (Finset.Icc 1 N) (σ := fun j => (row α j).σ)
    (fun j => Plane.sg_sq α j) e.r_pos (fun j hj => phaseOn_ordinary ℙ hL b z e he r hr hν hF (fun j h1 _ => h32 j h1) h12 hx
      (Finset.mem_Icc.1 hj).1 le_top) t0
  rw [Finset.coe_Icc] at g6 g7
  have hK0 : ∀ w ∈ CRect x₁ x₂ 0 τ, w.re ≠ 0 ∧ |w.im| < π * (row α (N+1)).c ∧ |w.im| < δ := fun w hw => by
    obtain ⟨m1, m2⟩ := mem_CRect₀ hw
    exact ⟨t2 ⟨by linarith [m1.1], by linarith [m1.2]⟩, by linarith [min_le_left (π * (row α (N+1)).c) δ],
      by linarith [min_le_right (π * (row α (N+1)).c) δ]⟩
  have : IsFiniteMeasure (cylE α b z) := by rw [cylE_eq hL]; exact cylT_fin hL (eqComp hL b z)
  have H : ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      PlaneContours ℙ h e (π*α) (rowsN α N) r (CRect x₁ x₂ 0 τ) (-π) p' (e.r * δ) :=
    fun h hh hh' => common_plane_prob ℙ hh hh' (fun q hq => by
      obtain ⟨j, ⟨hj,hj'⟩, hq'⟩ := mem_rowsN.mp hq
      exact (rowArcs_spec (hL.adm (Nat.succ_pos N) le_top) hj (by omega) hq').2.1)
      (CRect_compact _ _ _ _) (im_period hL (Nat.succ_pos N) le_top fun w hw =>
        ⟨(hK0 w hw).1, (hK0 w hw).2.1⟩) p' g4 e r hν hμ (Rect_open _ _ _ _)
        (CRect_sub (g2.trans (t1.trans_le (min_le_right _ _)))) hreg hgap
  exact ⟨τ, k', p', e.r * δ, g1, mul_pos (by exact_mod_cast e.r_pos) d2, g5, fun h hh hh' =>
    (H h hh hh').countN ℙ hh hh' hF hL le_top (fun w hw => ⟨(hK0 w hw).1, (hK0 w hw).2.1⟩) g6 g3 g7⟩

/-- `local_rational_of_est` with τ, γ and p' chosen before h. -/
theorem local_rational_unif (hJ : Complete α J) {b z ν : ℝ} (hz : z ≤ 0) (e : Ends)
    (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → j ≤ J → SecEst ℙ (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j))
    (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (e.r * L) (cylP ∘ r L ω)) - ∫ y, f (zeta y) ∂(cylE α b z)|}) atTop (𝓝 0))
    (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    ∃ (τ : ℝ) (ς : (Σ L, Ω L) → ℂ) (k' : (Σ L, Ω L) → ℕ) (p' : ∀ a, Fin (k' a) → ℂ) (γ : ℝ),
      0 < τ ∧ 0 < γ ∧ (∀ a, ς a * ς a = 1 ∧ ∀ w, Qplane (r a.1 a.2)
        (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) = ς a * Qplane (r a.1 a.2) w) ∧
      ZeroList ℙ (typesJ J) (fun i a => psiJ (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (ς a) (F a.1 a.2) α J i)
        (Rect x₁ x₂ 0 (2*τ)) p' ∧
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ (k : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ),
          (∀ a i, ∃ σ ∈ arcShifts (π*α) (rowsJ α J), Qplane (r a.1 a.2) (p₀ a i + σ) = 0) ∧
          (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ a) u : ℕ∞) =
            ∑ σ ∈ arcShifts (π*α) (rowsJ α J), analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) ∧
          Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) (CRect x₁ x₂ 0 τ) γ fun a ε η w =>
            (∀ j ∈ Ico 1 J, LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2)
              (π*α) (row α j).u (row α j).v ε η (w + rowTau α j)) ∧
            ∀ b, LocalT (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α) (ς a)
              (lastTy α J b).2.1 (lastTy α J b).2.2 ε η (w + (lastTy α J b).1) := by
  have hL := hJ.isLen
  obtain ⟨δ,d2,hreg,hgap⟩ := Original.AF.rowsJ_gap hJ b hz h12 hx
  choose ς hς using fun a : Σ L, Ω L => exists_omega hJ (r a.1 a.2)
  have h32' : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → SecEst ℙ (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j) := fun j h1 h2 => h32 j h1 (by exact_mod_cast h2)
  obtain ⟨τ₀, t0, t1, t2⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx
    (lt_min (mul_pos Real.pi_pos (hL.c_pos hJ.one_le le_rfl)) d2)
  obtain ⟨τ, k', p', C₂, c₃, g1, g2, g3, g4, g5, g6, g7⟩ := rect_zeros ℙ (typesJ J)
    (Ψ := fun i a => psiJ (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (ς a) (F a.1 a.2) α J i)
    (σ := Sum.elim (fun j => (row α j).σ) (lastSg α J)) (by
      rintro (j | (_ | _))
      · exact Plane.sg_sq α j
      · exact Plane.sg_sq α J
      · exact (neg_mul_neg _ _).trans (Plane.sg_sq α J)) e.r_pos (by
      rintro (j | b') hj
      · have hj' := Finset.mem_Ico.1 (Finset.inl_mem_disjSum.1 hj)
        exact phaseOn_ordinary ℙ hL b z e he r hr hν hF h32' h12 hx hj'.1 (by exact_mod_cast hj'.2)
      · exact phaseOn_terminal ℙ hL b z e he r hr hν hF h32' h12 hx rfl (fun a => (hς a).1) (fun a => (hς a).2) b') t0
  have m1 : ∀ j ∈ Ico 1 J, (Sum.inl j : ℕ ⊕ Bool) ∈ (typesJ J : Set (ℕ ⊕ Bool)) := fun j hj =>
    Finset.mem_coe.2 (Finset.inl_mem_disjSum.2 (Finset.mem_Ico.2 hj))
  have m2 : ∀ b, (Sum.inr b : ℕ ⊕ Bool) ∈ (typesJ J : Set (ℕ ⊕ Bool)) := fun b =>
    Finset.mem_coe.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ b))
  have hK0 : ∀ w ∈ CRect x₁ x₂ 0 τ, w.re ≠ 0 ∧ |w.im| < π * (row α J).c := fun w hw => by
    obtain ⟨m1, m2⟩ := mem_CRect₀ hw
    exact ⟨t2 ⟨by linarith [m1.1], by linarith [m1.2]⟩, by linarith [min_le_left (π * (row α J).c) δ]⟩
  have : IsFiniteMeasure (cylE α b z) := by rw [cylE_eq hL]; exact cylT_fin hL (eqComp hL b z)
  have H : ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      PlaneContours ℙ h e (π*α) (rowsJ α J) r (CRect x₁ x₂ 0 τ) (-π) p' (e.r * δ) :=
    fun h hh hh' => common_plane_prob ℙ hh hh' (fun q hq => by
      rcases mem_rowsJ.mp hq with ⟨j, ⟨hj,hj'⟩, hq'⟩ | hq'
      · exact (rowArcs_spec hJ.toAdm hj hj'.le hq').2.1
      · exact (lastArcs_spec hJ hq').2)
      (CRect_compact _ _ _ _) (im_period hL hJ.one_le le_rfl hK0) p' g4 e r hν hμ (Rect_open _ _ _ _)
      (CRect_sub (g2.trans (t1.trans_le (min_le_right _ _)))) hreg hgap
  exact ⟨τ, ς, k', p', e.r * δ, g1, mul_pos (by exact_mod_cast e.r_pos) d2, hς, g5, fun h hh hh' =>
    (H h hh hh').countJ ℙ hh hh' hF hJ hK0 (fun a => (hς a).2) (g6.mono fun a h1 j hj => h1 _ (m1 j hj))
      (g6.mono fun a h1 b' _ => h1 _ (m2 b')) g3 (g7.mono fun a h1 j hj => h1 _ (m1 j hj))
      (g7.mono fun a h1 b' _ => h1 _ (m2 b'))⟩

end FromEst
#print axioms AF.local_irrational_unif
#print axioms AF.local_rational_unif
end XXZ.AnnalsGibbs.TBA.Trunc.AF

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.AF
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed Prescribed)
open Gibbs.Bond (pressure)
open Raw (likely)
open Trunc (ZeroList Contours LocalO LocalT arcShifts rowsN rowsJ typesJ psiP psiJ lastTy rowTau mul)
open Har (Rect)

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν α x₁ x₂ : ℝ}

variable [∀ L, Nonempty (Sector L (m L))] (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)

set_option quotPrecheck false
local notation "𝐅[" i "]" => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) (Sigma.fst i) (f (Sigma.fst i) (Sigma.snd i))
local notation "𝐡[" i "]" => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (Sigma.fst i)
local notation "𝐐[" i "]" => Qplane (r (Sigma.fst i) (Sigma.snd i))
local notation "ℙ" => gibbs per (π*α) a g V b

include h0 h1 hm hν hν' hn hz hr h12 hx

/-- **The common contours near a compact interval at an irrational angle**, for all rows j ≤ N of the table: there are τ, γ > 0
and the zeros p' of the functions 1 + Ψ_j such that for every h_L → ∞, h_L = o(L), the estimates `Trunc.LocalO` hold on the
common contours of both scales in {x₁-τ ≤ Re w ≤ x₂+τ, |Im w| ≤ τ}, with probability tending to one (`Trunc.Contours`). -/
theorem contours_irrational (hi : Irrational α) (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) (N : ℕ) :
    ∃ (τ : ℝ) (k' : (Σ L, Sector L (m L)) → ℕ) (p' : ∀ i, Fin (k' i) → ℂ) (γ : ℝ), 0 < τ ∧ 0 < γ ∧
      ZeroList ℙ (Finset.Icc 1 N) (fun j i => psiP 𝐡[i] 𝐅[i] α j) (Rect x₁ x₂ 0 (2*τ)) p' ∧
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ (k : (Σ L, Sector L (m L)) → ℕ) (p₀ : ∀ i, Fin (k i) → ℂ),
          (∀ i n, ∃ σ ∈ arcShifts (π*α) (rowsN α N), 𝐐[i] (p₀ i n + σ) = 0) ∧
          (∀ i, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ i) u : ℕ∞) =
            ∑ σ ∈ arcShifts (π*α) (rowsN α N), analyticOrderAt (fun w => 𝐐[i] (w + σ)) u) ∧
          Contours (likely ℙ) (fun i => i.1) (fun i => h i.1) (fun i => Sum.elim (p₀ i) (p' i)) (CRect x₁ x₂ 0 τ) γ
            fun i ε η w => ∀ j ∈ Icc 1 N, LocalO 𝐡[i] 𝐐[i] 𝐅[i] (π*α) (row α j).u (row α j).v ε η (w + rowTau α j) :=
  Trunc.AF.local_irrational_unif (b := b) ℙ h0 h1 hi (Rows.field_nonpos hν hν' hz) _ (ends_unit per a g) r
    (conj_plane hF hr) (num hn _ _) (hol_plane hF hr)
    (fun _ hj => sec_plane hF h0 h1 hm hν (by linarith) hn hz hj (by rw [(len_eq_top_iff h0 h1).2 hi]; exact le_top))
    (fun f ε hε => by rw [cylE_eq (inf_of_irrational h0 h1 hi)]; exact Original.prob_irrational hF hr h0 h1 hi hm hν hν' hn hz f hε)
    h12 hx N

/-- **The common contours near a compact interval for all types at a rational angle** α = p/s ∈ (0,1/2], p and s coprime: the
statement of `contours_irrational` for the ordinary rows j < J and for both types of the last pair at the same time, for the
prescribed bases; ς = ω_* is the sign in Q(w + 2sη) = ω_*Q(w). -/
theorem contours_rational {p s J : ℕ} (hps : p.Coprime s) (hα : α = p / s) (hJ : Complete α J)
    (hF : ∀ L, Prescribed per L (m L) p s (π*α) a g (V L) (f L) (q L)) :
    ∃ (τ : ℝ) (ς : (Σ L, Sector L (m L)) → ℂ) (k' : (Σ L, Sector L (m L)) → ℕ) (p' : ∀ i, Fin (k' i) → ℂ) (γ : ℝ),
      0 < τ ∧ 0 < γ ∧ (∀ i, ς i * ς i = 1 ∧
        ∀ w, 𝐐[i] (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) = ς i * 𝐐[i] w) ∧
      ZeroList ℙ (typesJ J) (fun n i => psiJ 𝐡[i] (ς i) 𝐅[i] α J n) (Rect x₁ x₂ 0 (2*τ)) p' ∧
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ (k : (Σ L, Sector L (m L)) → ℕ) (p₀ : ∀ i, Fin (k i) → ℂ),
          (∀ i n, ∃ σ ∈ arcShifts (π*α) (rowsJ α J), 𝐐[i] (p₀ i n + σ) = 0) ∧
          (∀ i, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ i) u : ℕ∞) =
            ∑ σ ∈ arcShifts (π*α) (rowsJ α J), analyticOrderAt (fun w => 𝐐[i] (w + σ)) u) ∧
          Contours (likely ℙ) (fun i => i.1) (fun i => h i.1) (fun i => Sum.elim (p₀ i) (p' i)) (CRect x₁ x₂ 0 τ) γ
            fun i ε η w =>
              (∀ j ∈ Ico 1 J, LocalO 𝐡[i] 𝐐[i] 𝐅[i] (π*α) (row α j).u (row α j).v ε η (w + rowTau α j)) ∧
              ∀ c, LocalT 𝐡[i] 𝐐[i] 𝐅[i] (π*α) (ς i) (lastTy α J c).2.1 (lastTy α J c).2.2 ε η (w + (lastTy α J c).1) := by
  have hF' := fixed_preset h0 h1 hF
  obtain ⟨τ, ς, k', p', γ, H⟩ := Trunc.AF.local_rational_unif (b := b) ℙ hJ (Rows.field_nonpos hν hν' hz) (ends per a g)
    (ends_unit per a g) r (conj_plane hF' hr) (num hn _ _) (hol_plane hF' hr) (fun j hj hj2 => sec_plane hF' h0 h1 hm hν
      (by linarith) hn hz hj ((by exact_mod_cast hj2 : (j:ℕ∞) ≤ J).trans hJ.isLen.eq_len.le))
    (fun f ε hε => by rw [cylE_eq hJ.isLen]; exact Original.prob_rational hps hα h0 h1 hJ hF hr hm hν hν' hn hz f hε) h12 hx
  exact ⟨τ, ς, k', p', γ, H⟩

#print axioms AF.contours_irrational
#print axioms AF.contours_rational
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.AF
end
