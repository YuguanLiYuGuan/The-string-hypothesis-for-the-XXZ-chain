import XXZ.PhaseFourDetGramHeight
import XXZ.PhaseFourMinorRate

/-! Step70_det (8) for a fixed window. The contribution from the
unselected roots is uniformly bounded by a constant times n b.
Neither the endpoint bound B nor the rank bound enters this constant. -/
noncomputable section
open Matrix Filter Real Finset
open scoped Topology
namespace XXZ.Step70.Volume
open Step68.Shift
variable {n q b p a : ℕ} {C B : ℝ}

/-- Step70_det (13). The analytic input is isolated from the matrix
calculation so that it can use Mathlib's Landau inequality separately. -/
def MultiplicationEstimate : Prop :=
  ∀ {d : ℕ} (x : Fin d → ℂ) (h : ℕ),
  let t := log (columns (multiply d h (monicProduct x))) - h*omittedSum x
  0 ≤ t ∧ t ≤ h*d*log 2

open scoped ComplexOrder in
theorem left_positive {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J ℂ} {S : Matrix J I ℂ} (h : S*A=1) :
    columns A ≠ 0 := by
  apply (Real.sqrt_pos.mpr (norm_pos_iff.mpr ?_)).ne'
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  have hz : (Aᴴ*A) *ᵥ (x-y)=0 := by rw [Matrix.mulVec_sub,he,sub_self]
  have hh := (Matrix.conjTranspose_mul_self_mulVec_eq_zero _ _).mp hz
  have hf : (S*A) *ᵥ (x-y)=0 := by rw [←mulVec_mulVec,hh,mulVec_zero]
  rwa [h,one_mulVec,sub_eq_zero] at hf

theorem Conditions.positive {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {x : J → ℝ} {M : Matrix I I ℂ}
    {A : Matrix I J ℂ} {D : Matrix J I ℂ}
    (h : Conditions n b C B x M A D) : columns A ≠ 0 ∧ rows D ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,S,T,_,_,_,_,_,_,_,hs,ht,_⟩ := h
  have hd : Tᴴ*Dᴴ=1 := by rw [←conjTranspose_mul,ht,conjTranspose_one]
  refine ⟨left_positive hs,?_⟩
  simpa only [columns,conjTranspose_conjTranspose,rows] using left_positive hd

def heightCost (C : ℝ) := 5*log 2+4*log 10+4*C

namespace Window
variable (w : Window n q b p a)

def Geometry (C B : ℝ) : Prop :=
  w.Equations ∧ Function.Injective w.root ∧ center w.η w.v ≠ 0 ∧
  w.η.re=0 ∧ Complex.sinh w.η ≠ 0 ∧ omittedSum w.root ≤ C*n ∧
  ∃ l M, 0 < l ∧ 0 ≤ M ∧ (∀ i, l ≤ (w.v i).re) ∧ (∀ i, (w.v i).re ≤ M) ∧
    remainderCost w.η l M ≤ B

theorem finite (hM : MultiplicationEstimate) (h : w.Geometry C B) (hB : 0 ≤ B)
    (hu : columns w.sourceMatrix ≠ 0) (hv : rows w.targetMatrix ≠ 0) (J : ℝ) :
    |log J - w.mainTerm| ≤ |log J + log (columns w.sourceMatrix) +
      log (rows w.targetMatrix)| + B*n + heightCost C*n*b := by
  obtain ⟨he,hr,hc,hη,hs,hH,l,M,hl,hm,h₀,h₁,hb⟩ := h
  have hq : (q:ℝ) ≤ n := by exact_mod_cast (show q ≤ n by have := w.count;omega)
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h₃ : 0 ≤ log 10 := log_nonneg (by norm_num)
  have hR : w.remainder ≤ B*n := by
    rw [mul_comm B]
    apply (w.strip_bound hl hm hη hs h₀ h₁).2.2.2.trans
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans
      (mul_le_mul_of_nonneg_right hq hB)
  have hA : 0 ≤ log w.inputVolume-q*omittedSum w.r ∧
      log w.inputVolume-q*omittedSum w.r ≤ q*b*log 2 := hM w.r q
  have hY := w.shifted_height hη (fun i => hl.le.trans (h₀ i))
  have hW : omittedSum w.yvals ≤ 2*(n*log 10+C*n) := by
    apply hY.trans
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hq h₃) hH) (by positivity)
  have hB' : 0 ≤ log w.outputVolume ∧
      log w.outputVolume ≤ 2*b*(2*(n*log 10+C*n)) + 2*b*(2*q)*log 2 := by
    have ht := hM w.yvals (2*b)
    change 0 ≤ log w.outputVolume - _ ∧ log w.outputVolume - _ ≤ _ at ht
    push_cast at ht
    have h₄ := height_nonneg w.yvals
    constructor
    · linarith only [ht.1,show 0 ≤ 2*b*omittedSum w.yvals by positivity]
    · linarith only [ht.2,mul_le_mul_of_nonneg_left hW (show (0:ℝ) ≤ 2*b by positivity)]
  apply (w.estimate he hr hc hu hv (J:=J) le_rfl hA hB').trans
  unfold heightCost
  linarith only [hR,mul_le_mul_of_nonneg_right hq (show 0 ≤ b*log 2 by positivity)]

end Window

theorem determinant_rate (hM : MultiplicationEstimate)
    {n q b p a : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (u : ∀ i, Window (n i) (q i) (b i) (p i) (a i)) (hC : 2 ≤ C) (hB : C ≤ B)
    {x : ∀ i, Fin (2*q i) → ℝ}
    {J : ∀ i, Matrix (Fin (n i+n i)) (Fin (n i+n i)) ℂ}
    (hc : ∀ᶠ i in atTop, Conditions (n i) (b i) C B (x i) (J i)
      (u i).sourceMatrix (u i).targetMatrix)
    (hg : ∀ᶠ i in atTop, (u i).Geometry C B)
    {β A : ℝ} (hb : Tendsto (fun i => (b i:ℝ) / n i) atTop (𝓝 β))
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ D : Finset (Fin (2*q i)), D.card ≤ 2*b i →
      (∑ j ∈ D, x i j)/n i ≤ A + ε)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, |log ‖(J i).det‖ - (u i).mainTerm|/(n i:ℝ)^2 ≤
      (24*C+heightCost C)*β + 12*C*A + δ := by
  have hr : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h₂ := rate hn hC hB hc hb ha (show 0 < δ/2 by positivity)
  have ht : Tendsto (fun i => B / n i + heightCost C*((b i:ℝ)/n i)) atTop
      (𝓝 (heightCost C*β)) := by
    simpa only [zero_add] using (tendsto_const_nhds.div_atTop hr (a:=B)).add
      (hb.const_mul (heightCost C))
  filter_upwards [hc,hg,h₂,hr.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds (show heightCost C*β < heightCost C*β+δ/2 by linarith))]
    with i hi hi' he hn' hw
  obtain ⟨hu,hv⟩ := hi.positive
  have h := (u i).finite hM hi' (by linarith) hu hv ‖(J i).det‖
  apply (div_le_div_of_nonneg_right h (sq_nonneg _)).trans
  have hy : (B*n i + heightCost C*n i*b i)/(n i:ℝ)^2 =
      B/n i+heightCost C*((b i:ℝ)/n i) := by field_simp
  rw [add_assoc,add_div,hy]
  linarith only [he,hw]

end XXZ.Step70.Volume
