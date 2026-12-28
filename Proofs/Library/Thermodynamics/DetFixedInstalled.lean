import XXZ.PhaseFourDetFixedSelected

noncomputable section
open Polynomial Matrix Finset Real
namespace XXZ.Step68.Selected
open Step68.Shift Step70.Volume
variable {n M q b p a : ℕ} {l L K H : ℝ} {w : Window M q b p a}

/-! Coordinate representation of the differential of E. Both copies
of Fin M in the domain and codomain are put in the standard order. -/
open Step65.Orbits.Nodes Step61.Limit

def array (D : ((Fin M ⊕ Fin M) → ℂ) →ₗ[ℂ] (Fin M ⊕ Fin M) → ℂ) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (LinearMap.toMatrix' D)

theorem array_det (D : ((Fin M ⊕ Fin M) → ℂ) →ₗ[ℂ] (Fin M ⊕ Fin M) → ℂ) :
    (array D).det=D.det := by rw [array,det_reindex_self,LinearMap.det_toMatrix']

theorem array_entry (hH : 0 ≤ H)
    {D : ((Fin M ⊕ Fin M) → ℂ) →ₗ[ℂ] (Fin M ⊕ Fin M) → ℂ}
    (hl : ∀ v, ‖D v‖ ≤ H*‖v‖) : Entry (array D) H := by
  intro i j
  rw [array,reindex_apply,submatrix_apply,LinearMap.toMatrix'_apply]
  refine (norm_le_pi_norm _ _).trans ((hl _).trans ?_)
  apply mul_le_of_le_one_right hH
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro k
  by_cases h : k=finSumFinEquiv.symm j <;> simp [h]

theorem of_bijective (hH : 0 ≤ H)
    {D : ((Fin M ⊕ Fin M) → ℂ) →ₗ[ℂ] (Fin M ⊕ Fin M) → ℂ}
    (hb : Function.Bijective D) (hl : ∀ v, ‖D v‖ ≤ H*‖v‖)
    (hr : ∀ v, ‖v‖ ≤ H*‖D v‖) : InverseBound (array D) H := by
  let e := LinearEquiv.ofBijective D hb
  let E := e.symm.toLinearMap
  have he (v) : D (E v)=v := e.apply_symm_apply _
  have hu : D.comp E=LinearMap.id := LinearMap.ext he
  have h₁ : LinearMap.toMatrix' D * LinearMap.toMatrix' E=1 := by
    rw [←LinearMap.toMatrix'_comp,hu,LinearMap.toMatrix'_id]
  have h₂ : ∀ v, ‖E v‖ ≤ H*‖v‖ := fun v => by simpa only [he] using hr (E v)
  refine ⟨array_entry hH hl,array E,?_,array_entry hH h₂⟩
  let e' := Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m:=M) (n:=M))
  change e' _ * e' _ = _
  rw [←map_mul,h₁,map_one]

def mat (f : Frame) : Matrix (Fin (f.M₀+f.M₀)) (Fin (f.M₀+f.M₀)) ℂ :=
  array (M:=f.M₀) f.dResidual.toLinearMap

theorem mat_bound (f : Frame) (hH : 0 ≤ H) (hl : ‖f.dResidual‖ ≤ H)
    (hr : ∀ v, ‖v‖ ≤ H*‖f.dResidual v‖) : InverseBound (mat f) H := by
  refine of_bijective hH f.residual_bijective (fun v => ?_) hr
  exact (f.dResidual.le_opNorm v).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

theorem InverseBound.det_ne {J : Matrix (Fin (M+M)) (Fin (M+M)) ℂ}
    (h : InverseBound J H) : J.det≠0 := by
  obtain ⟨_,I,hi,_⟩ := h
  have he : J.det * I.det = 1 := by rw [←Matrix.det_mul,hi,det_one]
  exact left_ne_zero_of_mul (he.trans_ne one_ne_zero)

theorem main_empty (hM : M=0) : mainTerm w n=0 := by
  have hc := w.count
  have he := Fintype.card_congr w.pairs
  simp only [Fintype.card_sum,Fintype.card_fin] at he
  have hq : q=0 := by omega
  have hp : p=0 := by omega
  subst p q
  simp [mainTerm,center,Window.vd,Window.pairFactor,Matrix.det_isEmpty]

theorem Data.all_determinant (r : Data w n l L K)
    {J : Matrix (Fin (M+M)) (Fin (M+M)) ℂ} (hj : InverseBound J (K^n))
    (ha : Correction K (output w n * J * w.sourceMatrix)) :
    |log ‖J.det‖-mainTerm w n| ≤
      20*n*log K+3510*n*(log K)^3+4691*n*b*log K := by
  rcases Nat.eq_zero_or_pos M with hM|hM
  · have hh := log_nonneg r.strip.one
    rw [main_empty hM]
    have : IsEmpty (Fin (M+M)) := by rw [hM,Nat.zero_add];infer_instance
    rw [det_isEmpty,norm_one,log_one,sub_zero,abs_zero]
    positivity
  exact r.determinant hM hj ha

end XXZ.Step68.Selected

end

noncomputable section
open Polynomial Matrix Finset Real
namespace XXZ.Step68.Selected
open Step68.Shift Step70.Volume
variable {n M q b p a : ℕ} {l L K H : ℝ} {w : Window M q b p a}

open Step65.Orbits Step65.Orbits.Nodes Step61.Limit Step61.Orbit

/-! Separate the estimates that follow from the physical branch
from the remaining assumptions on the locations of selected roots. -/
structure Controlled (f : Frame) (K : ℝ) : Prop where
  large : 1 ≤ f.n
  card : 2*f.n ≤ K
  angle : ‖(Complex.sinh f.α)⁻¹‖ ≤ K
  factor : |log f.shape.factor| ≤ log K
  roots : ∀ a, f.R.IsRoot a → 1+‖a‖ ≤ K
  coeff : ∀ i, ‖f.residue.coeff i‖ ≤ K^f.n
  inverse : InverseBound (mat f) (K^f.n)

structure Placement (f : Frame) (w : Window f.M₀ q b p a) (l L K : ℝ) : Prop where
  angle : w.η=f.α
  first : f.R=w.Q₀*block w.v
  second : f.residue=w.T
  low : 0 < l
  lower_two : l ≤ 2
  high : 0 ≤ L
  lower : ∀ i, l ≤ (w.v i).re
  upper : ∀ i, (w.v i).re ≤ L
  size : 1 + 2*Real.exp (2*L) ≤ K
  away : 4/l ≤ K
  selected : ∀ i j, i≠j → K⁻¹ ≤ ‖w.root i-w.root j‖
  outside : ∀ i j, K⁻¹ ≤ ‖w.root i-w.r j‖
  far : ∀ i e j, K⁻¹ ≤ ‖z w.η (w.v i) e-w.r j‖
  pair : ∀ t, ∃ i j, i ≠ j ∧ w.γ t = 2*(w.v i+w.η-w.v j)
  adjacent : ∀ t, ‖w.γ t‖ ≤ 1

variable {f : Frame} {w : Window f.M₀ q b p a}

theorem Controlled.data (h : Controlled f K) (g : Placement f w l L K) :
    Data w f.n l L K := by
  have he := match_frame f g.angle g.first g.second
  refine ⟨⟨g.low,g.high,g.lower,g.upper,?_,?_,g.size,g.away⟩,
    g.lower_two,h.large,Nat.sub_le _ _,h.card,?_,g.second ▸ f.residue_degree,
    g.second ▸ h.coeff,?_,g.selected,g.outside,g.far,g.pair,g.adjacent,he.equations⟩
  · rw [g.angle];exact Step60.Fusion.angle_re _ _
  · rw [g.angle];exact h.angle
  · rw [g.angle];exact f.shape.angle_ne
  intro i
  apply h.roots
  rw [g.first,Polynomial.IsRoot,eval_mul]
  have hh : w.Q₀.eval (w.r i)=0 := product_root w.r i
  rw [hh,zero_mul]

theorem Controlled.lift (h : Controlled f K) {x : Point f.n}
    (hx : f.shape.Φ x=0) (he : f.shape.pr x=f.chosen) :
    (f.shape.dΦ x).toLinearMap.det ≠ 0 ∧
    |log ‖(f.shape.dΦ x).toLinearMap.det‖-log ‖(mat f).det‖| ≤ 2*f.n*log K := by
  have hj : (mat f).det=f.dResidual.toLinearMap.det := array_det (M:=f.M₀) _
  have hp := f.shape.factor_pos
  have hm : ‖(mat f).det‖ ≠ 0 := norm_ne_zero_iff.mpr h.inverse.det_ne
  rw [←norm_ne_zero_iff,f.actual_determinant hx he,←hj,
    log_mul (pow_ne_zero _ hp.ne') hm,log_pow,add_sub_cancel_right,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have hk : f.k ≤ f.n :=
    (Nat.le_mul_of_pos_right _ f.positive).trans f.base.bound
  exact ⟨mul_ne_zero (pow_ne_zero _ hp.ne') hm,mul_le_mul
    (by exact_mod_cast Nat.mul_le_mul_left 2 hk) h.factor (abs_nonneg _) (by positivity)⟩

def pullback (f : Frame) (w : Window f.M₀ q b p a) :=
  output w f.n * mat f * w.sourceMatrix

theorem Controlled.estimate (h : Controlled f K) (g : Placement f w l L K)
    (ha : Correction K (pullback f w)) {x : Point f.n}
    (hx : f.shape.Φ x=0) (he : f.shape.pr x=f.chosen) :
    (f.shape.dΦ x).toLinearMap.det ≠ 0 ∧
    |log ‖(f.shape.dΦ x).toLinearMap.det‖-mainTerm w f.n| ≤ errorBound f.n b K := by
  obtain ⟨hn,hl⟩ := h.lift hx he
  have hu := (h.data g).all_determinant h.inverse ha
  refine ⟨hn,(abs_sub_le _ (log ‖(mat f).det‖) _).trans ?_⟩
  unfold errorBound
  linarith only [hl,hu]

end XXZ.Step68.Selected
