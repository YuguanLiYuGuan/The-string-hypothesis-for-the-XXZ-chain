import XXZ.PhaseFourSiteBaxter
import XXZ.PhaseThreeSaturatedActual
import XXZ.PhaseThreeOrbitRoots

/-! The analytic saturated frame, now read along X = 2 cosh η.
The same basis also measures the physical transfer derivatives in X. -/
noncomputable section
open Polynomial Matrix Complex Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 Step60.Fusion Step60.Direct Step60.Free Arithmetic.Axis
  Fixed Fixed.Comparison

variable {n d m : ℕ} {x : ℝ} {U : Mat n} {H : ℂ → Sq n ℂ}

def center (d m : ℕ) : ℝ := 2 * Real.cos (angle d m).im

theorem center_eq (d m : ℕ) : (center d m : ℂ) = 2*cosh (angle d m) := by
  have hh : ((angle d m).im : ℂ) * I = angle d m := by
    simpa only [angle_re,ofReal_zero,zero_add] using (angle d m).re_add_im
  rw [center,ofReal_mul,ofReal_ofNat,ofReal_cos,←cosh_mul_I,hh]

def along (H : ℂ → Sq n ℂ) (z : ℂ) := H (2*cosh z)
def column (H : ℂ → Sq n ℂ) (i : Word n) (z : ℂ) (j : Word n) := along H z j i

structure PhysicalFrame (x : ℝ) (U : Mat n) (H : ℂ → Sq n ℂ) : Prop where
  ortho : Uᵀ*U = 1
  saturated : SaturatedFrame x U
  at_center : H (x:ℂ) = toComplex U
  analytic : Entry H (x:ℂ)
  action : ∀ᶠ z in 𝓝 (x:ℂ), IsUnit (H z).det ∧ ∀ P ∈ order n,
    RealPoint.value P z * H z = H z *
      diagonal (RealPoint.eigen (toComplex U) H (RealPoint.value P) z)
  slopes : ∃ b c : ℕ → Word n → ℝ, (∀ j i,
    RealPoint.eigen (toComplex U) H (RealPoint.value (transferCoeff n j)) (x:ℂ) i = b j i ∧
    HasDerivAt (fun z => RealPoint.eigen (toComplex U) H (RealPoint.value (transferCoeff n j)) z i)
      (c j i : ℂ) (x:ℂ)) ∧
    (∀ j, opCoeff n x j * U = U * diagonal (b j)) ∧
    ∀ j i k, b j i = b j k → (Uᵀ * opSlope n x j * U) i k = diagonal (c j) i k

theorem frame_exists (n : ℕ) (x : ℝ) :
    ∃ (U : Mat n) (H : ℂ → Sq n ℂ), PhysicalFrame x U H := by
  obtain ⟨U,H,b,c,hu,hs,h0,ha,he,_,hb,hc,hd⟩ := RealPoint.branches n x
  exact ⟨U,H,hu,hs,h0,ha,he,b,c,hb,hc,hd⟩

theorem frame_action {z : ℂ} {W : Sq n ℂ} (h : ∀ P ∈ order n,
    ∃ e, RealPoint.value P z * W = W * diagonal e) (i : Word n) :
    ∀ M ∈ fcAlgebra n z, ∃ a : ℂ, M *ᵥ (fun j => W j i) = a • (fun j => W j i) := by
  intro M hM
  unfold fcAlgebra at hM
  induction hM using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨k,rfl⟩ := hA
    obtain ⟨e,he⟩ := h _ (transferCoeff_mem_order _ k)
    refine ⟨e i,?_⟩
    funext j
    have he' := congrArg (fun B : Sq n ℂ => B j i) he
    rw [mul_diagonal] at he'
    exact he'.trans (mul_comm _ _)
  | algebraMap c =>
    exact ⟨c,by rw [Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec]⟩
  | add A B _ _ h₁ h₂ =>
    obtain ⟨p,hp⟩ := h₁
    obtain ⟨q,hq⟩ := h₂
    exact ⟨p+q,by rw [add_mulVec,hp,hq,add_smul]⟩
  | mul A B _ _ h₁ h₂ =>
    obtain ⟨p,hp⟩ := h₁
    obtain ⟨q,hq⟩ := h₂
    exact ⟨q*p,by rw [←mulVec_mulVec,hq,mulVec_smul,hp,mul_smul]⟩

theorem PhysicalFrame.regular (h : PhysicalFrame (center d m) U H) :
    Entry (along H) (angle d m) := by
  have ht : AnalyticAt ℂ (fun z => 2*cosh z) (angle d m) := by fun_prop
  have hh := h.analytic
  rw [center_eq] at hh
  exact fun i j => (hh i j).comp (f:=fun z => 2*cosh z) ht

theorem PhysicalFrame.unit (h : PhysicalFrame (center d m) U H) :
    ∀ᶠ z in 𝓝 (angle d m), IsUnit (along H z).det := by
  have ha := h.action
  rw [center_eq] at ha
  exact (show ContinuousAt (fun z => 2*cosh z) (angle d m) by fun_prop).eventually
    (ha.mono fun _ hh => hh.1)

theorem PhysicalFrame.line (h : PhysicalFrame (center d m) U H) (i : Word n) :
    Eigenline n (angle d m) (column H i) := by
  refine ⟨fun j => h.regular j i,?_,?_⟩
  · exact (linearIndependent_cols_of_det_ne_zero h.unit.self_of_nhds.ne_zero).ne_zero i
  have ha := h.action
  rw [center_eq] at ha
  have ht : ContinuousAt (fun z => 2*cosh z) (angle d m) := by fun_prop
  filter_upwards [ht.eventually ha] with z hz
  exact frame_action (W:=along H z) (fun P hp => ⟨_,hz.2 P hp⟩) i

end XXZ.Step61.Site

