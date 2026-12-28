import XXZ.PhaseFourSiteStripFinite

/-! Appendix A.1. Take the maximum over spin words before each pass.
Only the diagonal entry of a gate grows with the radius. -/
noncomputable section
open Complex Finset Matrix
namespace XXZ.Paper93B.HQ
open Bethe Step33 Step37 Step61.Site.Fusion Step61.Site.Fusion.Spin

variable {I : Type} [DecidableEq I] {M n : ℕ} {η u : ℂ} {B D K : ℝ}

theorem one_pass (hi : η.re = 0) (hd : 0 ≤ D)
    (hu : ∀ j : ℕ, ‖sinh (u + j*η)‖ ≤ D)
    {f : Aux I} (hf : Control M f B) (hb : 0 ≤ B) (a : List I) :
    Control M (pass M η (fun _ => u) a f) ((D+1)^a.length*B) := by
  induction a with
  | nil => simpa [Step61.Site.Fusion.pass] using hf
  | cons i a ih =>
    rw [Step61.Site.Fusion.pass,List.length_cons,pow_succ',mul_assoc]
    let b := (D+1)^a.length*B
    have hp : 0 ≤ b := by unfold b; positivity
    have onD (j : ℕ) (x : ℂ) (hx : ‖x‖ ≤ b) : ‖sinh (u+j*η)*x‖ ≤ D*b := by
      rw [norm_mul]
      exact mul_le_mul (hu _) hx (norm_nonneg _) hd
    have offD (j : ℕ) (x : ℂ) (hx : ‖x‖ ≤ b) : ‖sinh (j*η)*x‖ ≤ b := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pure_sinh_le (by simp [hi]))).trans hx
    intro l hl y
    rw [Step61.Site.Fusion.gate,add_mul,one_mul]
    split
    · refine (norm_add_le _ _).trans (add_le_add (onD _ _ (ih _ hl y)) ?_)
      split
      · exact offD _ _ (ih _ (by omega) _)
      rw [norm_zero]
      exact hp
    refine (norm_add_le _ _).trans (add_le_add (onD _ _ (ih _ hl y)) ?_)
    split
    · exact offD _ _ (ih _ (by omega) _)
    rw [norm_zero]
    exact hp

theorem trace_control (hi : η.re = 0) (hd : 0 ≤ D)
    (hu : ∀ j : ℕ, ‖sinh (u + j*η)‖ ≤ D)
    (hr : Ratios (cshift η u) M K)
    {w : SpinAmplitudes I} (hw : ∀ x, ‖w x‖ ≤ B) (hb : 0 ≤ B) (a : List I)
    (x : I → Bool) :
    ‖traced M η u 0 a w x‖ ≤ (M+1:ℝ)*((D+1)^a.length*
      (K^(2+a.length)*((D+1)^a.length*B))) := by
  have hK := zero_le_one.trans hr.pos
  rw [traced]
  refine (norm_sum_le _ _).trans ?_
  have he (b : ℝ) : (M+1:ℝ)*b = ∑ _k ∈ range (M+1), b := by simp
  rw [he]
  apply sum_le_sum
  intro k hk
  have hl := Nat.le_of_lt_succ (mem_range.mp hk)
  have hc : Control M (slot k w) B := by
    intro l _ y
    by_cases e : l=k
    · simpa only [slot,ite_eq_left e] using hw y
    simp [slot,e,hb]
  have hs : Supported M k 0 (slot k w) := by
    intro l _ y hy
    by_cases e : l=k
    · simp [e]
    simp [slot,e] at hy
  let g := pass M η (fun _ => u) a.reverse (slot k w)
  have hg : Control M g ((D+1)^a.length*B) := by
    simpa only [List.length_reverse] using one_pass hi hd hu hc hb a.reverse
  have ht : Supported M k a.length g := by
    simpa only [List.length_reverse] using pass_support hs η (fun _ => u) a.reverse
  have hm : Control M (rightD (cshift η u) M k • diagAux (leftD (cshift η u) M) g)
      (K^(2+a.length)*((D+1)^a.length*B)) := by
    intro l h y
    simp only [Pi.smul_apply,smul_eq_mul,diagAux]
    rw [←mul_assoc]
    rw [mul_comm (rightD _ _ _),norm_mul]
    by_cases e : g l y = 0
    · rw [e,norm_zero,mul_zero]
      positivity
    exact mul_le_mul (hr.product hl h (ht l h y e).2 (ht l h y e).1)
      (hg l h y) (norm_nonneg _) (by positivity)
  have hf := one_pass hi hd hu hm (by positivity) a k hl x
  rw [pass_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul] at hf
  simpa only [Step61.Site.Fusion.Spin.row,g,Pi.zero_apply,sub_zero,add_zero] using hf

theorem aux_action (hi : η.re = 0) (hd : 0 ≤ D)
    (hu : ∀ j : ℕ, ‖sinh (u + j*η)‖ ≤ D)
    (hr : Ratios (cshift η u) M K) (v : Word n → ℂ) (s : Word n) :
    ‖(auxTrace M η u (0:FcSite n) *ᵥ v) s‖ ≤ (M+1:ℝ)*((D+1)^(2*n)*
      (K^(2+2*n)*((D+1)^(2*n)*‖v‖))) := by
  let w : SpinAmplitudes (Fin (2*n)) := ∑ t : Word n, v t • basisAmplitude t
  have hw (x) : ‖w x‖ ≤ ‖v‖ := by
    by_cases h : ∃ t : Word n, x=sectorBits t
    · obtain ⟨t,rfl⟩ := h
      simpa [w,Finset.sum_apply,sectorBasis_entry,Matrix.one_apply] using norm_le_pi_norm v t
    push Not at h
    simp [w,Finset.sum_apply,basisAmplitude,h]
  have hh := trace_control hi hd hu hr hw (norm_nonneg v) (Step61.Site.Fusion.order (2*n)) (sectorBits s)
  rw [show (Step61.Site.Fusion.order (2*n)).length=2*n by simp [Step61.Site.Fusion.order]] at hh
  rw [Step61.Site.Fusion.Spin.sector]
  let F := traceMap M η u (0:FcSite n) (Step61.Site.Fusion.order (2*n))
  have he : (sectorPart n F *ᵥ v) s = F w (sectorBits s) := by
    simp only [w,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.mulVec,dotProduct,sectorPart]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact hh

end XXZ.Paper93B.HQ
