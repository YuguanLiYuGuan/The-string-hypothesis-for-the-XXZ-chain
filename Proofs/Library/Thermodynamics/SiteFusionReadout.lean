import XXZ.PhaseFourSiteFusionCircle

/-! Step65_station §1.2, recovering entries without any evaluation
inverse. The highest Y coefficient in the two products is Q(V)
and −T(V), respectively. -/
noncomputable section
open Complex Polynomial Finset Matrix
namespace XXZ.Step61.Site.Fusion
open Step33 Step37 Step37.FcWronskian

variable {n : ℕ}

def entry (k : ℕ) (b : ℂ) (B : Fin k → FcMat n) (s t : Word n) : ℂ[X] :=
  input k ((b • 1 : FcMat n) s t) (fun j => B j s t)

theorem entry_eval (k : ℕ) (b : ℂ) (B : Fin k → FcMat n) (s t : Word n) (y : ℂ) :
    (entry k b B s t).eval y = evaluate n k b B y s t := by
  induction k with
  | zero => simp only [entry,input,eval_C,evaluate]
  | succ k ih =>
    rw [entry,input,eval_add,eval_C,eval_mul,eval_X,evaluate,Matrix.add_apply]
    conv_rhs => rw [Matrix.smul_apply,smul_eq_mul,←ih]
    rfl

theorem entry_degree (k : ℕ) (b : ℂ) (B : Fin k → FcMat n) (s t : Word n) :
    (entry k b B s t).natDegree ≤ k :=
  natDegree_le_iff_coeff_eq_zero.mpr (input_high _ _ _)

def times (b : ℂ) (B : Fin n → FcMat n) (A : FcMat n) (s t : Word n) : ℂ[X] :=
  ∑ j, entry n b B s j * C (A j t)

theorem times_eval (b : ℂ) (B : Fin n → FcMat n) (A : FcMat n) (s t : Word n) (y : ℂ) :
    (times b B A s t).eval y = (evaluate n n b B y * A) s t := by
  simp only [times,eval_finsetSum,eval_mul,eval_C,entry_eval,Matrix.mul_apply]

theorem times_degree (b : ℂ) (B : Fin n → FcMat n) (A : FcMat n) (s t : Word n) :
    (times b B A s t).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp only [times,finsetSum_coeff,coeff_mul_C,entry,input_high n _ _ k hk,zero_mul,sum_const_zero]

theorem times_top (b : ℂ) (B : Fin n → FcMat n) (A : FcMat n) (s t : Word n) :
    (times b B A s t).coeff n = b * A s t := by
  simp only [times,finsetSum_coeff,coeff_mul_C,entry,input_top]
  change ((b • (1 : FcMat n)) * A) s t = _
  rw [Matrix.smul_mul,Matrix.one_mul,Matrix.smul_apply,smul_eq_mul]

variable (P : Formula n) (η u : ℂ) (θ : FcSite n) (s t : Word n)

def pairA : ℂ[X] := times 1 (recovered P (η,θ) ∘ Sum.inl) (Qmat P u 0 η θ) s t
def pairB : ℂ[X] :=
  times 0 (recovered P (η,θ) ∘ Sum.inr) (Qmat P u 0 η θ) s t -
  times 1 (recovered P (η,θ) ∘ Sum.inl) (Tmat P u 0 η θ) s t

theorem pairA_top : (pairA P η u θ s t).coeff n = Qmat P u 0 η θ s t := by
  rw [pairA,times_top,one_mul]

theorem pairB_top : (pairB P η u θ s t).coeff n = -Tmat P u 0 η θ s t := by
  rw [pairB,coeff_sub,times_top,times_top,zero_mul,one_mul,zero_sub]

theorem pair_eval (j : ℕ) :
    total η u j * (pairA P η u θ s t).eval (xi η u j) +
      (pairB P η u θ s t).eval (xi η u j) = products P u j η θ s t := by
  rw [pairA,pairB,eval_sub,times_eval,times_eval,times_eval,products,Matrix.smul_mul,
    Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,←add_sub_assoc]
  rfl

end XXZ.Step61.Site.Fusion

end

/-! Step65_fusion §§1–2. For pure imaginary anisotropy only, a
finite Fourier estimate also controls the second polynomial on the
original contour. The separation cost occurs just once. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step61.Site.Fusion
open Step33 Step37 Step37.FcWronskian XXZ.Step61.Site.Fusion.Fourier

variable {n : ℕ} {P : Formula n} {η u : ℂ} {θ : FcSite n} {δ : ℝ}

def Measured (P : Formula n) (η : ℂ) (θ : FcSite n) :=
  ∀ u : ℂ, ‖exp u‖ = 4 → ∀ j : ℕ, 2 ≤ j → ∀ s t,
    ‖products P u j η θ s t‖ ≤ j * ‖sinh η‖ * Real.exp (81*n)

theorem Measured.fixed (hm : Measured P η θ) (hg : Grid n δ (rotation η))
    (hi : η.re = 0) (hs : sinh η ≠ 0) (hu : ‖exp u‖ = 4) (s t : Word n) :
    Data n η u δ (Real.exp (81*n)) (pairA P η u θ s t) (pairB P η u θ s t) := by
  refine ⟨hg,hi,hu,norm_pos_iff.mpr hs,Real.exp_pos _,times_degree _ _ _ _ _,
    (natDegree_sub_le _ _).trans (max_le (times_degree _ _ _ _ _) (times_degree _ _ _ _ _)),?_⟩
  intro j hj
  rw [pair_eval]
  exact hm u hu j hj s t

theorem Measured.values (hm : Measured P η θ) (hg : Grid n δ (rotation η))
    (hi : η.re = 0) (hs : sinh η ≠ 0) (hl : δ ≤ 1)
    (hu : ‖exp u‖ = 4) (s t : Word n) :
    ‖Qmat P u 0 η θ s t‖ ≤ 1000*(n+1:ℝ)^3*Real.exp (81*n)/δ ∧
    ‖Tmat P u 0 η θ s t‖ ≤ 1000*(n+1:ℝ)^3*Real.exp (81*n)/δ := by
  obtain ⟨N,hN,hN'⟩ := samples n hg.gap hl
  have h := hm.fixed hg hi hs hu s t
  have hA := (h.first hN).1 n
  have hB := (h.second hN hN').1 n
  rw [pairA_top] at hA
  rw [pairB_top,norm_neg] at hB
  constructor
  · apply hA.trans
    rw [le_div_iff₀ hg.gap]
    apply (mul_le_of_le_one_right (by positivity) hl).trans
    have hx : (n+1:ℝ) ≤ (n+1:ℝ)^3 := le_self_pow₀ (by simp) (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hx (Real.exp_pos (81*n)).le,
      show 0 ≤ (n+1:ℝ)*Real.exp (81*n) by positivity]
  exact hB.trans_eq (by ring)

theorem read_entry (hg : Grid n δ (rotation η)) (hi : η.re = 0) (hl : δ ≤ 1)
    (b : ℂ) (B : Fin n → FcMat n) (s t : Word n)
    (he : ∀ u : ℂ, ‖exp u‖ = 4 →
      ‖evaluate n n b B (xi η u 0) s t‖ ≤ 1000*(n+1:ℝ)^3*Real.exp (81*n)/δ)
    (k : Fin n) :
    ‖B k s t‖ ≤ 4000*(n+1:ℝ)^4*Real.exp (81*n)/δ := by
  obtain ⟨N,hN,_⟩ := samples n hg.gap hl
  let u : ℂ := log 4
  have hu : ‖exp u‖ = 4 := by rw [show u = log 4 from rfl,exp_log (by norm_num),norm_ofNat]
  have hf := hg.control (start_abs hi hu) (entry_degree n b B s t) hN (i:=0)
    (B:=1000*(n+1:ℝ)^3*Real.exp (81*n)/δ)
  have hp := hf (fun m _ => by
    rw [Nat.zero_add,←xi_circle,entry_eval]
    have hξ : xi η u m = xi η (shift η u m) 0 := by rw [xi,xi,shift_zero]
    rw [hξ]
    exact he _ (pure_center hi hu m))
  have hc := hp.1 k.val
  rw [entry,input_low] at hc
  exact hc.trans_eq (by ring)

theorem absorb (hn : 0 < n) : 4000*(n+1:ℝ)^4*Real.exp (81*n) ≤ Real.exp (200*n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 4000 ≤ Real.exp (12:ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 12
    rw [←Real.exp_nat_mul] at h
    norm_num at h
    linarith
  calc
    _ ≤ Real.exp 12 * (Real.exp n)^4 * Real.exp (81*n) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hc
        (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _) (by positivity)
        (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith

theorem Measured.coefficients (hm : Measured P η θ) (hn : 0 < n)
    (hi : η.re = 0) (hs : sinh η ≠ 0) (hd : 0 < δ) (hl : δ ≤ 1)
    (hp : ∀ j : ℕ, 1 ≤ j → j ≤ n → δ ≤ ‖sinh (j*η)‖)
    (j : Index n) (s t : Word n) :
    ‖recovered P (η,θ) j s t‖ ≤ Real.exp (200*n)/δ := by
  have hg := rotation_grid hi hd hp
  have he := fun u hu => hm.values hg hi hs hl (u:=u) hu s t
  apply le_trans _ (div_le_div_of_nonneg_right (absorb hn) hd.le)
  rcases j with j|j
  · exact read_entry hg hi hl 1 (recovered P (η,θ) ∘ Sum.inl) s t (fun u hu => (he u hu).1) j
  exact read_entry hg hi hl 0 (recovered P (η,θ) ∘ Sum.inr) s t (fun u hu => (he u hu).2) j

end XXZ.Step61.Site.Fusion

end

