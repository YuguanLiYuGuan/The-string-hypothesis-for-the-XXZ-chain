import XXZ.PhaseFourDetFixedFormula
import XXZ.PhaseFourDetFixedLog
import XXZ.PhaseFourDetGramMahler

noncomputable section
open Polynomial Matrix Finset Real
namespace XXZ.Step68.Selected
open Step68.Shift Step70.Volume
variable {n M q b p a : ℕ} {l L K H : ℝ} {w : Window M q b p a}

/-! Step68_jacobian §4. The degree M of R is independent of n, the
half length in Γ=y^(2n). Hence the shifts and source map have size M
and only the right-hand side uses n. -/
open Step37.FcWronskian Step61.Chart Step61.Auxiliary Step65.Orbits.Nodes
  Step65.Orbits.Rational

def c (w : Window M q b p a) (n : ℕ) (j : Fin (2*q)) :=
  ((X:ℂ[X])^(2*n)).eval (w.yvals j)

def output (w : Window M q b p a) (n : ℕ) : Matrix (Fin (2*q)) (Fin (M+M)) ℂ :=
  (target w.pairs w.γ (2*b) w.yvals (c w n)).submatrix (Equiv.refl _) w.vi

def back (w : Window M q b p a) (n : ℕ) : Matrix (Fin (M+M)) (Fin (2*q)) ℂ :=
  (restore w.pairs w.γ (2*b) w.yvals (c w n)).submatrix w.vi (Equiv.refl _)

def Equations (w : Window M q b p a) (n : ℕ) : Prop :=
  ∀ i e, ((X:ℂ[X])^(2*n)).eval (y w.η (w.v i) e) =
    -w.T.eval (Step68.Shift.base (w.v i))*U w.η w.v w.Q₀ i e

def mainTerm (w : Window M q b p a) (n : ℕ) :=
  2*n*log (center w.η w.v) - 2*log w.vd - log w.pairFactor

theorem Q_value (x : Step37.FcWronskian.Index M → ℂ) :
    Q M x=Step61.Chart.monic (x ∘ Sum.inl) := by
  refine (monic_take (Q_leading M x).1 (Q_leading M x).2).symm.trans ?_
  exact congrArg Step61.Chart.monic (funext (input_low M 1 (x ∘ Sum.inl)))

theorem T_value (x : Step37.FcWronskian.Index M → ℂ) :
    Step37.FcWronskian.T M x=Step65.Orbits.Nodes.lower (x ∘ Sum.inr) := by
  refine (lower_take (T_degree_lt M x)).symm.trans ?_
  exact congrArg Step65.Orbits.Nodes.lower (funext (input_low M 0 (x ∘ Sum.inr)))

theorem reduced (s : Shape) (x : Step37.FcWronskian.Index s.M → ℂ) (Γ : ℂ[X]) :
    basePoly s.M (s.EAt Γ x) =
      (Step60.Fusion.W s.η (Step37.FcWronskian.T s.M x) (Q s.M x)-Γ) %ₘ
        normPoly s.η (Q s.M x) := by
  have hp := norm_monic s.η (R:=Q s.M x) (M:=s.M)
    ⟨(Q_leading _ _).2,(Q_leading _ _).1⟩
  have hm := degree_modByMonic_lt
    (Step60.Fusion.W s.η (Step37.FcWronskian.T s.M x) (Q s.M x)-Γ) hp.2
  rw [degree_eq_natDegree hp.2.ne_zero,hp.1] at hm
  rw [T_value,Q_value] at hm ⊢
  exact base_trim hm

theorem evaluated (s : Shape) {w : Window s.M q b p a} (hη : w.η=s.η)
    (Γ : ℂ[X]) (x : Step37.FcWronskian.Index s.M → ℂ) (v : Fin q → ℂ) (hQ : Q s.M x=w.Q₀*block v)
    (i : Fin q) (e : Bool) :
    (basePoly s.M (s.EAt Γ x)).eval (y w.η (v i) e) =
      -(Step37.FcWronskian.T s.M x).eval (Step68.Shift.base (v i))*U w.η v w.Q₀ i e -
        Γ.eval (y w.η (v i) e) := by
  have hR : (Q s.M x).IsRoot (Step68.Shift.base (v i)) := by
    rw [hQ,Polynomial.IsRoot,eval_mul]
    have he : (block v).eval (Step68.Shift.base (v i))=0 := Step70.Volume.product_root (Step68.Shift.base ∘ v) i
    rw [he,mul_zero]
  have hp : (normPoly s.η (Q s.M x)).eval (y s.η (v i) e)=0 := Shift.prod_root _ _ _ hR
  have he : (Step60.Fusion.W s.η (Step37.FcWronskian.T s.M x) (Q s.M x)).eval (y s.η (v i) e)=
      -(Step37.FcWronskian.T s.M x).eval (Step68.Shift.base (v i))*U s.η v w.Q₀ i e :=
    selected_eval s.angle_ne v w.Q₀ 0 hQ (by simp) i e
  rw [hη,reduced,modByMonic_eq_sub_mul_div,eval_sub,eval_mul,hp,
    zero_mul,sub_zero,eval_sub,he]

structure Match (s : Shape) (w : Window s.M q b p a) (x : Step37.FcWronskian.Index s.M → ℂ) : Prop where
  angle : w.η=s.η
  first : Q s.M x=w.Q₀*block w.v
  second : Step37.FcWronskian.T s.M x=w.T
  zero : s.EAt (X^(2*s.n)) x=0

theorem Match.equations {s : Shape} {w : Window s.M q b p a} {x : Step37.FcWronskian.Index s.M → ℂ}
    (h : Match s w x) : Equations w s.n := by
  intro i e
  have he := evaluated s h.angle (X^(2*s.n)) x w.v h.first i e
  rw [h.zero,map_zero,eval_zero,h.second] at he
  exact (sub_eq_zero.mp he.symm).symm

theorem match_frame (f : Frame) {w : Window f.M₀ q b p a}
    (hη : w.η=f.α) (hr : f.R=w.Q₀*block w.v) (ht : f.residue=w.T) :
    Match f.shape w f.chosen := by
  refine ⟨hη,?_,?_,f.zero⟩
  · refine (Q_value (M:=f.M₀) f.chosen).trans ?_
    refine (congrArg (fun v : Values f.M₀ 0 => Step61.Chart.monic (v ∘ Sum.inl)) f.chosen_eq).trans ?_
    exact (monic_take (show f.R.Monic from f.centre.monic) f.degree_R).trans hr
  refine (T_value (M:=f.M₀) f.chosen).trans ?_
  refine (congrArg (fun v : Values f.M₀ 0 => Step65.Orbits.Nodes.lower (v ∘ Sum.inr)) f.chosen_eq).trans ?_
  exact (lower_take f.residue_degree).trans ht

end XXZ.Step68.Selected

end

noncomputable section
open Polynomial Matrix Finset Real
namespace XXZ.Step68.Selected
open Step68.Shift Step70.Volume
variable {n M q b p a : ℕ} {l L K H : ℝ} {w : Window M q b p a}

theorem product_c (w : Window M q b p a) (n : ℕ) :
    (∏ i, ‖c w n i‖)=(center w.η w.v^(2*n))^2 := by
  rw [←both_homogeneous]
  exact pair_scaling w.enum (fun j => ((X:ℂ[X])^(2*n)).eval (values w.η w.v j))

theorem c_ne (hc : center w.η w.v ≠ 0) (n : ℕ) (j : Fin (2*q)) : c w n j ≠ 0 := by
  have he : (∏ i, ‖c w n i‖) ≠ 0 := by
    rw [product_c]
    exact pow_ne_zero _ (pow_ne_zero _ hc)
  exact norm_ne_zero_iff.mp (prod_ne_zero_iff.mp he j (mem_univ j))

theorem product_v (he : Equations w n) (hr : Function.Injective w.root)
    (hc : center w.η w.v ≠ 0) :
    columns w.sourceMatrix * rows (output w n) =
      w.inputVolume * w.outputVolume * w.derivativeFactor * inside w.v w.T *
        ‖(vandermonde w.yvals).det‖ * w.pairFactor / (center w.η w.v^(2*n))^2 := by
  have ht : ∀ i, w.t i ≠ 0 := (necessary w.v w.Q₀ hc he).1
  rw [Window.sourceMatrix,output,
    volumes w.pairs w.γ w.ui (Window.uj q) (Equiv.refl _) w.vi w.Q₀ hr ht w.speed w.t'
      (monic_product w.yvals) w.yvals (c w n) (product_root w.yvals),product_c]
  rfl

theorem product_balance (he : Equations w n) (hr : Function.Injective w.root)
    (hc : center w.η w.v ≠ 0) :
    columns w.sourceMatrix * rows (output w n) * boundary w.η w.v *
      Real.sqrt (tailPair w.plus w.minus w.Q₀) * center w.η w.v^(2*n) =
      w.inputVolume * w.outputVolume * w.derivativeFactor * gap w.η w.v *
      w.vd^2 * w.pairFactor :=
  balance hc (product_v he hr hc) (homogeneous_cancellation w.enum w.v w.Q₀ he)

theorem height_small {d : ℕ} {u : Fin d → ℂ} (hK : 1 ≤ K)
    (hu : ∀ i, ‖u i‖ ≤ K) : omittedSum u ≤ d*log K := by
  apply (sum_le_sum (s:=univ) fun i _ =>
    log_le_log (show 0 < max 1 ‖u i‖ by positivity) (max_le hK (hu i))).trans
  simp

theorem normal_term {z r : ℂ} (hk : 2 ≤ K) (hz : ‖z‖ ≤ K)
    (hr : ‖r‖ ≤ K) (hd : K⁻¹ ≤ ‖z-r‖) :
    |log (‖z-r‖ / max 1 ‖r‖)| ≤ 2*log K := by
  have h₀ : 1 ≤ K := by linarith
  have h₁ : 0 < K := by linarith
  have h₂ : 0 < ‖z-r‖ := lt_of_lt_of_le (by positivity) hd
  have h₃ : 0 < max 1 ‖r‖ := by positivity
  have hh : ‖z-r‖ ≤ K*K := by nlinarith [norm_sub_le z r]
  have ha := log_le_log h₂ hh
  have hb := log_le_log (by positivity) hd
  rw [log_mul h₁.ne' h₁.ne'] at ha
  rw [log_inv] at hb
  rw [log_div h₂.ne' h₃.ne',abs_le]
  constructor
  · linarith only [hb,log_le_log h₃ (max_le h₀ hr)]
  linarith only [ha,log_nonneg (le_max_left (1:ℝ) ‖r‖)]

theorem normalized_small (hk : 2 ≤ K) (hz : ∀ i e, ‖z w.η (w.v i) e‖ ≤ K)
    (hr : ∀ j, ‖w.r j‖ ≤ K) (hd : ∀ i e j, K⁻¹ ≤ ‖z w.η (w.v i) e-w.r j‖) :
    |normalized w.plus w.minus w.r| ≤ q*(b*(4*log K)) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g:=fun _ => b*(4*log K)) ?_).trans (by simp)
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g:=fun _ => 4*log K) ?_).trans (by simp)
  intro j _
  exact (abs_add_le _ _).trans ((add_le_add
    (normal_term hk (hz i true) (hr j) (hd i true j))
    (normal_term hk (hz i false) (hr j) (hd i false j))).trans_eq (by ring))

theorem volume_error (hk : 2 ≤ K) (hy : ∀ i, ‖w.yvals i‖ ≤ K)
    (hz : ∀ i e, ‖z w.η (w.v i) e‖ ≤ K)
    (hr : ∀ j, ‖w.r j‖ ≤ K) (hd : ∀ i e j, K⁻¹ ≤ ‖z w.η (w.v i) e-w.r j‖)
    (he : Equations w n) (hi : Function.Injective w.root)
    (hc : center w.η w.v ≠ 0) (hu : columns w.sourceMatrix ≠ 0)
    (hv : rows (output w n) ≠ 0) (J : ℝ) :
    |log J-mainTerm w n| ≤ |log J+log (columns w.sourceMatrix)+log (rows (output w n))| +
      w.remainder + 11*q*b*log K := by
  obtain ⟨_,hh,ht,_⟩ := necessary w.v w.Q₀ hc he
  have h₁ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h₂ := log_le_log (by norm_num) hk
  have hA : 0 ≤ log w.inputVolume-q*omittedSum w.r ∧
      log w.inputVolume-q*omittedSum w.r ≤ q*b*log 2 := multiplication_estimate w.r q
  have hB : 0 ≤ log w.outputVolume ∧ log w.outputVolume ≤ 2*b*(2*q*log K) + 2*b*(2*q)*log 2 := by
    have h := multiplication_estimate w.yvals (2*b)
    change 0 ≤ log w.outputVolume - _ ∧ log w.outputVolume - _ ≤ _ at h
    have hy' := height_small (show 1 ≤ K by linarith) hy
    push_cast at h hy'
    have h₄ := height_nonneg w.yvals
    constructor
    · linarith only [h.1,show 0 ≤ 2*b*omittedSum w.yvals by positivity]
    · linarith only [h.2,mul_le_mul_of_nonneg_left hy' (show (0:ℝ) ≤ 2*b by positivity)]
  have h := finite_error w.plus w.minus w.r hu hv hh ht hc
    (product_balance he hi hc) (J:=J) le_rfl hA hB
  have hn := normalized_small hk hz hr hd
  unfold principal at h
  unfold mainTerm Window.remainder
  rw [abs_le] at hn h ⊢
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (q:ℝ)*b by positivity)
  constructor <;> linarith only [h₃,hn.1,hn.2,h.1,h.2]

end XXZ.Step68.Selected
