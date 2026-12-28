import StringsIX.OpEdges
import AnnalsGibbs.EModelVII

/-! In the trigonometric convention every site contributes i in each
pass.  Thus the two matrices differ by i^(2L), and powers of sin(w/2)^2
acquire the factors (-1)^j in the Q coordinates. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
open Complex Matrix Q.Generic Q.Generic.ABA
open scoped ComplexConjugate
set_option maxHeartbeats 1100000

variable (e : SineEnds) {L N : ℕ} {f : ℂ → ℂ} {q : Fin (N+1) → ℂ}

/-- Spectral function in the unrotated coordinate. -/
def rescale (L : ℕ) (f : ℂ → ℂ) (u : ℂ) := (I^(2*L))⁻¹ * f (u*I)

def rescaleQ (q : Fin (N+1) → ℂ) (j : Fin (N+1)) := (I^2)^j.val * q j

def sineMatrix (L : ℕ) (u : ℂ) :=
  spinMatrix (Limit.opFull (List.finRange L) (-I) (I*e.t)
    (Limit.ratio (-I) e.t e.plus) (Limit.ratio (-I) e.t e.minus) u)

theorem minus_I_inv : (-I)⁻¹ = I := by
  apply inv_eq_of_mul_eq_one_right
  rw [neg_mul,I_mul_I,neg_neg]

theorem ratio_scale (g : ℝ) : Limit.ratio (-I) e.t g * (-I)⁻¹ = e.ratio g := by
  rw [Limit.ratio,Limit.s_ne (neg_ne_zero.mpr I_ne_zero),← mul_assoc (-I) I,
    neg_mul,I_mul_I,neg_neg,one_mul,ratio,η,div_eq_mul_inv,div_eq_mul_inv,mul_inv,inv_inv]
  rw [mul_assoc,mul_right_comm (-I) _ _,mul_inv_cancel₀ (neg_ne_zero.mpr I_ne_zero),one_mul]

theorem sineMatrix_mul_I (L : ℕ) (u : ℂ) :
    e.sineMatrix L (u*I) = I^(2*L) • e.basic L u := by
  rw [sineMatrix,Energy.op_full_scale (neg_ne_zero.mpr I_ne_zero),List.length_finRange,
    e.ratio_scale,e.ratio_scale,minus_I_inv,← mul_assoc (-I) I,
    neg_mul,I_mul_I,neg_neg,one_mul,mul_left_comm (-I) u I,neg_mul,I_mul_I,neg_neg,mul_one,
    Energy.spin_smul,basic,η]

theorem boundary_mul_I (g : ℝ) (u : ℂ) :
    Q.boundary sin cos (I*e.t) g (u*I) = e.b g u := by
  rw [Q.boundary,cos_mul_I,sin_mul_I,mul_comm I,sin_mul_I,← mul_assoc _ _ I,
    mul_div_mul_right _ _ I_ne_zero,b,η,Q.boundary]

theorem ends_mul_I (u : ℂ) :
    Q.ends sin cos (I*e.t) e.plus e.minus (u*I) = e.B u := by
  simp only [B,Q.ends,e.boundary_mul_I,b]

theorem eval_mul_I (L : ℕ) (f : ℂ → ℂ) (q : Fin (N+1) → ℂ) (w : ℂ) :
    (Q.openEnds L N sin cos f (I*e.t) e.plus e.minus).eval q (w*I) =
    (Q.openEnds L N sinh cosh (rescale L f) e.η e.plus e.minus).eval (rescaleQ q) w := by
  simp only [Q.Equation.eval,Q.openEnds,dotProduct,rescaleQ,
    show w*I/2 = (w/2)*I by ring,sin_mul_I,mul_pow,mul_assoc]

theorem tq_scale
    (hf : (Q.openEnds L N sin cos f (I*e.t) e.plus e.minus).TQ
      ((Q.openEnds L N sin cos f (I*e.t) e.plus e.minus).eval q)) :
    (Q.openEnds L N sinh cosh (rescale L f) e.η e.plus e.minus).TQ
      ((Q.openEnds L N sinh cosh (rescale L f) e.η e.plus e.minus).eval (rescaleQ q)) := by
  intro u
  have h := hf (u*I)
  let A := Q.openEnds L N sin cos f (I*e.t) e.plus e.minus
  change sin (2*(u*I)+I*e.t) * f (u*I) * A.eval q (2*(u*I)+I*e.t) =
    sin (2*(u*I)+2*(I*e.t)) * Q.ends sin cos (I*e.t) e.plus e.minus (u*I) *
    sin (u*I+I*e.t)^(2*L) * A.eval q (2*(u*I)-I*e.t) +
    sin (2*(u*I)) * Q.ends sin cos (I*e.t) e.plus e.minus (-(u*I)-I*e.t) *
    sin (u*I)^(2*L) * A.eval q (2*(u*I)+3*(I*e.t)) at h
  have ht : I * (e.t:ℂ) = e.η*I := mul_comm _ _
  rw [show 2*(u*I)+I*e.t = (2*u+e.η)*I by rw [ht]; ring,
      show 2*(u*I)+2*(I*e.t) = (2*u+2*e.η)*I by rw [ht]; ring,
      show u*I+I*e.t = (u+e.η)*I by rw [ht]; ring,
      show 2*(u*I)-I*e.t = (2*u-e.η)*I by rw [ht]; ring,
      show -(u*I)-I*e.t = (-u-e.η)*I by rw [ht]; ring,
      show 2*(u*I)+3*(I*e.t) = (2*u+3*e.η)*I by rw [ht]; ring,
      show 2*(u*I) = (2*u)*I by ring] at h
  unfold A at h
  simp only [e.eval_mul_I,sin_mul_I,mul_pow,e.ends_mul_I] at h
  apply mul_left_cancel₀ (mul_ne_zero I_ne_zero (pow_ne_zero (2*L) I_ne_zero))
  have hn : I^(2*L) * rescale L f u = f (u*I) := by
    rw [rescale,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ I_ne_zero),one_mul]
  rw [← hn] at h
  simp only [Q.openEnds,B] at h ⊢
  linear_combination h

theorem solution_scale
    (hq : (Q.openEnds L N sin cos f (I*e.t) e.plus e.minus).RealSolution q) :
    (Q.openEnds L N sinh cosh (rescale L f) e.η e.plus e.minus).RealSolution (rescaleQ q) := by
  refine ⟨?_,e.tq_scale hq.2.1,?_⟩
  · intro hz
    apply hq.1
    funext w
    have h := e.eval_mul_I L f q (w/I)
    rw [div_mul_cancel₀ _ I_ne_zero,hz] at h
    exact h
  · intro w
    rw [← e.eval_mul_I,← e.eval_mul_I,← hq.2.2,map_mul,conj_I,mul_neg]
    simp only [Q.Equation.eval,Q.openEnds,dotProduct,neg_div,sin_neg,neg_sq]

#print axioms sineMatrix_mul_I
#print axioms eval_mul_I
#print axioms tq_scale
#print axioms solution_scale
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
end

/-! The site order is List.finRange L. The outer field is at the first
site and the inner field at the last.  The transfer basis comes from
Limit.open_gibbs before specifying the energy or the fusion level. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
open Complex Matrix Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy Filter WithLp
open Ends (Bases Values)
open scoped ComplexConjugate
set_option maxHeartbeats 1100000

variable (e : SineEnds) {m : ℕ → ℕ} {L : ℕ} {x : State L} {τ : ℂ → ℂ}

def SineLines (B : Bases m) (f : Values m) : Prop :=
  ∀ L i, (∀ u, e.sineMatrix L u *ᵥ (liftVector (B L i)).ofLp =
    f L i u • (liftVector (B L i)).ofLp) ∧
    (∀ z, AnalyticAt ℂ (f L i) z) ∧
    ∃ q, (Q.openEnds L (m L) sin cos (f L i) (I*e.t) e.plus e.minus).RealSolution q

def Lines (B : Bases m) (τ : Values m) : Prop :=
  ∀ L i, e.Eigen L (liftVector (B L i)) (τ L i) ∧
    (∀ z, AnalyticAt ℂ (τ L i) z) ∧
    ∃ q, (Q.openEnds L (m L) sinh cosh (τ L i) e.η e.plus e.minus).RealSolution q

theorem sine_lines (m : ℕ → ℕ) : ∃ B : Bases m, ∃ f : Values m, e.SineLines B f := by
  have hi : conj (-I) = -(-I) := by rw [map_neg,conj_I]
  choose B f h using fun L => Limit.open_gibbs (m L) (List.nodup_finRange L)
    (fun i => List.mem_finRange i) (Or.inr hi) e.t e.plus e.minus
  refine ⟨B,f,fun L i => ?_⟩
  simpa only [sineMatrix,Limit.s_even,Limit.c_even,Limit.s_I,Limit.c_I] using ((h L).2 i).2

theorem lines_scale {B : Bases m} {f : Values m} (h : e.SineLines B f) :
    e.Lines B (fun L i => rescale L (f L i)) := by
  intro L i
  obtain ⟨hv,ha,q,hq⟩ := h L i
  refine ⟨?_,?_,_,e.solution_scale hq⟩
  · intro u
    have he := hv (u*I)
    rw [e.sineMatrix_mul_I,smul_mulVec] at he
    change e.basic L u *ᵥ (liftVector (B L i)).ofLp = rescale L (f L i) u • (liftVector (B L i)).ofLp
    rw [rescale,← smul_smul,← he,inv_smul_smul₀ (pow_ne_zero _ I_ne_zero)]
  · intro u
    exact analyticAt_const.mul ((ha _).comp (by fun_prop : AnalyticAt ℂ (fun z => z*I) u))

theorem lines (m : ℕ → ℕ) : ∃ B : Bases m, ∃ τ : Values m, e.Lines B τ := by
  obtain ⟨B,f,h⟩ := e.sine_lines m
  exact ⟨B,_,e.lines_scale h⟩

def meanEnergy (w : State L) : ℝ :=
  (star w.ofLp ⬝ᵥ reduced (Real.cosh e.t) e.plus e.minus 0 false L *ᵥ w.ofLp).re

theorem reduced_action (ht : 0 < e.t) (hL : 2 ≤ L) (hw : ‖x‖ = 1) (hx : e.Eigen L x τ) :
    reduced (Real.cosh e.t) e.plus e.minus 0 false L *ᵥ x.ofLp =
      (e.meanEnergy x : ℂ) • x.ofLp := by
  have hc : sinh e.η ≠ 0 := by
    rw [η,← ofReal_sinh,ofReal_ne_zero,Real.sinh_ne_zero]
    exact ht.ne'
  have hd : cosh e.η = Real.cosh e.t := (ofReal_cosh _).symm
  have hb (g : ℝ) : e.ratio g * sinh e.η = -(2*(g:ℂ)) := div_mul_cancel₀ _ hc
  obtain ⟨E,hE⟩ := open_line hc hd (hb e.minus) (hb e.plus)
    (m:=List.finRange L) (by simpa using hL) (List.nodup_finRange L)
    (reduced_self _ _ _ _ _ _) (sum_ascending hL _ e.minus e.plus) hw (fun u => ⟨τ u,hx u⟩)
  have hu : star x.ofLp ⬝ᵥ x.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K,hw]
    simp
  rw [meanEnergy,hE,dotProduct_smul,hu,smul_eq_mul,mul_one,ofReal_re]

def prob (coupling : ℝ) (B : Bases m) (L : ℕ) :=
  boltzmann (fun i => -coupling * e.meanEnergy (liftVector (B L i)))

def trueEnergy (J h : ℝ) (B : Bases m) (L : ℕ) (i : Sector L (m L)) :=
  -(J/2) * e.meanEnergy (liftVector (B L i)) + h*((m L:ℝ)-L/2)

def probabilityH (J h β : ℝ) (B : Bases m) (L : ℕ) :=
  boltzmann (fun i => -β * e.trueEnergy J h B L i)

theorem probabilityH_eq (J h β : ℝ) (B : Bases m) :
    e.probabilityH J h β B = e.prob (-J*β/2) B := by
  funext L
  rw [probabilityH,prob,← boltzmann_shift _ (β*h*((m L:ℝ)-L/2))]
  congr 1
  funext i
  unfold trueEnergy
  ring

#print axioms sine_lines
#print axioms lines_scale
#print axioms lines
#print axioms reduced_action
#print axioms probabilityH_eq
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
end
