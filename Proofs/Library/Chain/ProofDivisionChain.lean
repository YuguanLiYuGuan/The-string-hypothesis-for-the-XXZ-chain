import ProofDivisionBound
import Bridge.AxisSplitBulk
import StringsIX.CumulIXLocal

/-! Heat generator and zero-displacement bounds, uniform in the chain length. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Matrix Finset Product Gibbs Gibbs.Bond Filter Metric
open StringsIX.Resonance StringsIX.Resonance.Model AxPass
open StringsIX.Resonance.Opp (Both)
open Distinct.ColumnTrace Distinct.ColumnTrace.Charge.Grid
open scoped Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1000000
set_option linter.ambiguousOpen false
variable {L : ℕ} {Δ z B K δ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ}

def gen (Δ : ℝ) (L : ℕ) : Product.Physical L :=
  ((L:ℂ)*(Δ:ℂ)) • (1 : Product.Physical L) - dimensionless 1 0 0 0 Δ 0 true L

theorem gen_bound (Δ : ℝ) (hL : 2 ≤ L) : ‖gen Δ L‖ ≤ Cumulant.scale Δ * L := by
  have hs : (∑ i : Fin L, Cumulant.term Δ i) = gen Δ L := by
    simp only [Cumulant.term,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      Cumulant.pair_sum Δ hL,gen,sub_eq_add_neg]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    ext x y
    simp [Complex.real_smul]
  rw [← hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => Cumulant.term_norm Δ i)).trans_eq ?_)
  simp [mul_comm]

def row (H : Letter → ℂ → Matrix ι ι ℂ) (L : ℕ) (s : ℂ) : Product.Physical L :=
  ∑ i, passR H L false s i i

def dot (H : Letter → ℂ → Matrix ι ι ℂ) (L : ℕ) : Product.Physical L :=
  ∑ i, derR H L false i i

theorem row_deriv (h : StringsIX.Returns.Smooth H) (L : ℕ) :
    HasDerivAt (row H L) (dot H L) 0 := by
  have hx : ∀ i x y, HasDerivAt (fun s => passR H L false s i i x y)
      (derR H L false i i x y) 0 := fun i x y =>
    (Opp.chainK_diff h (Opp.path false x y) i i).hasDerivAt
  refine hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mpr fun y => ?_
  simp only [row, dot, Matrix.sum_apply]
  exact HasDerivAt.fun_sum fun i _ => hx i x y

def Control (z Δ : ℝ) (P A : ∀ L, Product.Physical L) : Prop :=
  ∃ E γ : ℝ, 0 < E ∧ 0 < γ ∧ ∀ L,
    freeNorm (rootAt 0 z Δ) (P L - 1) ≤ E * Real.exp (-γ*L) ∧ ‖A L‖ ≤ E * L

theorem control [Nonempty ι] (hl : Laws H e f) (h : CapsR H e f 0 z Δ B K δ) :
    Control z Δ (fun L => row H L 0) (dot H) := by
  have hB := h.pos
  have hc : 0 < Fintype.card ι := Fintype.card_pos
  refine ⟨Fintype.card ι * B,δ,by positivity,h.dg,fun L => ⟨?_,?_⟩⟩
  · have he : row H L 0 - 1 = ∑ i, resR H e f L i i := by
      rw [row, ← rowR_unit hl L, ← sum_sub_distrib]
      rfl
    rw [he, mul_assoc]
    exact (Both.sum (fun i => h.res L i i)).fwd
  · refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => ?_ :
      ∀ i ∈ univ, ‖derR H L false i i‖ ≤ B * L)).trans_eq ?_)
    · simpa only [derC_zero,norm_zero,add_zero,mul_one] using h.der L 0 i i
    · simp [mul_assoc]

/-- The exact scalar difference after introducing the common temperature
variable s. Its arguments are the periodic row and its derivative. -/
def error (z Δ : ℝ) (P A : Product.Physical L) : ℂ → ℂ :=
  let K := freeExponent 0 z Δ L
  let J := gen Δ L
  changed (amp K J A) (amp K J 1) (amp K J P)

def Estimate (z Δ : ℝ) (P A : ∀ L, Product.Physical L) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in atTop,
    AnalyticAt ℂ (error z Δ (P L) (A L)) 0 ∧
    ‖Jets.mixed direction univ
        (fun β : Fin k → ℂ => error z Δ (P L) (A L) (∑ i, β i)) 0‖ ≤
      C * L^(k+1) * Real.exp (-γ*L)

theorem estimate {P A : ∀ L, Product.Physical L} (hc : Control z Δ P A) : Estimate z Δ P A := by
  obtain ⟨E,γ,hE,hγ,h⟩ := hc
  have hM := Cumulant.scale_pos Δ
  have hp : 0 < Real.log (5/4) := Real.log_pos (by norm_num)
  have lim : Tendsto (fun L : ℕ => E*Real.exp (-γ*L)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hγ))).const_mul E
  refine ⟨γ,hγ,fun k => ⟨cost (Cumulant.scale Δ) E E k,?_,?_⟩⟩
  · unfold cost
    positivity
  filter_upwards [eventually_ge_atTop 2, lim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))]
    with L hL ht
  have hl : 0 < L := by omega
  have ha := amp_est (free_self 0 z Δ L) hM hl (gen_bound Δ hL) (h L).2 (h L).1 ht
  have an : AnalyticAt ℂ (error z Δ (P L) (A L)) 0 :=
    ha.1.analyticAt (ball_mem_nhds _ (by positivity))
  refine ⟨an,?_⟩
  rw [sum_jet an, card_univ, Fintype.card_fin]
  exact cauchy hM hl ha k

#print axioms control
#print axioms estimate
end XXZ.AnnalsGibbs.TBA.Bridge.Division
end
