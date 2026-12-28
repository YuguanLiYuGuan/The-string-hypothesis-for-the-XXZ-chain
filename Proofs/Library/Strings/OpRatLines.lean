import StringsIX.OpRatEdges
import AnnalsGibbs.EModelVII

/-! Specialize the rational Gibbs basis at both longitudinal fields.
On the ascending order of sites the outer field acts at site zero.
Contract the derivative on this same ordering to read the energy. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
open Complex Matrix Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy Filter WithLp
open Ends (Bases Values)
open scoped ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000

variable (e : RatEnds) {m : ℕ → ℕ} {L : ℕ} {x : State L} {τ : ℂ → ℂ}

def Lines (B : Bases m) (τ : Values m) : Prop :=
  ∀ L i, e.Eigen L (liftVector (B L i)) (τ L i) ∧
    (∀ z, AnalyticAt ℂ (τ L i) z) ∧
    ∃ q, (Q.openEnds L (m L) id (fun _ => 1) (τ L i) I e.plus e.minus).RealSolution q

theorem lines (m : ℕ → ℕ) : ∃ B : Bases m, ∃ τ : Values m, e.Lines B τ := by
  choose B f h using fun L => Limit.open_gibbs (m L) (List.nodup_finRange L)
    (fun i => List.mem_finRange i) (z:=0) (Or.inl (map_zero _)) 1 e.plus e.minus
  refine ⟨B,f,fun L i => ?_⟩
  simpa only [Eigen,basic,basicZ,ofReal_one,mul_one,Limit.s_zero,Limit.c_zero] using ((h L).2 i).2

def meanEnergy (w : State L) : ℝ :=
  (star w.ofLp ⬝ᵥ reduced 1 e.plus e.minus 0 false L *ᵥ w.ofLp).re

def regularTrace (L : ℕ) :=
  ratTrace (List.finRange L) (Limit.ratio 0 1 e.plus) (Limit.ratio 0 1 e.minus)

theorem regularTrace_eq (L : ℕ) (v : ℂ) :
    e.regularTrace L v = I⁻¹ ^ (2*L) • e.basic L (I*v) := by
  rw [regularTrace,rat_trace_eq,List.length_finRange,basic,basicZ]

theorem regularTrace_jet (hL : 2 ≤ L) :
    e.regularTrace L 0 = (2:ℂ) • (1 : Product.Physical L) ∧
    HasDerivAt (e.regularTrace L)
      ((4*(L:ℂ)-2) • (1 : Product.Physical L) +
        (-4:ℂ) • reduced 1 e.plus e.minus 0 false L) (0:ℂ) := by
  obtain ⟨i,l,hl⟩ : ∃ (i : Fin L) (l : List (Fin L)), List.finRange L = i::l := by
    cases ha : List.finRange L with
    | nil =>
      have h := congrArg List.length ha
      simp at h
      omega
    | cons i l => exact ⟨i,l,rfl⟩
  have hn : (i::l).Nodup := by rw [← hl]; exact List.nodup_finRange L
  have hf := (rat_flow_jet (rat_ratio e.minus) i l hn).1
  have hd := rat_trace_jet (rat_ratio e.minus) (rat_ratio e.plus) i l hn
  unfold regularTrace
  constructor
  · rw [hl]
    simp only [ratTrace,hf,Matrix.one_apply_eq,mul_zero,zero_add,neg_zero,zero_sub,
      mul_neg,← add_smul]
    congr 1
    ring
  rw [sum_ascending hL 1 e.minus e.plus i l hl, ← hl, ofReal_one, mul_one] at hd
  convert! hd using 1
  module

theorem reduced_action (hL : 2 ≤ L) (hw : ‖x‖ = 1) (hx : e.Eigen L x τ) :
    reduced 1 e.plus e.minus 0 false L *ᵥ x.ofLp = (e.meanEnergy x : ℂ) • x.ofLp := by
  have h : ∃ E : ℝ, reduced 1 e.plus e.minus 0 false L *ᵥ x.ofLp = (E:ℂ) • x.ofLp := by
    apply read_energy (reduced_self _ _ _ _ _ _) hw (by norm_num : (-4:ℂ) ≠ 0)
      (e.regularTrace_jet hL).2
    apply Eventually.of_forall
    intro t
    refine ⟨I⁻¹ ^ (2*L) * τ (I*t),?_⟩
    rw [e.regularTrace_eq,smul_mulVec,hx,smul_smul]
  obtain ⟨E,hE⟩ := h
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


#print axioms lines
#print axioms regularTrace_jet
#print axioms reduced_action
#print axioms probabilityH_eq
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
end
