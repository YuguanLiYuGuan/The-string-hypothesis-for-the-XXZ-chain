import ProofBetheRealUnique

/-! A real representative of each of the original projective Q points.
The vectors and eigenvalue functions are unchanged. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex WithLp
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped ComplexConjugate ComplexOrder
set_option maxHeartbeats 750000

variable {L M : ℕ} {l : List (Fin L)} {z η : ℂ} {θ : Fin L → ℂ} {t b d : ℝ} {per : Bool}
  {B : Frame L M} {τ : Values L M} {c : Coeff L M}

variable {hl : l.Nodup} {hall : ∀ i, i ∈ l}

theorem Ready.rescale (h : Ready per l z θ t b d B τ c)
    (a : Sector L M → ℂ) (ha : ∀ i, a i ≠ 0) :
    Ready per l z θ t b d B τ (fun i => a i • c i) := by
  intro i
  let D := equation per M z θ t b d (τ i)
  have hv (w : ℂ) : D.eval (a i • c i) w = a i * D.eval (c i) w := by
    rw [Q.Equation.eval,dotProduct_smul,smul_eq_mul,Q.Equation.eval]
  refine ⟨(h i).1,smul_ne_zero (ha i) (h i).2.1,?_⟩
  change D.TQ (D.eval (a i • c i))
  intro u
  rw [hv,hv,hv,mul_left_comm (D.τ u)]
  have hq : D.TQ (D.eval (c i)) := (h i).2.2
  rw [hq]
  ring

theorem Ready.real_solution (h : Ready per l z θ t b d B τ c)
    (hz : conj z = z ∨ conj z = -z) (i : Sector L M) (hc : ∀ j, conj (c i j) = c i j) :
    (equation per M z θ t b d (τ i)).RealSolution (c i) := by
  have W : Q.Functions (Limit.s z) (Limit.c z) (I*t) := (Limit.weights hz t).symm
  refine ⟨fun he => (h i).2.1 (independent hz per M θ t b d (τ i) _ he),(h i).2.2,?_⟩
  intro w
  cases per <;>
    simp only [equation,Bool.false_eq_true,ite_false,ite_true,Q.Equation.eval,dotProduct,
      perEq,opEq,map_sum,map_mul,map_pow,← W.real_s,← W.real_c,map_div₀,Q.conjugate_two,hc]

theorem Actual.real_ready (h : Actual per hl hall z θ t b d B τ c) (hM : M ≤ L) :
    ∃ a : Sector L M → ℂ, (∀ i, a i ≠ 0) ∧
      Ready per l z θ t b d B τ (fun i => a i • c i) ∧
      ∀ i, (∀ j, conj (a i * c i j) = a i * c i j) ∧
        (equation per M z θ t b d (τ i)).RealSolution (a i • c i) := by
  choose a ha hr using h.projective_real hM
  have h' := h.ready.rescale a ha
  exact ⟨a,ha,h',fun i => ⟨hr i,h'.real_solution h.2.1 i (hr i)⟩⟩

#print axioms Ready.rescale
#print axioms Ready.real_solution
#print axioms Actual.real_ready
end XXZ.Annals55.BetheFrame
