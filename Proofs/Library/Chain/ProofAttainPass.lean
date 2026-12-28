import ProofSample
import ProofPassTQ
import StringsIX.SelectJoint

/-! Homogeneous limit on the same vector frame and same nonzero
coefficient lines. Includes the zero scale. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex Filter
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Frame Values Coeff normalize)
open scoped Topology ComplexConjugate
set_option maxHeartbeats 950000

variable {L M : ℕ} {l : List (Fin L)} {hl : l.Nodup} {hall : ∀ i, i ∈ l}
  {per : Bool} {z : ℂ} {t b d : ℝ} {V : Frame L M} {q : Coeff L M}

open AnnalsGibbs.Inversion.Reorder.Fusion.Selection (eigen_limit)
open WithLp
def Hom (per : Bool) (l : List (Fin L)) (z : ℂ) (t b d : ℝ)
    (V : Frame L M) (f : Values L M) (q : Coeff L M) : Prop :=
  ∀ i, (∀ u, transfer per M l z 0 t b d u *ᵥ (V i).ofLp = f i u • (V i).ofLp) ∧
    (equation per M z (0 : Fin L → ℂ) t b d (f i)).RealSolution (q i)

theorem physical (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : conj z = z ∨ conj z = -z) {v : Sector L M → ℂ} (hv : v ≠ 0)
    {f : ℂ → ℂ} (he : ∀ u, transfer per M l z 0 t b d u *ᵥ v = f u • v) :
    Limit.Solvable (equation per M z (0 : Fin L → ℂ) t b d f) := by
  rw [equation_zero]
  simp only [transfer_zero] at he
  cases per
  · exact Limit.op_line hl hall hz t b d hv he
  · exact Limit.per_line hl hall hz t b hv he

theorem scaled {E : Q.Equation (Fin (M+1))} {c : Fin (M+1) → ℂ}
    (h : E.TQ (E.eval c)) (a : ℂ) : E.TQ (E.eval (a • c)) := by
  intro u
  have hs (v : ℂ) : E.eval (a • c) v = a * E.eval c v := by
    rw [Q.Equation.eval,dotProduct_smul,smul_eq_mul,Q.Equation.eval]
  rw [hs,hs,hs,mul_left_comm (E.τ u),h]
  ring

variable {S : ℕ → Sample per M hl hall} {a : ℕ → Sector L M → ℂ}
theorem pass
    (hz : conj z = z ∨ conj z = -z) (he : Limit.s z (I*t) ≠ 0)
    (hs : ∀ n, OnScale z (S n).z)
    (hZ : Tendsto (fun n => (S n).z) atTop (𝓝 z))
    (hθ : Tendsto (fun n => (S n).θ) atTop (𝓝 0))
    (ht : Tendsto (fun n => (S n).t) atTop (𝓝 t))
    (hb : Tendsto (fun n => (S n).b) atTop (𝓝 b))
    (hd : Tendsto (fun n => (S n).d) atTop (𝓝 d))
    (hv : ∀ i, Tendsto (fun n => (S n).B i) atTop (𝓝 (V i)))
    (hq : ∀ i, Tendsto (fun n => a n i • (S n).c i) atTop (𝓝 (q i)))
    (hn : ∀ i, q i ≠ 0)
    (ha : ∀ n i, a n i ≠ 0)
    (hc : ∀ n i j, conj (a n i * (S n).c i j) = a n i * (S n).c i j) :
    Attain per hl hall z t b d V q ∧ ∃ w, Hom per l z t b d V w q := by
  constructor
  · have h1 : Tendsto (fun n i => (S n).B i) atTop (𝓝 (fun i => V i)) :=
      tendsto_pi_nhds.mpr hv
    have h2 : Tendsto (fun n i => a n i • (S n).c i) atTop (𝓝 q) :=
      tendsto_pi_nhds.mpr hq
    apply mem_closure_of_tendsto (hZ.prodMk_nhds (hθ.prodMk_nhds
      (ht.prodMk_nhds (hb.prodMk_nhds (hd.prodMk_nhds (h1.prodMk_nhds h2))))))
    exact Eventually.of_forall fun n => ⟨_,_,_,_,_,_,_,_,a n,(S n).reg,hs n,ha n,rfl⟩
  let w : Values L M := fun i u =>
    AnnalsGibbs.Inversion.Reorder.Fusion.Selection.expectation (transfer per M l z 0 t b d u) (V i).ofLp
  refine ⟨w,fun i => ?_⟩
  have lim (u : ℂ) := eigen_limit (f:=fun n => (S n).w i u)
    (v:=fun n => (S n).B i) (w:=V i)
    (transfer_entry_tendsto per M l hZ hθ ht hb hd he u)
    (fun j => ((show Continuous (fun v : EuclideanSpace ℂ (Sector L M) => v j) by fun_prop).tendsto _).comp (hv i))
    (fun n => (S n).B.orthonormal.1 i)
    (fun n => ((S n).reg.ready i).1 u)
  have heig : ∀ u, transfer per M l z 0 t b d u *ᵥ (V i).ofLp = w i u • (V i).ofLp :=
    fun u => (lim u).2
  have ph := physical hl hall hz ((ofLp_eq_zero 2).ne.mpr (V.orthonormal.ne_zero i)) heig
  refine ⟨heig,fun h => hn i (ph.independent _ h),?_,?_⟩
  · exact TQ_limit per M (W:=fun n => (S n).w i) hZ hθ ht hb hd he (hq i)
      (fun u => (lim u).1) (fun n => scaled ((S n).reg.ready i).2.2 _)
  · have hr : (fun j => conj (q i j)) = q i := by
      funext j
      have hj := tendsto_pi_nhds.mp (hq i) j
      exact tendsto_nhds_unique_of_eventuallyEq ((continuous_conj.tendsto _).comp hj)
        hj (Eventually.of_forall fun n => hc n i j)
    intro u
    rw [Q.conjugate_eval ph.physical,hr]

#print axioms physical
#print axioms scaled
#print axioms pass
end XXZ.Annals55.BetheFrame
end
