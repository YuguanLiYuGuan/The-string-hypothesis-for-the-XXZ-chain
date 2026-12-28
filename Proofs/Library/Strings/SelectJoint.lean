import StringsIX.SelectLimit
import StringsIX.SelectFamily

/-! Pass to a prescribed joint limit in the actual spin coordinates.
The transfer eigenvalue is recovered from the vectors themselves.
It need not be separately assumed to have a limit. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

variable {J : Type} [Fintype J]

def expectation (A : Matrix J J ℂ) (v : J → ℂ) := star v ⬝ᵥ A *ᵥ v

theorem expectation_eq {A : Matrix J J ℂ} {v : EuclideanSpace ℂ J} {a : ℂ}
    (hv : ‖v‖ = 1) (he : A *ᵥ v.ofLp = a • v.ofLp) : expectation A v.ofLp = a := by
  have hu : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K,hv]
    simp
  rw [expectation,he,dotProduct_smul,hu,smul_eq_mul,mul_one]

theorem eigen_limit {A : ℕ → Matrix J J ℂ} {D : Matrix J J ℂ}
    {v : ℕ → EuclideanSpace ℂ J} {w : EuclideanSpace ℂ J} {f : ℕ → ℂ}
    (hA : ∀ j k, Tendsto (fun n => A n j k) atTop (𝓝 (D j k)))
    (hv : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (w j)))
    (hn : ∀ n, ‖v n‖ = 1) (he : ∀ n, A n *ᵥ (v n).ofLp = f n • (v n).ofLp) :
    Tendsto f atTop (𝓝 (expectation D w.ofLp)) ∧
    D *ᵥ w.ofLp = expectation D w.ofLp • w.ofLp := by
  have hm (j : J) : Tendsto (fun n => (A n *ᵥ (v n).ofLp) j) atTop (𝓝 ((D *ᵥ w.ofLp) j)) :=
    tendsto_finsetSum _ fun k _ => (hA j k).mul (hv k)
  have hf : Tendsto f atTop (𝓝 (expectation D w.ofLp)) := by
    rw [show f = fun n => expectation (A n) (v n).ofLp from
      funext fun n => (expectation_eq (hn n) (he n)).symm]
    exact tendsto_finsetSum _ fun j _ =>
      ((Complex.continuous_conj.tendsto _).comp (hv j)).mul (hm j)
  refine ⟨hf,funext fun j => tendsto_nhds_unique_of_eventuallyEq (hm j) (hf.mul (hv j)) ?_⟩
  exact Eventually.of_forall fun n => congrFun (he n) j

variable {per : Bool} {L M : ℕ} {t b d : ℝ}

def valueAt (per : Bool) (t b d : ℝ) (B : Frame L M) : Values L M :=
  fun i u => expectation (transfer per L M t b d u) (B i).ofLp

theorem fixed_limit (hn : sinh (I*t) ≠ 0)
    {p : ℕ → ℝ} {B : ℕ → Frame L M} {f : ℕ → Values L M} {c : ℕ → Coeff L M}
    {V : Frame L M} {q : Coeff L M}
    (h : ∀ n, Fixed per L M t (p n) d (B n) (f n) (c n))
    (hp : Tendsto p atTop (𝓝 b))
    (hv : ∀ i j, Tendsto (fun n => B n i j) atTop (𝓝 (V i j)))
    (hq : ∀ i, Tendsto (fun n => normalize (c n i)) atTop (𝓝 (q i))) :
    Fixed per L M t b d V (valueAt per t b d V) q := by
  intro i
  have he (u : ℂ) := eigen_limit (v:=fun n => B n i) (w:=V i)
    (A:=fun n => transfer per L M t (p n) d u) (D:=transfer per L M t b d u)
    (f:=fun n => f n i u)
    (fun j k => (transfer_continuous per hn b d u j k).tendsto.comp hp)
    (hv i) (fun n => (B n).orthonormal.1 i) (fun n => (h n i).1 u)
  have hnorm (n) := normalized_solution (h n i).2
  have hu : ‖q i‖ = 1 :=
    tendsto_nhds_unique_of_eventuallyEq (hq i).norm tendsto_const_nhds
      (Eventually.of_forall fun n => (hnorm n).2)
  have hne : q i ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  exact ⟨fun u => (he u).2,
    solution_limit (g:=fun n => f n i) hp (fun u => (he u).1) (hq i) hne (fun n => (hnorm n).1)⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.expectation_eq
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.eigen_limit
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.fixed_limit
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
