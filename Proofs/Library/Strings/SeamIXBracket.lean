import StringsIX.SeamIXPair
import StringsIX.ImpxIXGenerator

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

variable {R m d : ℕ} {W : Q.Weights} {b z Δ : ℝ} {y : ℂ}

open Metric

namespace Seam
variable {α : Fin d → ℂ} {A B U V : JointOp d} {P Q : ChainOp} {r s : ℝ}

def front (d : ℕ) (Δ : ℝ) (i : ℕ) :=
  up d (fun R => Gibbs.Bond.pair 1 Δ 0 R (site false i R) (site false (i+1) R))

def back (d : ℕ) (Δ : ℝ) (i : ℕ) :=
  up d (fun R => Gibbs.Bond.pair 1 Δ 0 R (site true (i+1) R) (site true i R))

def two (A : JointOp d) (Δ : ℝ) (i : ℕ) :=
  (A*front d Δ i-front d Δ i*A)+(A*back d Δ i-back d Δ i*A)

theorem reduce (ha : Simple A) (Δ : ℝ) :
    ∃ n, ∀ k ≥ n, ∀ᶠ R in atTop, (∑ i ∈ range k, two A Δ i) R =
      (A*base d Δ-base d Δ*A) R := by
  obtain ⟨n,hk⟩ := ha.support Δ
  refine ⟨n,fun k hkn => ?_⟩
  let P := front d Δ
  let Q := back d Δ
  change ∀ᶠ R in atTop, (∑ i ∈ range k,((A*P i-P i*A)+(A*Q i-Q i*A))) R = _
  filter_upwards [hk,eventually_ge_atTop (2*k+1)] with R hr hR
  have he (i : ℕ) (hi : i ∈ range k) : Q i R = link d Δ R (R-1-1-i) := by
    have := mem_range.mp hi
    simp only [Q,back,up,site,ite_true,link]
    rw [show R-1-(i+1) = R-1-1-i by omega,show R-1-i = R-1-1-i+1 by omega]
  have hs := split_sum (comm (link d Δ R) (A R)) (N:=R-1) (k:=k) (by omega)
    (fun i hi h₀ h₁ => sub_eq_zero.mpr (hr.2 i hi (by omega) (by omega)).eq)
  simp only [Finset.sum_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  rw [base_eq,Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,
    Matrix.one_mul,add_sub_add_left_eq_sub,Finset.mul_sum,Finset.sum_mul,←sum_sub_distrib]
  refine Eq.trans ?_ hs.symm
  apply sum_congr rfl
  intro i hi
  rw [he i hi]
  rfl

theorem simple_bracket (h : Related α A B) (ha : Simple A) (hb : Simple B) (Δ : ℝ) :
    Related α (A*base d Δ-base d Δ*A) (B*base d Δ-base d Δ*B) := by
  obtain ⟨n,hA⟩ := reduce ha Δ
  obtain ⟨m,hB⟩ := reduce hb Δ
  refine (related_sum (range (max n m)) (two A Δ) (two B Δ) ?_).congr
    (hA _ (le_max_left ..)) (hB _ (le_max_right ..))
  intro i _
  have hp := related_pair α false i (i+1) Δ
  have hq := related_pair α true (i+1) i Δ
  exact ((h.mul hp).sub (hp.mul h)).add ((h.mul hq).sub (hq.mul h))

theorem Related.bracket (h : Related α A B) (Δ : ℝ) :
    Related α (A*base d Δ-base d Δ*A) (B*base d Δ-base d Δ*B) := by
  induction h with
  | elem P Q r v hp hq hg =>
    exact simple_bracket (.elem _ _ _ _ hp hq hg)
      ⟨P,Q,_,hp,hq,Eventually.of_forall fun _ => rfl⟩
      ⟨P,Q,_,hp,hq,Eventually.of_forall fun _ => rfl⟩ _
  | add _ _ i j =>
    rw [add_mul,mul_add,add_sub_add_comm,add_mul,mul_add,add_sub_add_comm]
    exact i.add j
  | smul _ c i =>
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub,smul_mul_assoc,mul_smul_comm,← smul_sub]
    exact i.smul _
  | congr _ ha hb i =>
    refine i.congr ?_ ?_
    · filter_upwards [ha] with R hR
      simp only [Pi.sub_apply,Pi.mul_apply,hR]
    · filter_upwards [hb] with R hR
      simp only [Pi.sub_apply,Pi.mul_apply,hR]

theorem Related.step (h : Related α A B) (Δ : ℝ)
    (h' : Related α (U-base d Δ) (V-base d Δ)) :
    Related α (A*U-base d Δ*A) (B*V-base d Δ*B) := by
  have e (X H : JointOp d) : X*H-base d Δ*X = X*(H-base d Δ) + (X*base d Δ-base d Δ*X) := by
    rw [mul_sub]
    abel
  rw [e A,e B]
  exact (h.mul h').add (h.bracket Δ)

#print axioms Related.bracket
#print axioms Related.step
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
