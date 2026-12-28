import StringsIX.SeamIXCharge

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

/-- A product of two end observables with nonzero spin change at the
first end has zero limiting expectation. -/
theorem zero_mean (hg : Grade P r) (hr : r ≠ 0) (b z Δ : ℝ) :
    ∀ᶠ R in atTop, mean (freeExponent b z Δ R) (P R) = 0 := by
  filter_upwards [hg] with R h
  let S := totalSz R
  let K := state (freeExponent b z Δ R)
  have hc : Commute S K := (totalSz_cutExponent b z Δ R 0).exp_right.smul_right _
  have h₀ : Matrix.trace (K * (S * P R - P R * S)) = 0 := by
    rw [Matrix.mul_sub,Matrix.trace_sub,←Matrix.mul_assoc,hc.symm.eq,
      Matrix.mul_assoc,Matrix.trace_mul_comm S,Matrix.mul_assoc,sub_self]
  rw [show S=totalSz R from rfl,h,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left (Complex.ofReal_ne_zero.mpr hr)

/-- Apply the same disjoint-end estimate as in ImpxIXBoundary.end_limits,
keeping the product of the two one-point functions. -/
theorem end_zero (h : BergamaschiChen (linkTemperature b z Δ))
    (hp : Side false P) (hq : Side true Q) (hg : Grade P r) (hr : r ≠ 0) :
    Tendsto (fun R => mean (freeExponent b z Δ R) (P R * Q R)) atTop (𝓝 0) := by
  obtain ⟨C,g,_,_,_,hC,hγ,_,_,_,hc,_⟩ := h
  have hcorr := hc _ (nearby_links b z Δ).self_of_nhds
  unfold Side at hp
  obtain ⟨k,hk,hp,hq⟩ := ((eventually_gt_atTop 0).and (hp.and (right_eq hq))).exists
  let H := freeExponent b z Δ
  have hd : Tendsto (fun n => mean (H n) (P n*Q n)-mean (H n) (P n)*mean (H n) (Q n))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => n-k-k+1) atTop atTop := by
      refine tendsto_atTop.2 (fun a => ?_)
      filter_upwards [eventually_ge_atTop (a+2*k)] with n hn
      omega
    refine squeeze_zero_norm' ?_ ((exp_decay (C*‖P k‖*‖Q k‖) hγ).comp ht)
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    have h1 : OnPrefix k (P n)ᴴ ∧ ‖(P n)ᴴ‖ ≤ ‖P k‖ := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
      rw [hp]
      change OnPrefix k (join false _ (1:Product.Physical m))ᴴ ∧ _
      rw [join_adjoint,conjTranspose_one]
      refine ⟨⟨m,rfl,(P k)ᴴ,rfl⟩,?_⟩
      rw [Matrix.l2_opNorm_conjTranspose]
      exact (norm_join false (P k) (1:Product.Physical m)).trans_eq (by rw [norm_one,mul_one])
    have h2 : OnSuffix (n-k) (Q n) ∧ ‖Q n‖ ≤ ‖Q k‖ := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ n by omega)
      rw [hq,Nat.add_sub_cancel]
      exact ⟨⟨k,rfl,Q k,rfl⟩,(norm_join false (1:Product.Physical m) (Q k)).trans_eq
        (by rw [norm_one,one_mul])⟩
    have hc' := hcorr n k (n-k) hk (by omega) (by omega) _ _ h1.1 h2.1
    rw [Gibbs.connected,conjTranspose_conjTranspose] at hc'
    refine hc'.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1.2 hC.le) h2.2
      (norm_nonneg _) (by positivity)
  refine hd.congr' ?_
  filter_upwards [zero_mean hg hr b z Δ] with n hn
  simp only [H,hn,zero_mul,sub_zero]

theorem Related.zero (h : BergamaschiChen (linkTemperature b z Δ)) (v : Fin d → ℂ)
    (he : Related α A B) :
    Tendsto (fun R => eval (freeExponent b z Δ) v R (A R) -
          eval (freeExponent b z Δ) v R (B R)) atTop (𝓝 0) := by
  induction he with
  | elem P Q r w hp hq hg =>
    by_cases h₀ : r = 0
    · simp [h₀,scale_zero]
    have ht := end_zero h hp hq hg h₀
    simp only [eval_atom]
    exact (show _ from by
      have ha := (ht.const_mul (∑ i, v i * diagonal (scale α r w) i i)).sub
        (ht.const_mul (∑ i, v i * diagonal w i i))
      simpa only [mul_zero,sub_zero] using ha)
  | add _ _ i j =>
    simp only [Pi.add_apply,map_add,add_sub_add_comm]
    simpa only [add_zero] using i.add j
  | smul _ a i =>
    simp only [Pi.smul_apply,map_smul,smul_eq_mul,←mul_sub]
    simpa only [mul_zero] using i.const_mul a
  | congr _ ha hb i =>
    refine i.congr' ?_
    filter_upwards [ha,hb] with n h₁ h₂
    rw [h₁,h₂]

#print axioms zero_mean
#print axioms end_zero
#print axioms Related.zero
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
