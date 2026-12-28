import XXZ.PhaseThreePairs

/-! Step 60 finitebranch §1. The invariant rational function has
numerator divisible by every power up to X^(2n). Prove this one
coefficient at a time, by continuity at v=0. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step60.Fusion
open Step37 FcWronskian

theorem s_ne_dense (η : ℂ) : Dense {v : ℂ | sinh (v+η) ≠ 0} := by
  have h := dense_eval (2*η) X X_ne_zero
  simpa [s,sq_eq_zero_iff] using h

def shiftRelation (m : ℕ) (η : ℂ) (F : ℂ[X]) : Prop :=
  ∀ u : ℂ, sinh u ≠ 0 → sinh (u+η) ≠ 0 →
    (s u)^m * F.eval (s (u+η)) = (s (u+η))^m * F.eval (s u)

theorem shift_divisible {η : ℂ} (hn : sinh η ≠ 0)
    (m : ℕ) (F : ℂ[X]) (h : shiftRelation m η F) : X^m ∣ F := by
  induction m generalizing F with
  | zero => simp
  | succ m ih =>
    have hi : Dense {u : ℂ | sinh u ≠ 0} := by simpa using s_ne_dense 0
    have hv : ∀ᶠ u in 𝓝 (0:ℂ), sinh (u+η) ≠ 0 :=
      (show ContinuousAt (fun u => sinh (u+η)) 0 by fun_prop).eventually_ne (by simpa using hn)
    have eq : s 0 ^ (m+1) * F.eval (s (0+η)) =
        s (0+η) ^ (m+1) * F.eval (s 0) := by
      have ha : ContinuousAt (fun u => s u ^ (m+1)*F.eval (s (u+η))) 0 := by unfold s;fun_prop
      have hb : ContinuousAt (fun u => s (u+η) ^ (m+1)*F.eval (s u)) 0 := by unfold s;fun_prop
      exact tendsto_nhds_unique_of_frequently_eq ha.tendsto hb.tendsto
        (((mem_closure_iff_frequently.mp (hi 0)).and_eventually hv).mono fun u hu =>
          h u hu.1 hu.2)
    have hd : X ∣ F := by
      simp only [s,zero_add,sinh_zero,zero_pow (by decide : 2 ≠ 0),
        zero_pow (Nat.succ_ne_zero _),zero_mul] at eq
      rw [X_dvd_iff,coeff_zero_eq_eval_zero]
      exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ (pow_ne_zero _ hn))
    obtain ⟨G,rfl⟩ := hd
    have hG : shiftRelation m η G := by
      intro u hu he
      have H := h u hu he
      rw [eval_mul,eval_X,eval_mul,eval_X,pow_succ,pow_succ] at H
      apply mul_left_cancel₀ (mul_ne_zero (show s u ≠ 0 from pow_ne_zero _ hu)
        (show s (u+η) ≠ 0 from pow_ne_zero _ he))
      linear_combination H
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih G hG)

theorem shift_zero {η : ℂ} {F : ℂ[X]} {m : ℕ} (hn : sinh η ≠ 0)
    (hd : F.natDegree < m) (h : shiftRelation m η F) : F = 0 := by
  by_contra hF
  exact hd.not_ge (by simpa using natDegree_le_of_dvd (shift_divisible hn m F h) hF)

end XXZ.Step60.Fusion

