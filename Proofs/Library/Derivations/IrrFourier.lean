import AnnalsGibbs.ClaudeTBAConv
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Step 1. The majorant in a reached row is a probability density.
Compute its characteristic function by the convolution recursion and use
Mathlib's tightness theorem for characteristic functions (Rémy Degenne). -/
noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Plane

namespace IrrCompact

variable {α : ℝ} {a : ℕ → ℝ}

theorem den_mj (h0 : 0 < α) (h2 : α ≤ 1/2) (j : ℕ) : Den (mj h0 h2 j).fn :=
  ⟨(mj h0 h2 j).fn.continuous, (mj h0 h2 j).integrable, BInt.nonneg_iff.mp (mj_nonneg h0 h2 j),
    bdC α, fun x => mj_apply_le h0 h2 j x⟩

theorem mj_first (h0 : 0 < α) (h2 : α ≤ 1/2) (k : ℝ) :
    charFun (dens (mj h0 h2 1).fn) k = ((Ch (1-2*α) k / Ch (1-α) k : ℝ) : ℂ) := by
  have h := charFun_kM (show 0 ≤ 1-2*α by linarith) (show 1-2*α < 1-α by linarith) k
  rw [kM_of (by linarith) (by linarith)] at h
  exact h

theorem mj_next (h0 : 0 < α) (h2 : α ≤ 1/2) (n : ℕ) (hc : 0 < (row α (n+2)).c) (k : ℝ) :
    charFun (dens (mj h0 h2 (n+2)).fn) k =
      ((Ch (row α (n+2)).d k / Ch (row α (n+2)).A k : ℝ) : ℂ) *
        charFun (dens (mj h0 h2 (n+1)).fn) k := by
  have := (den_mj h0 h2 (n+1)).finite
  have e : dens (mj h0 h2 (n+2)).fn =
      kM (row α (n+2)).d (row α (n+2)).A ∗ dens (mj h0 h2 (n+1)).fn :=
    (conv_dens (den_mj h0 h2 (n+1)) _).symm
  rw [e, charFun_conv, charFun_kM (row_d_nonneg h2 _) (by unfold Step.d; linarith)]

theorem mj_prob (h0 : 0 < α) (h2 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j)
    (hr : (j:ℕ∞) ≤ len α) : IsProbabilityMeasure (dens (mj h0 h2 j).fn) := by
  have h (n : ℕ) (hn : n < j) : charFun (dens (mj h0 h2 (n+1)).fn) 0 = 1 := by
    induction n with
    | zero => rw [mj_first]; simp [Ch]
    | succ n ih =>
      have hc := (((isLen_len h0 h2).adm hj hr).inv (n+2) (by omega)).c_pos
      rw [mj_next h0 h2 n hc, ih (by omega)]
      simp [Ch]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have he := h n (Nat.lt_succ_self n)
  rw [charFun_zero] at he
  have := (den_mj h0 h2 (n+1)).finite
  exact isProbabilityMeasure_iff_real.mpr (by exact_mod_cast he)

theorem ratio {u v : ℕ → ℝ} {u₀ v₀ k : ℝ}
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => ((Ch (u n) k / Ch (v n) k : ℝ) : ℂ)) atTop
      (𝓝 ((Ch u₀ k / Ch v₀ k : ℝ) : ℂ)) := by
  have hc : Continuous fun c => Ch c k := by unfold Ch; fun_prop
  have h := ((hc.tendsto _).comp hu).div ((hc.tendsto _).comp hv) (Ch_pos v₀ k).ne'
  exact (Complex.continuous_ofReal.tendsto _).comp h

theorem fourier_mj (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a atTop (𝓝 α)) {j : ℕ} (hj : 1 ≤ j) (k : ℝ) :
    Tendsto (fun n => charFun (dens (mj (ha0 n) (ha2 n) j).fn) k) atTop
      (𝓝 (charFun (dens (mj hL.pos hL.le_half j).fn) k)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  induction n with
  | zero =>
    simp_rw [mj_first]
    exact ratio ((ha.const_mul 2).const_sub 1) (ha.const_sub 1)
  | succ n ih =>
    have hs := hL.inf.row_stable hL.le_half ha ha2 (n+2)
    have hc := hL.inf.c_pos hL.pos hL.le_half (n+2)
    rw [mj_next hL.pos hL.le_half n hc]
    refine ((ratio (k := k) (hL.inf.d_tendsto hL.le_half ha ha2 (n+2)) hs.2.1).mul
      (ih (by omega))).congr' ?_
    filter_upwards [hs.2.2.eventually (Ioi_mem_nhds hc)] with m hm
    exact (mj_next (ha0 m) (ha2 m) n hm k).symm

theorem row_reached (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a atTop (𝓝 α)) (j : ℕ) : ∀ᶠ n in atTop, (j:ℕ∞) < len (a n) := by
  filter_upwards [(Filter.eventually_all_finite (Set.finite_Iic j)).mpr
    (fun i _ => hL.inf.agree hL.le_half ha ha2 i)] with n hn
  exact lt_len (isLen_len (ha0 n) (ha2 n)) fun i _ h => (hn i h).d_pos

theorem tight_mj (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a atTop (𝓝 α)) {j : ℕ} (hj : 1 ≤ j) :
    ∃ μ : ℕ → Measure ℝ, IsTightMeasureSet (range μ) ∧
      ∀ᶠ n in atTop, μ n = dens (mj (ha0 n) (ha2 n) j).fn := by
  let μ₀ := dens (mj hL.pos hL.le_half j).fn
  let μ := fun n => if (j:ℕ∞) < len (a n) then dens (mj (ha0 n) (ha2 n) j).fn else μ₀
  have hp : IsProbabilityMeasure μ₀ := mj_prob hL.pos hL.le_half hj (by rw [← hL.eq_len]; exact le_top)
  have : ∀ n, IsProbabilityMeasure (μ n) := by
    intro n
    unfold μ
    split_ifs with h
    · exact mj_prob (ha0 n) (ha2 n) hj h.le
    · exact hp
  have he : ∀ᶠ n in atTop, μ n = dens (mj (ha0 n) (ha2 n) j).fn :=
    (row_reached hL ha0 ha2 ha j).mono fun n hn => ite_eq_left hn
  refine ⟨μ, isTightMeasureSet_of_tendsto_charFun (f := charFun μ₀)
    (by fun_prop) (fun k => (fourier_mj hL ha0 ha2 ha hj k).congr' ?_), he⟩
  filter_upwards [he] with n hn using by rw [hn]

#print axioms den_mj
#print axioms mj_prob
#print axioms fourier_mj
#print axioms tight_mj
end IrrCompact
end XXZ.AnnalsGibbs.TBA.Plane
end
