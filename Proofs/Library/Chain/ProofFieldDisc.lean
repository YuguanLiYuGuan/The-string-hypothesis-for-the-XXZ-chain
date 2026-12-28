import PairHalf

/-! Iterating the existing two-constants estimate for an arbitrary exponential growth rate. -/
noncomputable section
namespace XXZ.Annals55.Field
open Metric XXZ.AnnalsGibbs.Original
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem step {f : ℂ → ℂ} {z r B d : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hf : DifferentiableOn ℂ f (ball (z:ℂ) r))
    (hc : ∀ v ∈ ball (z:ℂ) r, ‖f v‖ ≤ B * Real.exp d)
    (ha : ∀ w ∈ ball z r, ‖f w‖ ≤ B * Real.exp (-3*d))
    {v : ℂ} (hv : v ∈ ball (z:ℂ) (r/34)) :
    ‖f v‖ ≤ B * Real.exp (-2*d) := by
  have aux {K : Type} [MetricSpace K] {v : K × K} {z : K} {r : ℝ}
      (h : v ∈ ball (z,z) r) : v.2 ∈ ball z r := by
    rw [mem_ball, Prod.dist_eq,max_lt_iff] at h
    exact h.2
  refine pair_propagate (b:=z) (z:=z) (r:=r) (f:=f ∘ Prod.snd) (v:=(v,v))
    hB hd (hf.comp (by fun_prop) (fun _ h => aux h))
    (fun _ h => hc _ (aux h)) (fun _ h => ha _ (aux h)) ?_
  simpa [mem_ball, Prod.dist_eq] using hv

private def level (δ : ℝ) (n : ℕ) := (n:ℝ)*(δ/2)-δ/2

private theorem iterate {z B δ : ℝ} {F : ℕ → ℂ → ℂ} (hB : 0 ≤ B) (hd : 0 < δ)
    (n : ℕ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ k, DifferentiableOn ℂ (F k) (ball (z:ℂ) r))
    (hc : ∀ k : ℕ, ∀ v ∈ ball (z:ℂ) r, ‖F k v‖ ≤ B * Real.exp (level δ n * k))
    (ha : ∀ k : ℕ, ∀ w ∈ ball z r, ‖F k w‖ ≤ B * Real.exp (-δ*k)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧
      ∀ k : ℕ, ∀ v ∈ ball (z:ℂ) ρ, ‖F k v‖ ≤ B * Real.exp (-(δ/2)*k) := by
  induction n generalizing r with
  | zero => exact ⟨r,hr,le_rfl, by simpa [level] using hc⟩
  | succ n ih =>
    let c := level δ (n+1)
    let d := (c+δ)/4
    have hc0 : 0 ≤ c := by
      unfold c level
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hd.le]
    have hd0 : 0 ≤ d := by unfold d; positivity
    have hstep : ∀ k : ℕ, ∀ v ∈ ball (z:ℂ) (r/34),
        ‖F k v‖ ≤ B * Real.exp (level δ n * k) := by
      intro k v hv
      have hh : ‖F k v‖ ≤ B * Real.exp ((c-d)*k) * Real.exp (-2*(d*k)) := by
        refine step (by positivity) (by positivity) (hf k) ?_ ?_ hv
        · intro u hu
          rw [mul_assoc,← Real.exp_add,show (c-d)*k+d*k=c*k by ring]
          exact hc k u hu
        · intro w hw
          rw [mul_assoc,← Real.exp_add,show (c-d)*k + -3*(d*k) = -δ*k by unfold d; ring]
          exact ha k w hw
      apply hh.trans
      rw [mul_assoc,←Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
      rw [show (c-d)*k + -2*(d*k)=(c-3*d)*k by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have he : level δ n = c-δ/2 := by unfold c level; push_cast; ring
      rw [he]
      unfold d
      linarith
    obtain ⟨ρ,hρ,hρ',h⟩ := ih (r:=r/34) (by positivity)
      (fun k => (hf k).mono (ball_subset_ball (by linarith))) hstep
      (fun k w hw => ha k w (ball_subset_ball (by linarith) hw))
    exact ⟨ρ,hρ,by linarith,h⟩

theorem shrink {z B M δ r : ℝ} {F : ℕ → ℂ → ℂ}
    (hB : 0 ≤ B) (hM : 0 < M) (hd : 0 < δ) (hr : 0 < r)
    (hf : ∀ k, DifferentiableOn ℂ (F k) (ball (z:ℂ) r))
    (hc : ∀ k : ℕ, ∀ v ∈ ball (z:ℂ) r, ‖F k v‖ ≤ B * M^k)
    (ha : ∀ k : ℕ, ∀ w ∈ ball z r, ‖F k w‖ ≤ B * Real.exp (-δ*k)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧
      ∀ k : ℕ, ∀ v ∈ ball (z:ℂ) ρ, ‖F k v‖ ≤ B * (Real.exp (-(δ/2)))^k := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.log M / (δ/2))
  have he : Real.log M ≤ level δ (m+1) := by
    unfold level
    push_cast
    linarith [(div_lt_iff₀ (by positivity : 0 < δ/2)).mp hm]
  have h : ∀ k : ℕ, ∀ v ∈ ball (z:ℂ) r, ‖F k v‖ ≤ B * Real.exp (level δ (m+1) * k) := by
    intro k v hv
    apply (hc k v hv).trans
    refine mul_le_mul_of_nonneg_left ?_ hB
    have hpow : M^k = Real.exp (Real.log M*k) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log hM]
    rw [hpow,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
  obtain ⟨ρ,hρ,hρ',hh⟩ := iterate hB hd (m+1) hr hf h ha
  refine ⟨ρ,hρ,hρ',fun k v hv => ?_⟩
  rw [← Real.exp_nat_mul,mul_comm (k:ℝ)]
  exact hh k v hv

#print axioms shrink
end XXZ.Annals55.Field
end
