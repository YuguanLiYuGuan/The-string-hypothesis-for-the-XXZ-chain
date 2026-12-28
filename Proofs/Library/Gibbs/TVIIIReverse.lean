import AnnalsGibbs.TVIIITrace

/-! The change from subsets to spin coordinates preserves products.
Use commutativity of the open transfer matrices before this change. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Q.Generic Q.Generic.ABA Q.Generic.ABA.Open

variable (e : Ends)

theorem basic_comm (L : ℕ) (v₁ v₂ : ℂ) : Commute (e.basic L v₁) (e.basic L v₂) := by
  have h := tau_commute (List.nodup_finRange L) (fun j => List.mem_finRange j) e.η 0
    (ratio e.α e.plus) (ratio e.α e.minus) v₁ v₂
  change e.basic L v₁ * e.basic L v₂ = e.basic L v₂ * e.basic L v₁
  rw [basic,basic,← Energy.spin_mul,← Energy.spin_mul,h.eq]

variable {v : ℂ}

/-- For fixed w the initial matrices commute with τ(w). In the induction
step only the basic transfer matrix at the next shift is new. -/
theorem basic_fused_comm_of_right (hv : v.re ≠ 0) (L i : ℕ)
    (h : ∀ m, e.lower L v (i+m+1) • e.fused L v i (m+2) =
      e.fused L v i (m+1) * e.basic L (e.u v (i+m+1)) -
        e.upper L v (i+m+1) • e.fused L v i m)
    (w : ℂ) (m : ℕ) : Commute (e.basic L w) (e.fused L v i m) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [e.fused_zero]
    exact (Commute.one_right _).smul_right _
  | one =>
    apply (Commute.smul_right_iff₀ (e.lower_ne hv L i)).mp
    rw [(e.initial hv L i).2]
    exact (e.basic_comm L _ _).smul_right _
  | more m h₀ h₁ =>
    apply (Commute.smul_right_iff₀ (e.lower_ne hv L (i+m+1))).mp
    rw [h m]
    exact (h₁.mul_right (e.basic_comm L _ _)).sub_right (h₀.smul_right _)

theorem step_of_right (hv : v.re ≠ 0) (L i : ℕ)
    (h : ∀ m, e.lower L v (i+m+1) • e.fused L v i (m+2) =
      e.fused L v i (m+1) * e.basic L (e.u v (i+m+1)) -
        e.upper L v (i+m+1) • e.fused L v i m)
    (m : ℕ) : e.Step L v i m := by
  rw [Step,(e.basic_fused_comm_of_right hv L i h (e.u v (i+m+1)) (m+1)).eq]
  exact h m

#print axioms basic_comm
#print axioms basic_fused_comm_of_right
#print axioms step_of_right
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
