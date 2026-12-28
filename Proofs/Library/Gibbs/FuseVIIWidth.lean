import AnnalsGibbs.StripVII

/-! Use the given width for both the ordinary and final levels.
Only the last quantum integer requires a case split. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA.Energy Filter
open Step61.Site.Fusion.Spin.MetricForm.Line Product.PassNorm
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 650000

variable (e : Ends) {M L : ℕ} {v : ℂ} {x : State L} {τ : ℂ → ℂ}


variable {T : Type} [TopologicalSpace T] [CompactSpace T] {b : Bool} {r y : T → ℝ}
  {U : Set ℂ} {w : U → T} {m : ℕ → ℕ}


theorem on_strip (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hα : 0 ≤ e.α) (hr : Continuous r) (hy : Continuous y)
    {δ : ℝ}
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (phase b) * Real.sin (k*e.α) * Real.sin (((M+2-k:ℕ):ℝ)*e.α))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*e.α-j*Real.pi|)
    (hyδ : ∀ t, |y t| < δ) (hne : ∀ t, r t ≠ 0)
    (ho : IsOpen U) (hw : Continuous w) (hv : ∀ z : U, e.strip M b r y (w z) = z)
    (hs : ∀ᶠ L in atTop, ∀ z ∈ U, e.SymmetricFusion L (M+2) z) :
    (∃ K : ℝ, ∀ t L, ‖e.pMatrix L M (e.strip M b r y t)‖ ≤ K) ∧
      ∃ B : Bases m, ∃ τ : Values m, e.Realization U M B τ ∧ ∃ γ : ℝ,
        Control (e.prob coupling B) (fun L i z => e.P L (M+2) (τ L i) z - 1) U γ := by
  have hη : Complex.sinh e.η ≠ 0 := by
    have h := hp 1 one_pos (Nat.succ_pos _)
    rw [η,mul_comm,Complex.sinh_mul_I,← Complex.ofReal_sin]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
    intro e
    simp [e] at h
  have had (t : T) := admissible_width (b:=b) (Nat.succ_pos M) hp hd (hyδ t)
  by_cases he : Real.sin ((M+2:ℝ)*e.α) = 0
  · obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp he
    have h0 : 0 ≤ (j:ℝ) := nonneg_of_mul_nonneg_left (hj.symm ▸
      (show 0 ≤ (M+2:ℝ)*e.α by positivity)) Real.pi_pos
    have hj' : (M+2:ℝ)*e.α = (j.toNat:ℝ)*Real.pi := by
      have hn : 0 ≤ j := by exact_mod_cast h0
      rw [← hj,← Int.cast_natCast,Int.toNat_of_nonneg hn]
    obtain ⟨c,B,τ,rB,γ,_,hB⟩ :=
      e.terminal hj' coupling hm hint hη hr hy had hne ho hw hv hs
    exact ⟨c,B,τ,rB,γ,hB⟩
  · apply e.ordinary coupling hm hint hη hr hy _ hne ho hw hv hs
    intro t
    refine ⟨?_,(had t).positive,(had t).shifted⟩
    intro k hk hkm
    by_cases hlt : k ≤ M+1
    · simpa using (had t).shifted k hk hlt 0 (by simp)
    · have eq : k = M+2 := by omega
      simpa [eq] using he

#print axioms on_strip
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
