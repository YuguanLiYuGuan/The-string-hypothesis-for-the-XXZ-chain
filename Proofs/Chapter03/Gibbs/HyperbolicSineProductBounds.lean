import AnnalsGibbs.FuseVIIProduct
import AnnalsGibbs.ShiftResult

/-! Lemma 3.1 with the distance to πℤ and the sign in (cond).
The width may vary, and the norm and decay use a single constant. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1700000
variable {n d : ℕ}

open Filter WithLp Inversion Inversion.Reorder
open scoped Topology MatrixOrder ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm ScalarQuotient

variable {T Z : Type} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace Z] [CompactSpace Z] {M : ℕ}
  {coupling z Δ gL gR : Z → ℝ} {b : Bool} {a r y : T → ℝ}


theorem admissible_width {m : ℕ} (hm : 0 < m) {α x δ : ℝ}
    (hp : ∀ k : ℕ, 0 < k → k ≤ m →
      0 < Real.cos (MetricForm.Line.phase b) * Real.sin (k*α) * Real.sin (((m+1-k:ℕ):ℝ)*α))
    (hw : ∀ k : ℕ, 0 < k → k ≤ m → ∀ j : ℤ, δ ≤ |k*α-j*Real.pi|)
    (hy : |x| < δ) : Admissible m b α x := by
  refine ⟨hm,?_,?_⟩
  · intro j hj
    have e := hp (j+1) (Nat.succ_pos _) hj
    rw [Nat.cast_succ, Nat.add_sub_add_right] at e
    have hsign : Real.cos (MetricForm.Line.phase b) = parity b := by cases b <;> simp [MetricForm.Line.phase,parity]
    exact hsign ▸ e
  · intro k hk hkm v hv he
    obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp he
    have g := hw k hk hkm j
    rw [hj,show (k:ℝ)*α - (v + k*α) = -v by ring,abs_neg] at g
    exact (not_le.mpr hy) (g.trans hv)

theorem hyperbolic_bounds (hb : Continuous coupling) (hz : Continuous z) (hΔ : Continuous Δ)
    (ha : Continuous a) (hx : Continuous r) (hy : Continuous y)
    {δ : T → ℝ}
    (hp : ∀ t, ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (MetricForm.Line.phase b) * Real.sin (k*a t) * Real.sin (((M+2-k:ℕ):ℝ)*a t))
    (hw : ∀ t, ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ t ≤ |k*a t-j*Real.pi|)
    (hs : ∀ t, |y t| < δ t) (hne : ∀ t, r t ≠ 0) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ t,
      let η := anisotropy (a t)
      let v := point (M+1) b (a t) (r t) (y t)
      (∀ n (x y : Bits n) (c : ℂ), action (M+1) η v x y (c • 1) =
        ((1 : Physical n) x y) • (c • (1:EndSpace (M+1)))) ∧
      (∀ n (p : Equiv.Perm (Fin n)) (i j k l : Fin (M+2)) (u w : Coord (M+1)),
        ‖Product.U M η v p i j k l‖ + ‖ScalarQuotient.entry (M+1) η v p u w‖ ≤ C) ∧
      ∀ s (l d k : ℕ) (dir o : Bool) (i j : Coord (M+1)),
        let A := ScalarQuotient.entry (M+1) η v (order o d) i j
        let R := root (freeExponent (coupling s) (z s) (Δ s))
        freeNorm R (insertAt dir l k A) + freeNorm R (insertAt dir l k A)ᴴ ≤
          C * Real.exp (-γ*d) := by
  have had (t : T) := admissible_width (b:=b) (Nat.succ_pos M) (hp t) (hw t) (hs t)
  obtain ⟨B,hB,hu⟩ := interior_compact ha hx hy had hne
  obtain ⟨F,γ,hF,hγ,hf⟩ := free_decay hb hz hΔ ha hx hy had hne
  refine ⟨max B F,γ,hB.trans_le (le_max_left _ _),hγ,fun t => ⟨?_,?_,?_⟩⟩
  · exact fun _ x y c => scalar_invariant (scalar_ne_point _ _ _ _ (hne t)) x y c
  · exact fun n p i j k l u w => (hu t n p i j k l u w).trans (le_max_left _ _)
  · exact fun s l d k dir o i j => (hf t s l d k dir o i j).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

#print axioms admissible_width
#print axioms hyperbolic_bounds
end XXZ.AnnalsGibbs.Gibbs.Bond
end
