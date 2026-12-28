import AnnalsGibbs.ClaudeTBAPairs
import AnnalsGibbs.ClaudeTBAImpL

/-!
Close pairs of positions of two types at an irrational angle (13c_distinct.tex:216-232), with Lemma 6.4 in place of the
hypothesis on the level sets of T_j/T_k in `Pairs.close_pairs_irrational` and `Pairs.close_psi_irrational`.  The input
`Imp.Impurity` contains Lemma 6.3 with the formulas (6.7), (6.9), (6.10) and the first formula of (6.11);
for the finite chain it is proved in the bridge module `ImpFinal`.
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Pairs

/-- **0 < α < 1/2 irrational.**  Two distinct rows j ≠ k of the infinite table and phases with P_L'/n_L → T_j, R_L'/n_L → T_k
uniformly on [u,v]: the number of pairs of positions within ε_L = o(1/n_L) is o(n_L). -/
theorem close_pairs_easyPlane {ι : Type*} {F : Filter ι} {n ε : ι → ℝ} {u v b z : ℝ} {j k : ℕ} {α : ℝ} {Z : ℕ → ℝ → ℂ → ℂ}
    (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (hZ : Imp.Impurity α z Z) (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k)
    {P R : ι → ℝ → ℝ} (hn : Tendsto n F atTop) (hP : Phases F n P (Plane.TE α b z j) u v)
    (hR : Phases F n R (Plane.TE α b z k) u v) (hε : Tendsto (fun L => n L * ε L) F (𝓝 0)) :
    (∀ᶠ L in F, (Close (Pos (P L) u v) (Pos (R L) u v) (ε L)).Finite) ∧
      Tendsto (fun L => ((Close (Pos (P L) u v) (Pos (R L) u v) (ε L)).ncard : ℝ) / n L) F (𝓝 0) :=
  close_pairs_irrational h0 h hi hj hk (fun c => Imp.ratio_finite_easyPlane h0 h hi hZ hj hk hjk c u v) hn hP hR hε

section Psi
open Raw Lim Asg Har Axis Ang Plane
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {F G : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {x₁ x₂ τ δ : ℝ} {ε : ℕ → ℝ}

/-- **0 < α < 1/2 irrational, the positions of Ψ_U.**  `close_psi_irrational` for two distinct rows j ≠ k with `Imp.Impurity` in
place of the hypothesis on the level sets of T_j/T_k. -/
theorem close_psi_easyPlane {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/2) (hi : Irrational α) (b z : ℝ) {Z : ℕ → ℝ → ℂ → ℂ}
    (hZd : Imp.Impurity α z Z) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp ⊤ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k)
    (hτ : 0 < τ) (hx : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      (arcsO (row α j).u (row α j).v) (Rect x₁ x₂ (hgtO α j) τ) (F L ω)}) atTop (𝓝 0))
    (hZ' : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      (arcsO (row α k).u (row α k).v) (Rect x₁ x₂ (hgtO α k) τ) (G L ω)}) atTop (𝓝 0))
    (hε : Tendsto (fun L => ((e.r * L : ℕ) : ℝ) * ε L) atTop (𝓝 0)) (hδ : 0 < δ) :
    let A := fun L ω => Close
      (PosPsi (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α j).u (row α j).v) x₁ x₂ (hgtO α j))
      (PosPsi (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (G L ω) (row α k).u (row α k).v) x₁ x₂ (hgtO α k))
      (ε L)
    Tendsto (fun L => P L {ω | ¬ ((A L ω).Finite ∧ ((A L ω).ncard : ℝ) ≤ δ * (e.r * L : ℕ))}) atTop (𝓝 0) :=
  close_psi_irrational P hα hα' hi b z hI hI0 hId e r hr hν h315 hj hk
    (fun c => Imp.ratio_finite_easyPlane hα hα' hi hZd hj hk hjk c x₁ x₂) hτ hx hZ hZ' hε hδ
end Psi

end XXZ.AnnalsGibbs.TBA.Pairs
end
