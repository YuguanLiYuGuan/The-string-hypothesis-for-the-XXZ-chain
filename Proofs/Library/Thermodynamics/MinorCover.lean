import XXZ.PhaseFourMinorCauchy

/-! The number of intervals is independent of the chain length when
the window is fixed. Only the number k of geometric terms may grow. -/
noncomputable section
open Matrix Set
namespace XXZ.Step70.Volume.Series
variable {I J : Type}

def Decomp (A : Matrix I J ℂ) (r : ℕ) (s t e : ℝ) :=
  ∃ (W : Matrix I (Fin r) ℂ) (Z : Matrix (Fin r) J ℂ),
    Entry W s ∧ Entry Z t ∧ Entry (A-W*Z) e

theorem permute {A : Matrix I J ℂ} {r : ℕ} {s t ε : ℝ}
    {K : Type} [Fintype K] (h : Fintype.card K=r)
    (W : Matrix I K ℂ) (Z : Matrix K J ℂ)
    (hs : Entry W s) (ht : Entry Z t) (he : Entry (A-W*Z) ε) :
    Decomp A r s t ε := by
  let e : Fin r ≃ K := Fintype.equivOfCardEq (by simp [h])
  refine ⟨W.submatrix id e,Z.submatrix e id,fun i j => hs i (e j),
    fun i j => ht (e i) j,?_⟩
  have hh : W.submatrix id e*Z.submatrix e id=W*Z := by
    ext i j
    exact e.sum_comp fun k => W i k*Z k j
  rw [hh]
  exact he

theorem compact {s : Set ℂ} (hs : IsCompact s) {d : ℝ} (hd : 0 < d) :
    ∃ r : ℕ, ∀ {I J : Type} (x : I → ℂ) (y a : J → ℂ) (K : ℝ),
      (∀ i, x i ∈ s) → (∀ j c, c ∈ s → 2*d ≤ ‖y j - c‖) →
      (∀ j, ‖a j‖ ≤ K) → ∀ k : ℕ, Decomp (of (fun i j => a j/(y j-x i)))
        (r*k) 1 (K/d) ((1/2:ℝ)^k*(K/d)) := by
  classical
  obtain ⟨t,ht,hf,hc⟩ := hs.finite_cover_balls hd
  let _ := hf.fintype
  refine ⟨Fintype.card t,?_⟩
  intro I J x y a K hx hy ha k
  have hm (i : I) : ∃ u : t, ‖x i - u.val‖ ≤ d := by
    obtain ⟨c,hh,h'⟩ := mem_iUnion₂.mp (hc (hx i))
    exact ⟨⟨c,hh⟩,(show ‖x i - c‖ < d by simpa [Metric.mem_ball,dist_eq_norm] using h').le⟩
  choose p hp using hm
  have h₁ := fun (u : t) j => hy j u.val (ht u.property)
  refine permute (K:=t × Fin k) (by simp) (left x Subtype.val p d k)
    (right a y Subtype.val d k) (left_bound hd hp k) (right_bound hd h₁ ha k) ?_
  exact approx hd hp h₁ ha k

end XXZ.Step70.Volume.Series
end

