import XXZ.PhaseThreeTangentTransferPoly
import XXZ.PhaseThreePrimitiveInterpolate

/-! The quotient rule gives the difference of the normalized transfer
polynomials at a cofinite set of points. Interpolation extends the
polynomial limit to any prescribed point, including -1. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor.RowDiff
open FusionPhysicalFrozenRows Comparison
variable {n : ℕ} {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}
    {p p' : ℕ → Line n} {δ : ℕ → ℂ} {D : ℕ → Polynomial ℂ}


open Polynomial

theorem Pair.transfer (h : Pair p p' f b δ D) (nz : ∀ i, b i ≠ 0) (r : ℕ) :
    ∀ᶠ z in cofinite,
    let A := layer f b r z + extra f r * layer f b (r+4:ℕ) z
    let Δ := (D r).eval z + extra f r * (D (r+4)).eval z
    let B := layer f b (r+2:ℕ) z
    Jet atTop δ (fun i => (transferPoly f (p i) r).eval z)
      (fun i => (transferPoly f (p' i) r).eval z)
      (A / B) ((Δ*B-A*(D (r+2)).eval z)/(B*B)) := by
  filter_upwards [h.evaluations r,h.evaluations (r+2),h.evaluations (r+4),
    Fused.admissible_cofinite b] with z hlo hmid hhi hz
  have hn : layer f b (r+2:ℕ) z ≠ 0 := Fused.admissible_layer hz.1 nz _
  obtain ⟨hl,hr⟩ := transferFactors h r z
  have t := (((Jet.diagonal (δ := δ) hl).mul hlo).add
    ((Jet.diagonal (δ := δ) hr).mul hhi)).div hmid hn
  simp only [one_mul,zero_mul,zero_add] at t
  apply t.congr
  · filter_upwards [hmid.left.eventually_ne hn] with i hi
    rw [transferPoly_at _ _ _ _ hi]
  · filter_upwards [hmid.right.eventually_ne hn] with i hi
    rw [transferPoly_at _ _ _ _ hi,h.same]

theorem Pair.difference (h : Pair p p' f b δ D) (nz : ∀ i, b i ≠ 0)
    (r : ℕ) (vanish : ∀ e : ℕ, r < e → D e = 0) :
    ∀ᶠ z in cofinite, Tendsto (fun i =>
      ((transferPoly f (p i) r).eval z - (transferPoly f (p' i) r).eval z) / δ i)
      atTop (𝓝 ((D r).eval z / layer f b (r+2:ℕ) z)) := by
  filter_upwards [h.transfer nz r,Fused.admissible_cofinite b] with z ht hz
  have hn : layer f b (r+2:ℕ) z ≠ 0 := Fused.admissible_layer hz.1 nz _
  have hd := ht.slope
  simp only [vanish (r+4) (by omega),vanish (r+2) (by omega),eval_zero,mul_zero,
    add_zero,sub_zero,mul_div_mul_right _ _ hn] at hd
  exact hd


/-- The degree bound and pointwise convergence on a cofinite set give
one polynomial with the required value at the negative endpoint. -/
theorem interpolate_end {P : ℕ → ℂ[X]} {d : ℕ} {U V : ℂ[X]}
    (bound : ∀ i, (P i).natDegree ≤ d) (hn : ∀ᶠ z in cofinite, U.eval z ≠ 0)
    (lim : ∀ᶠ z in cofinite, Tendsto (fun i => (P i).eval z) atTop (𝓝 (V.eval z / U.eval z))) :
    ∃ Y : ℂ[X], V = Y * U ∧ Tendsto (fun i => (P i).eval (-1)) atTop (𝓝 (Y.eval (-1))) := by
  let S := {z : ℂ | U.eval z ≠ 0 ∧
    Tendsto (fun i => (P i).eval z) atTop (𝓝 (V.eval z / U.eval z))}
  have hs : S.Infinite := Set.infinite_iff_frequently_cofinite.mpr (hn.and lim).frequently
  have hd := Eventually.of_forall (f := atTop) bound
  obtain ⟨Y,hY⟩ := FusionFrozenPolynomialLimit.interpolate (H := P)
    (F := fun z => V.eval z / U.eval z) hs hd (fun _ h => h.2)
  refine ⟨Y,?_,?_⟩
  · apply eq_of_infinite_eval_eq
    apply hs.mono
    intro z hz
    simp only [Set.mem_ofPred_eq,eval_mul,hY z hz,div_mul_cancel₀ _ hz.1]
  · have hc := Fused.interp_limit (Q := Y) hs hd (fun z hz => by rw [hY z hz]; exact hz.2)
    let k := d + Y.natDegree + 1
    have ht := tendsto_finsetSum (range k)
      (fun j _ => (hc j).mul_const ((-1:ℂ)^j))
    rw [eval_eq_sum_range' (show Y.natDegree < k by unfold k; omega)]
    exact ht.congr' (hd.mono fun i hi =>
      (eval_eq_sum_range' (show (P i).natDegree < k by unfold k; omega) _).symm)

end XXZ.Step61.Fixed.Anchor.RowDiff
