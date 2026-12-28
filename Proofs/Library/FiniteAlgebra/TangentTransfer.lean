import XXZ.PhaseThreeTangentTransferLimit
import XXZ.PhaseThreeTangentFormula

/-! Interpolation of the active transfer tests at -1. In the divided
difference, both of the higher Baxter variations are zero. For the
undifferenced transfer one needs a further active height to discard
the right summand of the TQ relation. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor.RowDiff
open FusionPhysicalFrozenRows Comparison
variable {n : ℕ} {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}
    {p p' : ℕ → Line n} {δ : ℕ → ℂ} {D : ℕ → Polynomial ℂ}


open Polynomial
open FusionPhysicalFrozenGrid (above)
open FusionPhysicalFrozenHoleCounts (level)
open FusionPhysicalFrozenShift (height)

def layerPoly (f : Fin (2*n) → ℤ) (b : Fin (2*n) → ℂ) (r : ℕ) :=
  X^(above f r) * level f b r

theorem layerPoly_eval (s : Sheet p) (r : ℕ) (z : ℂ) :
    (layerPoly s.f s.b r).eval z = layer s.f s.b r z := by
  rw [layerPoly,eval_mul,eval_pow,eval_X,layer_eval s.data]

private theorem regular (s : Sheet p) (r : ℕ) :
    ∀ᶠ z in cofinite, (layerPoly s.f s.b r).eval z ≠ 0 := by
  filter_upwards [Fused.admissible_cofinite s.b] with z hz
  rw [layerPoly_eval s]
  exact Fused.admissible_layer hz.1 s.nz _

theorem transfer_diff (s : Sheet p) (h : Marked p p' s.f s.b δ D)
    (r : ℕ) (_active : 0 < height s.f r) (vanish : ∀ e : ℕ, r < e → D e = 0) :
    ∃ Y : ℂ[X], D r = Y * (X^(above s.f ((r:ℤ)+2)) * level s.f s.b ((r:ℤ)+2)) ∧
      Tendsto (fun i =>
        (Fused.scaledT s.f (p i) (r+1) - Fused.scaledT s.f (p' i) (r+1)) / δ i)
        atTop (𝓝 (Y.eval (-1))) := by
  let P (i : ℕ) := C ((δ i)⁻¹) * (transferPoly s.f (p i) r - transferPoly s.f (p' i) r)
  have hd (i) : (P i).natDegree ≤ 2*(2*n)+2 :=
    (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans
      (max_le (transferPoly_degree ..) (transferPoly_degree ..)))
  have eq (i : ℕ) (z : ℂ) : (P i).eval z =
      ((transferPoly s.f (p i) r).eval z - (transferPoly s.f (p' i) r).eval z) / δ i := by
    unfold P
    rw [eval_mul,eval_C,eval_sub,div_eq_mul_inv,mul_comm]
  have lim := h.toPair.difference s.nz r vanish
  obtain ⟨Y,hY,ht⟩ := interpolate_end (V := D r) hd (regular s (r+2)) (by
    simpa only [eq,layerPoly_eval s] using lim)
  refine ⟨Y,?_,?_⟩
  · simpa [layerPoly] using hY
  · simpa only [eq,transferPoly_end] using ht

theorem transfer_ne (s : Sheet p) (h : Marked p p' s.f s.b δ D)
    (r : ℕ) (_active : 0 < height s.f r) (active' : 0 < height s.f (r+1))
    (free : -1 ∉ ShapeData.O s.f s.b r) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun i => Fused.scaledT s.f (p' i) (r+1)) atTop (𝓝 c) := by
  obtain ⟨Y,hY,ht⟩ := interpolate_end (P := fun i => transferPoly s.f (p' i) r)
    (V := layerPoly s.f s.b r) (fun i => transferPoly_degree ..) (regular s (r+2)) (by
      filter_upwards [h.toPair.transfer s.nz r] with z hz
      simpa only [layerPoly_eval s,extra_zero s.f r active',zero_mul,add_zero] using hz.right)
  refine ⟨Y.eval (-1),?_,by simpa only [transferPoly_end] using ht⟩
  unfold layerPoly at hY
  rw [level_split s.data,mul_comm (level s.f s.b (r+2:ℕ)),← mul_assoc,← mul_assoc] at hY
  have np : level s.f s.b (r+2:ℕ) ≠ 0 := by
    rw [FusionPhysicalFrozenColumnRoots.of_marks]
    exact (FusionPhysicalFrozenColumnRoots.monic _).ne_zero
  have e := congrArg (eval (-1)) (mul_right_cancel₀ np hY)
  rw [eval_mul,eval_mul,eval_pow,eval_X] at e
  have hn : (occ (ShapeData.O s.f s.b r)).eval (-1) ≠ 0 := mt (occ_eval _ _).mp free
  exact left_ne_zero_of_mul (e ▸ mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0)) hn)

end XXZ.Step61.Fixed.Anchor.RowDiff
