import XXZ.PhaseThreeTangentFormula

noncomputable section
open Filter Polynomial Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor.RowDiff
open FusionPhysicalFrozenRows Comparison
open FusionPhysicalFrozenGrid (left above)
open FusionPhysicalFrozenHoleCounts (level)
open FusionPhysicalFrozenAllColumns (Data)

variable {n : ℕ} {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}
    {p p' : ℕ → Line n} {δ : ℕ → ℂ} {D : ℕ → ℂ[X]}

theorem tangent_W (dat : Data n f b) (h : Pair p p' f b δ D)
    (r : ℕ) (active : ∃ i, (r:ℤ) ≤ f i)
    (vanish : ∀ e : ℕ, r < e → D e = 0)
    {R S : ℂ[X]}
    (hR : D r = C (left f b r) * X^(above f r) * R * level f b ((r:ℤ)+2))
    (hS : ∀ z : ℂ, z ≠ 0 → S.eval z = z^(ShapeData.O f b r).card * R.eval z⁻¹) :
    (occ (ShapeData.O f b r))^2 ∣ (if Even (r+1) then 1+X else 1) *
      (X^(FusionPhysicalFrozenGrid.gridSize f (r+1))*S-R) := by
  let c (i : ℕ) : ℂ := ((p i).q^(FusionPhysicalFrozenShift.height f (r+1)))⁻¹ * (δ i)⁻¹
  have hp := Fused.sign_diff_limit p p' h.small h.small' (r+1) c (leading f b D r) (by
    filter_upwards [h.limit dat.nz r active (vanish _ (by omega))] with z hl
    apply hl.congr'
    filter_upwards with i
    unfold c
    ring)
  have hv := leading_formula dat r (vanish _ (by omega)) hR hS
  have hd := tangent_dvd (ε := decide (Even (r+1))) (R := R) (S := S)
    (d := FusionPhysicalFrozenGrid.gridSize f (r+1)) (O := ShapeData.O f b r)
    (by rw [ShapeData.constant dat]; exact one_ne_zero) hp (adjust f r) (by simpa using hv)
  simpa using hd

end XXZ.Step61.Fixed.Anchor.RowDiff
