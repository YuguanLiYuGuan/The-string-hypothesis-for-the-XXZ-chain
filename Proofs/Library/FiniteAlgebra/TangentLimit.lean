import XXZ.PhaseThreeTangentInterior
import XXZ.PhaseThreeFrozenShift
import XXZ.PhaseThreeAtSign

/-! The active-row divided difference of the actual transfer expression. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor.RowDiff
open FusionPhysicalFrozenRows Comparison
variable {n : ℕ} {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}
    {p p' : ℕ → Line n} {δ : ℕ → ℂ} {D : ℕ → Polynomial ℂ}


open FusionPhysicalFrozenShift (height order_height)

theorem Pair.small' (h : Pair p p' f b δ D) :
    Tendsto (fun i => (p' i).q) atTop (𝓝 0) :=
  h.small.congr' (Eventually.of_forall h.same)

def factorW (n j : ℕ) (z : ℂ) :=
  (-2:ℂ)⁻¹ * z^(2*n) * (if Even j then 1+z else 1)

def productW (p : Line n) (f : Fin (2*n) → ℤ) (j : ℕ) (z : ℂ) :=
  factorW n j z * atShift p f (j+1) z⁻¹ * atShift p f (j+1) z * scaledW p f j z

private theorem scaled_value (a : Line n) (f : Fin (2*n) → ℤ) (j : ℕ) (z : ℂ)
    (hz : z ≠ 0) (hg : Fused.GoodPoint a z)
    (ho : ∀ i : ℕ, i ≤ j+1 → a.baxter (a.q^(-(j:ℤ)+2*(i:ℤ)-1)*z) ≠ 0) :
    Fused.value a j z / a.q^(height f j) = productW a f j z := by
  have hw : (a.q ^ height f j)⁻¹ =
      (a.q ^ order f ((j:ℤ)+1))⁻¹ * (a.q ^ order f ((j:ℤ)+1))⁻¹ *
        a.q ^ FusionPhysicalFrozenRows.weight f j := by
    rw [← zpow_natCast,← order_height,← zpow_neg,← zpow_neg,← zpow_add₀ a.q_ne,
      ← zpow_add₀ a.q_ne]
    congr 1
    unfold FusionPhysicalFrozenRows.weight
    ring
  have hp : a.q^((j:ℤ)+1) = a.q^(j+1) := by
    rw [zpow_add₀ a.q_ne,zpow_natCast,zpow_one,pow_succ]
  rw [Fused.value_eq_W hz hg j ho,div_eq_mul_inv,hw]
  simp only [productW,scaledW,scaledV,← Finset.mul_sum,V,FusionWidePhysical.W,
    atShift,factorW,Nat.cast_add,Nat.cast_one,hp,div_eq_mul_inv]
  ring

private theorem Pair.products (h : Pair p p' f b δ D) (nz : ∀ i, b i ≠ 0) (j : ℕ) :
    ∀ᶠ z in cofinite, ∀ᶠ i in atTop,
      Fused.value (p i) j z / (p i).q^(height f j) = productW (p i) f j z ∧
      Fused.value (p' i) j z / (p' i).q^(height f j) = productW (p' i) f j z := by
  filter_upwards [Fused.admissible_cofinite b,
    (eventually_all_finset (range (j+2))).mpr
      (fun k _ => h.nonzero nz (-(j:ℤ)+2*(k:ℤ)-1))] with z hz hn
  filter_upwards [Fused.AtSign.eventually_regular h.small hz.1.1 hz.1.2.1 hz.1.2.2.1,
    Fused.AtSign.eventually_regular h.small' hz.1.1 hz.1.2.1 hz.1.2.2.1,
    (eventually_all_finset _).mpr hn] with i hg hg' ho
  exact ⟨scaled_value _ _ _ _ hz.1.1 hg.1 (fun k hk => (ho k (mem_range.mpr (by omega))).1),
    scaled_value _ _ _ _ hz.1.1 hg'.1 (fun k hk => (ho k (mem_range.mpr (by omega))).2)⟩

def leading (f : Fin (2*n) → ℤ) (b : Fin (2*n) → ℂ) (D : ℕ → Polynomial ℂ) (r : ℕ) (z : ℂ) :=
  factorW n (r+1) z * layer f b (r+2:ℕ) z⁻¹ * layer f b (r+2:ℕ) z *
    (slope f b D r z - slope f b D r z⁻¹)

theorem Pair.limit (h : Pair p p' f b δ D) (nz : ∀ i, b i ≠ 0)
    (r : ℕ) (active : ∃ i, (r:ℤ) ≤ f i) (hd : D (r+2) = 0) :
    ∀ᶠ z in cofinite, Tendsto (fun i =>
      (Fused.value (p i) (r+1) z - Fused.value (p' i) (r+1) z) /
        (p i).q^(height f (r+1)) / δ i) atTop (𝓝 (leading f b D r z)) := by
  filter_upwards [h.products nz (r+1),h.evaluations (r+2),cofinite_inv.eventually (h.evaluations (r+2)),
    h.ends nz r active] with z hp hu hv hw
  have hc := Jet.diagonal (δ := δ) (l := atTop) (tendsto_const_nhds (x := factorW n (r+1) z))
  have hs := (((hc.mul hv).mul hu).mul hw).slope
  simp only [hd,Polynomial.eval_zero,zero_mul,mul_zero,add_zero,zero_add] at hs
  apply hs.congr'
  filter_upwards [hp] with i hi
  change (productW (p i) f (r+1) z - productW (p' i) f (r+1) z) / δ i = _
  rw [← hi.1,← hi.2,h.same i,← sub_div]

theorem tangent_W_zero (h : Pair p p' f b δ D) (nz : ∀ i, b i ≠ 0)
    (r : ℕ) (active : ∃ i, (r:ℤ) ≤ f i) (hd : D r = 0) (hd' : D (r+2) = 0) :
    ∀ᶠ z in cofinite, Tendsto (fun i =>
      (Fused.value (p i) (r+1) z - Fused.value (p' i) (r+1) z) /
        (p i).q^(height f (r+1)) / δ i) atTop (𝓝 0) := by
  simpa only [leading,slope,hd,hd',Polynomial.eval_zero,zero_mul,mul_zero,
    zero_add,zero_div,sub_self] using h.limit nz r active hd'

end XXZ.Step61.Fixed.Anchor.RowDiff
