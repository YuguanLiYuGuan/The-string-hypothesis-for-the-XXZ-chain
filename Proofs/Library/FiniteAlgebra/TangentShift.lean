import XXZ.PhaseThreeTangentJet

/-! For positive shifts apply the quotient rule to normalized Baxter
evaluations at the adjacent heights. For the central summand use the
reciprocal identity, so both required evaluations are at height one. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor.RowDiff
open FusionPhysicalFrozenRows Comparison
variable {n : ℕ} {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}
    {p p' : ℕ → Line n} {δ : ℕ → ℂ} {D : ℕ → Polynomial ℂ}


def V (p : Line n) (e : ℤ) (z : ℂ) :=
  FusionWidePhysical.V (2*n) p.q (Step37.FcWronskian.A n p.w) e z

def scaledV (p : Line n) (f : Fin (2*n) → ℤ) (j : ℕ) (e : ℤ) (z : ℂ) :=
  p.q ^ FusionPhysicalFrozenRows.weight f j * V p e z

private theorem scaled_pos (x : Line n) (f : Fin (2*n) → ℤ) (r : ℕ) (z : ℂ) :
    scaledV x f (r+1) (r+1:ℕ) z =
      (2*(x.q^(r+1)*z-1)^(2*(2*n)+1)/(x.q^(r+1)*z+1)) /
        (atShift x f r z * atShift x f (r+2) z) := by
  simp only [scaledV,FusionPhysicalFrozenRows.weight,V,FusionWidePhysical.V,
    show ((r+1:ℕ):ℤ)-1 = (r:ℤ) by omega,show ((r+1:ℕ):ℤ)+1=((r+2:ℕ):ℤ) by omega,
    atShift,Line.baxter,zpow_add₀ x.q_ne (order f r),zpow_natCast,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem Pair.positive (h : Pair p p' f b δ D) (nz : ∀ i, b i ≠ 0) (r : ℕ) :
    ∀ᶠ z in cofinite,
    Jet atTop δ (fun i => scaledV (p i) f (r+1) (r+1:ℕ) z)
      (fun i => scaledV (p' i) f (r+1) (r+1:ℕ) z)
      (-2/(layer f b r z*layer f b (r+2:ℕ) z))
      ((2*((D r).eval z*layer f b (r+2:ℕ) z+layer f b r z*(D (r+2)).eval z)) /
        ((layer f b r z*layer f b (r+2:ℕ) z)*(layer f b r z*layer f b (r+2:ℕ) z))) := by
  filter_upwards [h.evaluations r,h.evaluations (r+2),Fused.admissible_cofinite b] with z hl hu hz
  have t : Tendsto (fun i => (p i).q^(r+1)*z) atTop (𝓝 0) := by
    simpa using (h.small.pow (r+1)).mul_const z
  have tn : Tendsto (fun i =>
      2*((p i).q^(r+1)*z-1)^(2*(2*n)+1)/((p i).q^(r+1)*z+1)) atTop (𝓝 (-2)) := by
    have hv := (((t.sub_const 1).pow (2*(2*n)+1)).const_mul 2).div
      (t.add_const 1) (by norm_num)
    have ho : (-1:ℂ)^(2*(2*n)+1) = -1 := by rw [pow_succ,pow_mul]; norm_num
    simp only [zero_sub,ho,zero_add,div_one,mul_neg_one] at hv
    exact hv
  have ne : layer f b r z * layer f b (r+2:ℕ) z ≠ 0 :=
    mul_ne_zero (Fused.admissible_layer hz.1 nz _) (Fused.admissible_layer hz.1 nz _)
  have hn := (Jet.diagonal (δ := δ) tn).div (hl.mul hu) ne
  simp only [zero_mul,zero_sub,neg_mul,neg_neg] at hn
  apply hn.congr
  · filter_upwards with i
    rw [scaled_pos]
  · filter_upwards with i
    rw [scaled_pos,← h.same]

private theorem scaled_center (x : Line n) (f : Fin (2*n) → ℤ) (z : ℂ) (hz : z ≠ 0) :
    x.q^(order f 1 + order f 1 - (2*n:ℕ)) * V x 0 z =
      (2*(z-1)^(2*(2*n)+1)/((z+1)*z^(2*n))) /
        (atShift x f 1 z⁻¹ * atShift x f 1 z) := by
  have r := Fused.baxter_reciprocal x (mul_ne_zero (inv_ne_zero x.q_ne) hz)
  simp only [mul_inv_rev,inv_inv,mul_pow,inv_pow,mul_comm z⁻¹ x.q] at r
  unfold Line.baxter at r
  simp only [V,FusionWidePhysical.V,zpow_zero,one_mul,zero_sub,zero_add,zpow_neg,
    zpow_one,r,atShift,Line.baxter,Nat.cast_one,zpow_sub₀ x.q_ne,zpow_add₀ x.q_ne,
    zpow_natCast,div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp [x.q_ne]

theorem Pair.center (h : Pair p p' f b δ D) (nz : ∀ i, b i ≠ 0) :
    ∀ᶠ z in cofinite, ∃ v w, Jet atTop δ
      (fun i => (p i).q^(order f 1 + order f 1 - (2*n:ℕ)) * V (p i) 0 z)
      (fun i => (p' i).q^(order f 1 + order f 1 - (2*n:ℕ)) * V (p' i) 0 z) v w := by
  filter_upwards [h.evaluations 1,cofinite_inv.eventually (h.evaluations 1),
    Fused.admissible_cofinite b] with z hr hl hz
  have hn : layer f b (1:ℕ) z⁻¹ * layer f b (1:ℕ) z ≠ 0 :=
    mul_ne_zero (Fused.admissible_layer hz.2 nz _) (Fused.admissible_layer hz.1 nz _)
  have tn := Jet.diagonal (l := atTop) (δ := δ) (tendsto_const_nhds
    (x := 2*(z-1)^(2*(2*n)+1)/((z+1)*z^(2*n))))
  exact ⟨_,_,(tn.div (hl.mul hr) hn).congr
    (Eventually.of_forall fun i => (scaled_center (p i) f z hz.1.1).symm)
    (Eventually.of_forall fun i => (scaled_center (p' i) f z hz.1.1).symm)⟩

end XXZ.Step61.Fixed.Anchor.RowDiff
