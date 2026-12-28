import XXZ.PhaseThreePrimitiveCompanion
import XXZ.PhaseThreePrimitiveSum
import XXZ.PhaseThreePrimitivePoint

/-! Step 20 (6) in the -Z/2 normalization. At -1 the punctured limit
is evaluated using the companion supplied by (F). No Baxter value at
the endpoint is cancelled. -/

noncomputable section
open Filter Polynomial Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused
open Step37 WronskianFusionEndpoint

variable {n : ℕ} {z : ℂ}

theorem good_near_endpoint (p : Line n) : ∀ᶠ z in 𝓝[≠] (-1:ℂ), GoodPoint p z := by
  have ht : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] (-1)) (𝓝 1) := by
    simpa using (continuous_norm.continuousAt.continuousWithinAt
      (s := {(-1:ℂ)}ᶜ) (x := (-1:ℂ))).tendsto
  have hr := ht.const_mul ‖p.q‖
  rw [mul_one] at hr
  filter_upwards [ht.eventually (lt_mem_nhds p.q_lt),
    hr.eventually (gt_mem_nhds p.q_lt),
    eventually_ne_nhdsWithin (by norm_num : (-1:ℂ) ≠ 1),self_mem_nhdsWithin] with w hl hr hp hm
  exact goodPoint_of_norm p hp hm hl hr

private theorem probe_eq (q : ℂ) (h i : ℕ) (z : ℂ) :
    probe q (expIndex h i) z = q^(-((2*h:ℕ):ℤ)+2*(i:ℤ))*z := by
  rw [probe,expIndex,show 2*((i:ℤ)-h) = -((2*h:ℕ):ℤ)+2*(i:ℤ) by omega]

private theorem odd_eq (q : ℂ) (h i : ℕ) (z : ℂ) :
    oddProbe q h i z = q^(-((2*h:ℕ):ℤ)+2*(i:ℤ)-1)*z := by
  rw [oddProbe,probe,expIndex,show 2*((i:ℤ)-h) = -((2*h:ℕ):ℤ)+2*(i:ℤ) by omega]

private theorem row_eq (p : Line n) (h i : ℕ) (z : ℂ) :
    row (2*n) p.q (FcWronskian.A n p.w) h i z =
      -2 * vValue p (-((2*h:ℕ):ℤ)+2*(i:ℤ)) z := by
  rw [WronskianFusionEndpoint.row,probe_eq,odd_eq,odd_eq,show -((2*h:ℕ):ℤ)+2*((i+1:ℕ):ℤ)-1 =
      -((2*h:ℕ):ℤ)+2*(i:ℤ)+1 by omega]
  let x := p.q^(-((2*h:ℕ):ℤ)+2*(i:ℤ))*z
  have hx : (x-1)^(2*(2*n)+1) = -(1-x)^(2*(2*n)+1) := by
    rw [show x-1 = -(1-x) by ring,pow_succ,pow_mul,neg_sq,← pow_mul,pow_succ]
    ring
  rw [hx,add_comm x 1]
  simp only [vValue,Line.baxter,div_eq_mul_inv,mul_inv_rev,x]
  ring

theorem value_on_ordinary (p : Line n) (h : ℕ) (hz : GoodPoint p z)
    (ho : ordinary p.q (FcWronskian.A n p.w) h z) :
    value p (2*h) z = (-(p.q^((2*h+1)*(2*n)))/2) *
      fusionSum (2*n) p.q (FcWronskian.A n p.w) h z := by
  have hm : ∀ i : ℕ, i ≤ 2*h+1 →
      p.baxter (p.q^(-((2*h:ℕ):ℤ)+2*(i:ℤ)-1)*z) ≠ 0 := by
    intro i hi
    rw [← odd_eq]
    exact ho.2 i (mem_range.mpr (by omega))
  rw [value_sum hz (2*h) hm,ite_eq_left (even_two_mul h),fusionSum,
    odd_eq,odd_eq,show -((2*h:ℕ):ℤ)+2*((2*h+1:ℕ):ℤ)-1 = ((2*h:ℕ):ℤ)+1 by omega]
  simp only [row_eq,Line.baxter,Nat.cast_zero,mul_zero,add_zero,← Finset.mul_sum]
  ring

theorem value_endpoint (p : Line n) (h : ℕ) :
    Tendsto (value p (2*h)) (𝓝[≠] (-1)) (𝓝 (2*(p.baxter (-(p.q^(2*h+1))))^2)) := by
  have ha := (FcWronskian.A_leading n p.w).1.ne_zero
  have hv := tendsto_fusionSum p.q_ne p.q_lt ha (physical_wronskian p)
    (fun _ hx => baxter_reciprocal p hx) h
  have ht := hv.const_mul (-(p.q^((2*h+1)*(2*n)))/2)
  have he : p.q^(2*(h:ℤ)+1) = p.q^(2*h+1) := by
    rw [← zpow_natCast p.q (2*h+1)]
    push_cast
    rfl
  rw [zpow_neg,he] at ht
  have hc : (-(p.q^((2*h+1)*(2*n)))/2) *
      (-4*((p.q^(2*h+1))⁻¹)^(2*n)*(p.baxter (-(p.q^(2*h+1))))^2) =
      2*(p.baxter (-(p.q^(2*h+1))))^2 := by
    rw [pow_mul p.q (2*h+1),inv_pow]
    field_simp [p.q_ne]
    norm_num
  unfold Line.baxter at hc
  rw [hc] at ht
  apply ht.congr'
  filter_upwards [good_near_endpoint p,eventually_ordinary p.q_ne ha h] with z hz ho
  exact (value_on_ordinary p h hz ho).symm

end XXZ.Step61.Fixed.Comparison.Fused
