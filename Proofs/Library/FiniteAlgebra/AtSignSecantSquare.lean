import XXZ.PhaseThreeAtSignSecant
import XXZ.PhaseThreeAtSign
import XXZ.PhaseThreePrimitivePole

/-! Endpoint separation at the real anchor. At an even row the
continued fused value is twice the square of the Baxter endpoint.
The common denominator depends only on q, so one interpolation of the
numerator difference reads this square at -1. -/
noncomputable section
open Filter Polynomial
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused
open FusionPhysicalFrozenShift AtSign
variable {n j : ℕ}

theorem AtSign.P_neg_one (p : Line n) (hj : Even j) :
    (P p j).eval (-1) =
      (D p.q j).eval (-1) * (2*(p.baxter (-(p.q^(j+1))))^2) := by
  obtain ⟨h,he⟩ := hj
  rw [← two_mul] at he
  subst j
  apply tendsto_nhds_unique (eval_near (P p (2*h)))
  apply ((eval_near _).mul (value_endpoint p h)).congr'
  filter_upwards [near_ordinary p (2*h) (z := -1)
    (by simpa using p.q_lt) (by simpa using p.q_lt)] with z hz
  exact (P_ordinary hz.1 hz.2).symm

namespace Endpoint

private theorem eval_neg {V : ℕ → ℂ[X]} {d : ℕ} (hd : ∀ i, (V i).natDegree ≤ d)
    (ht : ∀ᶠ z in cofinite, Tendsto (fun i => (V i).eval z) atTop (𝓝 0)) :
    Tendsto (fun i => (V i).eval (-1)) atTop (𝓝 0) := by
  let S := {z : ℂ | Tendsto (fun i => (V i).eval z) atTop (𝓝 0)}
  have hi : S.Infinite := Set.infinite_iff_frequently_cofinite.mpr ht.frequently
  have hl := atEndpoint_interp (P := V) (R := 0) hi (Eventually.of_forall hd)
    (fun z hz => by rw [eval_zero]; exact hz) 0
  simpa only [atEndpoint,coeff_zero_eq_eval_zero,eval_comp,eval_sub,eval_X,eval_one,zero_sub,eval_zero]
    using hl

private theorem square_identity (q a b d δ : ℂ) {H : ℕ} (he : Even H) :
    (q^H)⁻¹ * δ⁻¹ * (d*(2*a^2) - d*(2*b^2)) =
    ((a/q^(H/2) - b/q^(H/2))/δ) * ((a/q^(H/2) + b/q^(H/2))*2*d) := by
  have e : q^H = (q^(H/2))^2 := by
    rw [← pow_mul]
    congr 1
    obtain ⟨k,hk⟩ := he
    omega
  rw [e,← inv_pow]
  simp only [div_eq_mul_inv]
  ring

theorem difference_square (f : Fin (2*n) → ℤ) (p p' : Line n) (δ : ℂ)
    (hj : Even j) (he : Even (height f j)) (same : p.q = p'.q) :
    (C ((p.q^(height f j))⁻¹ * δ⁻¹) * (P p j - P p' j)).eval (-1) =
      ((tip f p j - tip f p' j) / δ) * ((tip f p j + tip f p' j)*2*(D p.q j).eval (-1)) := by
  rw [eval_mul,eval_C,eval_sub,P_neg_one p hj,P_neg_one p' hj,tip,tip,← same]
  exact square_identity _ _ _ _ _ he

end Endpoint

theorem square_to_tip (f : Fin (2*n) → ℤ) (p p' : ℕ → Line n) (δ : ℕ → ℂ)
    (j : ℕ) (hj : Even j) (he : Even (height f j))
    (same : ∀ i, (p i).q = (p' i).q)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    {u : ℂ} (hu : u ≠ 0)
    (ha : Tendsto (fun i => tip f (p i) j) atTop (𝓝 u))
    (hb : Tendsto (fun i => tip f (p' i) j) atTop (𝓝 u))
    (ht : ∀ᶠ z in cofinite, Tendsto (fun i =>
      (value (p i) j z - value (p' i) j z)/(p i).q^(height f j)/δ i) atTop (𝓝 0)) :
    Tendsto (tipDiff f p p' δ j) atTop (𝓝 0) := by
  let V (i : ℕ) := C (((p i).q^(height f j))⁻¹ * (δ i)⁻¹) * (P (p i) j - P (p' i) j)
  have hd (i : ℕ) : (V i).natDegree ≤ (2+(j+1)) + (2*n+2*n) :=
    (natDegree_C_mul_le ..).trans
      ((natDegree_sub_le ..).trans (max_le (P_degree _ _) (P_degree _ _)))
  have hq' : Tendsto (fun i => (p' i).q) atTop (𝓝 0) :=
    hq.congr' (Eventually.of_forall same)
  have hl : ∀ᶠ z in cofinite, Tendsto (fun i => (V i).eval z) atTop (𝓝 0) := by
    filter_upwards [ht,eventually_cofinite_ne 0,eventually_cofinite_ne 1,
      eventually_cofinite_ne (-1)] with z hz zn zp zm
    have h := (D_limit hq j z).mul hz
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [AtSign.eventually_regular hq zn zp zm,
      AtSign.eventually_regular hq' zn zp zm] with i a b
    simp only [V,eval_mul,eval_sub,eval_C,P_annulus j a.1 a.2.1 a.2.2,
      P_annulus j b.1 b.2.1 b.2.2,← same i,div_eq_mul_inv]
    ring
  have nu : u + u ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hu
  apply Endpoint.cancel_zero (((ha.add hb).mul_const 2).mul (D_limit hq j (-1)))
    (mul_ne_zero (mul_ne_zero nu two_ne_zero) (pow_ne_zero _ (by norm_num)))
  apply (Endpoint.eval_neg hd hl).congr'
  exact Eventually.of_forall fun i =>
    Endpoint.difference_square f (p i) (p' i) (δ i) hj he (same i)

end XXZ.Step61.Fixed.Comparison.Fused
