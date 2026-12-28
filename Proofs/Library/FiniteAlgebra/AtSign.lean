import XXZ.PhaseThreeAtSignRegular
import XXZ.PhaseThreePrimitiveSumPhysical

/-! For the recursive fused value the agreement with P/D first holds away
from the finitely many shifted Baxter roots. In the open annulus we
pass through these roots by continuity of the recursion. At a protected
sign we instead use the punctured limit. -/
noncomputable section
open Filter Polynomial Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused.AtSign
open FusionPhysicalAnnulus Step37
variable {n j : ℕ} {z : ℂ} {p : Line n}

theorem P_ordinary (hg : GoodPoint p z) (ho : Ordinary p.q (A₀ p) j z) :
    (P p j).eval z = (D p.q j).eval z * value p j z := by
  have h (i : ℕ) (hi : i ≤ j+1) :
      p.baxter (p.q^(-(j:ℤ)+2*(i:ℤ)-1)*z) ≠ 0 := by
    rw [show -(j:ℤ)+2*(i:ℤ) = idx j i by unfold idx; ring]
    exact ho.2 i (mem_range.mpr (by omega))
  have huv : (U j).eval z = if Even j then 1+z else 1 := by
    unfold U
    split <;> simp
  rw [P_eval p ho,value_sum hg j h,huv,show -(j:ℤ)-1 = -(edge j) by unfold edge; ring]
  simp only [vValue_eq,← mul_sum,show ∀ i : ℕ, -(j:ℤ)+2*(i:ℤ) = 2*(i:ℤ)-j by intro i; omega,
    FusionWidePhysical.W,Line.baxter,A₀,edge]
  ring

theorem P_annulus (j : ℕ) (hg : GoodPoint p z)
    (hi : ‖p.q‖ < ‖z‖) (hi' : ‖p.q‖ * ‖z‖ < 1) :
    (P p j).eval z = (D p.q j).eval z * value p j z := by
  have hc : Tendsto (fun y => (P p j).eval y) (𝓝[≠] z) (𝓝 ((P p j).eval z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((P p j).continuous.tendsto z)
  apply tendsto_nhds_unique hc
  have hd := ((D p.q j).continuous.continuousAt.mul (continuous_value j (p := p) fun a _ => hg a)).tendsto
  apply (tendsto_nhdsWithin_of_tendsto_nhds hd).congr'
  filter_upwards [near_ordinary p j hi hi'] with y hy
  exact (P_ordinary hy.1 hy.2).symm

theorem value_annulus (j : ℕ) (hg : GoodPoint p z)
    (hi : ‖p.q‖ < ‖z‖) (hi' : ‖p.q‖ * ‖z‖ < 1) :
    value p j z = (P p j).eval z / (D p.q j).eval z := by
  have hn : (D p.q j).eval z ≠ 0 := by
    rw [D,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact den_ne p.q_ne (by rw [add_comm]; exact (hg (idx j i)).1)
  rw [eq_div_iff hn,mul_comm,P_annulus j hg hi hi']

theorem Sign.limit (hs : Sign j z) (p : Line n) :
    Tendsto (value p j) (𝓝[≠] z) (𝓝 0) := by
  have h : ‖z‖ = 1 := by rcases hs with rfl|⟨_,rfl⟩ <;> simp
  have h₁ : ‖p.q‖ < ‖z‖ := by rw [h]; exact p.q_lt
  have h₂ : ‖p.q‖*‖z‖ < 1 := by rw [h,mul_one]; exact p.q_lt
  have hc := ((P p j).continuous.tendsto z).div ((D p.q j).continuous.tendsto z) (hs.D_ne p)
  rw [hs.P_zero p,zero_div] at hc
  apply (tendsto_nhdsWithin_of_tendsto_nhds hc).congr'
  filter_upwards [near_ordinary p j h₁ h₂] with y hy
  have hn : (D p.q j).eval y ≠ 0 := by
    rw [D,eval_prod]
    exact prod_ne_zero_iff.mpr fun i h => den_ne p.q_ne (hy.2.1 i h)
  exact (div_eq_iff hn).mpr ((P_ordinary hy.1 hy.2).trans (mul_comm _ _))

theorem Sign.odd_value (hs : Sign j z) (p : Line n) (ho : Odd j) :
    value p j z = 0 :=
  tendsto_nhds_unique (hs.odd_continuous p ho).continuousWithinAt.tendsto (hs.limit p)

end XXZ.Step61.Fixed.Comparison.Fused.AtSign

/-! Step 20 endpoint specialization of the bounded-degree polynomial.
The finite exceptional set in the hypothesis may contain both signs.
We add their known zero values before interpolation. -/
namespace XXZ.Step61.Fixed.Comparison.Fused
open AtSign
variable {n : ℕ}

private theorem interp {j r d : ℕ} {F : ℂ → ℂ} (R : ℕ → ℂ[X])
    (hd : ∀ i, (R i).natDegree ≤ d)
    (hz : ∀ z, Sign j z → ∀ i, (R i).eval z = 0)
    (ht : ∀ᶠ z in cofinite, Tendsto (fun i => (R i).eval z) atTop (𝓝 (z^r * F z))) :
    ∃ B : ℂ[X], (∀ᶠ z in cofinite, B.eval z = z^r * F z) ∧
      B.eval 1 = 0 ∧ (Odd j → B.eval (-1) = 0) := by
  classical
  let G (z : ℂ) := if Sign j z then 0 else z^r * F z
  let S := {z : ℂ | Tendsto (fun i => (R i).eval z) atTop (𝓝 (G z))}
  have hs {z : ℂ} (h : Sign j z) : z ∈ S := by
    change Tendsto (fun i => (R i).eval z) atTop (𝓝 (G z))
    simp only [hz z h,G,h,↓reduceIte]
    exact tendsto_const_nhds
  have hc : ∀ᶠ z in cofinite, z ∈ S := by
    filter_upwards [ht] with z hl
    by_cases h : Sign j z
    · exact hs h
    · change Tendsto (fun i => (R i).eval z) atTop (𝓝 (G z))
      simpa only [G,h,↓reduceIte] using hl
  have hinf : S.Infinite := Set.infinite_iff_frequently_cofinite.mpr hc.frequently
  obtain ⟨B,hB⟩ := FusionFrozenPolynomialLimit.interpolate
    (F := G) (l := atTop) hinf (Eventually.of_forall hd) (fun _ h => h)
  refine ⟨B,?_,?_,fun ho => ?_⟩
  · filter_upwards [hc,eventually_cofinite_ne 1,eventually_cofinite_ne (-1)] with z h hp hm
    have hn : ¬ Sign j z := by rintro (e|⟨_,e⟩); exact hp e; exact hm e
    exact (hB z h).trans (ite_eq_right hn)
  · have h : Sign j 1 := Or.inl rfl
    exact (hB _ (hs h)).trans (ite_eq_left h)
  · have h : Sign j (-1) := Or.inr ⟨ho,rfl⟩
    exact (hB _ (hs h)).trans (ite_eq_left h)

theorem sign_limit (p : ℕ → Line n)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (j : ℕ) (c : ℕ → ℂ) (F : ℂ → ℂ)
    (ht : ∀ᶠ z in cofinite, Tendsto (fun i => c i * value (p i) j z) atTop (𝓝 (F z))) :
    ∃ (B : ℂ[X]) (r : ℕ), (∀ᶠ z in cofinite, B.eval z = z^r * F z) ∧
      B.eval 1 = 0 ∧ (Odd j → B.eval (-1) = 0) := by
  let R (i : ℕ) := C (c i) * P (p i) j
  have hd (i : ℕ) : (R i).natDegree ≤ (2+(j+1)) + (2*n+2*n) :=
    (natDegree_C_mul_le ..).trans (P_degree (p i) j)
  suffices ∃ B : ℂ[X], (∀ᶠ z in cofinite, B.eval z = z^offsetD j * F z) ∧
      B.eval 1 = 0 ∧ (Odd j → B.eval (-1) = 0) by
    obtain ⟨B,hB⟩ := this
    exact ⟨B,_,hB⟩
  apply interp R hd
  · intro z hs i
    simp only [R,eval_mul,hs.P_zero,mul_zero]
  · filter_upwards [ht,eventually_cofinite_ne 0,eventually_cofinite_ne 1,
      eventually_cofinite_ne (-1)] with z hl hz hp hm
    apply ((D_limit hq j z).mul hl).congr'
    filter_upwards [AtSign.eventually_regular hq hz hp hm] with i hi
    simp only [R,eval_mul,eval_C,P_annulus j hi.1 hi.2.1 hi.2.2]
    ring

theorem sign_diff_limit (p p' : ℕ → Line n)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (hq' : Tendsto (fun i => (p' i).q) atTop (𝓝 0))
    (j : ℕ) (c : ℕ → ℂ) (F : ℂ → ℂ)
    (ht : ∀ᶠ z in cofinite, Tendsto
      (fun i => c i * (value (p i) j z - value (p' i) j z)) atTop (𝓝 (F z))) :
    ∃ (B : ℂ[X]) (r : ℕ), ∀ᶠ z in cofinite, B.eval z = z^r * F z := by
  let R (i : ℕ) := C (c i) *
    (P (p i) j * D (p' i).q j - P (p' i) j * D (p i).q j)
  have hd (i) : (R i).natDegree ≤ ((2+(j+1)) + (2*n+2*n)) + (j+1) :=
    (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans
      (max_le (natDegree_mul_le_of_le (P_degree _ _) (degree_D _ _))
        (natDegree_mul_le_of_le (P_degree _ _) (degree_D _ _))))
  have hz (z : ℂ) (h : Sign j z) (i : ℕ) : (R i).eval z = 0 := by
    simp only [R,eval_mul,eval_sub,h.P_zero,zero_mul,sub_zero,mul_zero]
  have hl : ∀ᶠ z in cofinite, Tendsto (fun i => (R i).eval z) atTop
      (𝓝 (z^(offsetD j + offsetD j)*F z)) := by
    filter_upwards [ht,eventually_cofinite_ne 0,eventually_cofinite_ne 1,
      eventually_cofinite_ne (-1)] with z ht hz hp hm
    rw [pow_add]
    apply (((D_limit hq j z).mul (D_limit hq' j z)).mul ht).congr'
    filter_upwards [AtSign.eventually_regular hq hz hp hm,
      AtSign.eventually_regular hq' hz hp hm] with i a b
    simp only [R,eval_mul,eval_sub,eval_C,P_annulus j a.1 a.2.1 a.2.2,P_annulus j b.1 b.2.1 b.2.2]
    ring
  obtain ⟨B,hB,_⟩ := interp R hd hz hl
  exact ⟨B,_,hB⟩

end XXZ.Step61.Fixed.Comparison.Fused
