import XXZ.PhaseThreeAtSignEndpoint
import XXZ.PhaseThreePrimitivePoint

/-! Regularity away from the scalar poles of the fusion recursion. -/
noncomputable section
open Filter Polynomial Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused.AtSign
open FusionPhysicalAnnulus Step37
variable {n j : ℕ} {z : ℂ} {p : Line n}

theorem continuous_value (j : ℕ)
    (hg : ∀ a : ℤ, a%2 = (j:ℤ)%2 → 1+p.q^a*z ≠ 0 ∧ 1-p.q^a*z ≠ 0) : ContinuousAt (value p j) z := by
  have bc (a : ℤ) (ha : a%2 = (j:ℤ)%2) : ContinuousAt (bValue p a) z := by
    unfold bValue
    fun_prop (disch := exact (hg a ha).1)
  have ic (a : ℤ) (ha : a%2 = (j:ℤ)%2) : ContinuousAt (invValue p a) z := by
    unfold invValue
    fun_prop (disch := exact (hg a ha).2)
  have uc (a : ℤ) (ha : (a-1)%2 = (j:ℤ)%2) : ContinuousAt (uValue p a) z := by
    unfold uValue Line.transfer
    fun_prop (disch := first | exact (hg (a-1) ha).1 | exact (hg (a+1) (by omega)).1)
  have pc (l : ℤ) (hl : l%2 = (j:ℤ)%2) (k : ℕ) : ContinuousAt (fun y => pairValue p l y k) z := by
    induction k with
    | zero =>
      simp only [pairValue]
      exact (bc l hl).prodMk continuousAt_const
    | succ k ih =>
      let a := l+2*(k:ℤ)
      simp only [pairValue]
      have ha : a%2 = (j:ℤ)%2 := by unfold a; omega
      exact ((ic a ha).mul (((uc (a+1) (by omega)).mul ih.fst).sub
        ((bc (a+2) (by omega)).mul ih.snd))).prodMk ih.fst
  have hc : ContinuousAt (fun y : ℂ => if Even j then 1+y else 1) z := by
    by_cases he : Even j <;> simp only [he,↓reduceIte] <;> fun_prop
  exact (hc.mul (continuousAt_const (y := p.q^((j+1)*(2*n))))).mul (pc (-(j:ℤ)) (by omega) j).fst

theorem near_ordinary (p : Line n) (j : ℕ)
    (hi : ‖p.q‖ < ‖z‖) (hi' : ‖p.q‖ * ‖z‖ < 1) :
    ∀ᶠ y in 𝓝[≠] z, GoodPoint p y ∧ Ordinary p.q (A₀ p) j y := by
  have ht : Tendsto (fun y => ‖y‖) (𝓝[≠] z) (𝓝 ‖z‖) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_norm.tendsto z)
  have hr : ∀ᶠ y in cofinite, ∀ i ∈ range (j+2), (A₀ p).eval (p.q^(idx j i-1)*y) ≠ 0 := by
    apply (eventually_all_finset _).mpr
    intro i _
    have hA : A₀ p ≠ 0 := (FcWronskian.A_leading n p.w).1.ne_zero
    have inj : Function.Injective (fun y => p.q^(idx j i-1)*y) :=
      fun _ _ e => mul_left_cancel₀ (zpow_ne_zero _ p.q_ne) e
    exact ((Polynomial.finite_setOfPred_isRoot hA).preimage inj.injOn).eventually_cofinite_notMem
  filter_upwards [ht.eventually (lt_mem_nhds hi),
      (ht.const_mul ‖p.q‖).eventually (gt_mem_nhds hi'),
      (eventually_cofinite_ne 1).filter_mono (nhdsNE_le_cofinite z),
      (eventually_cofinite_ne (-1)).filter_mono (nhdsNE_le_cofinite z),
      hr.filter_mono (nhdsNE_le_cofinite z)] with y h h' hp hm hr
  have hg := goodPoint_of_norm p hp hm h h'
  exact ⟨hg,fun i _ => by rw [add_comm]; exact (hg (idx j i)).1,hr⟩

theorem Sign.odd_continuous (hs : Sign j z) (p : Line n) (ho : Odd j) :
    ContinuousAt (value p j) z := by
  apply continuous_value
  intro a ha
  have h : ‖z‖ = 1 := by rcases hs with rfl|⟨_,rfl⟩ <;> simp
  have ne : ‖p.q^a*z‖ ≠ 1 := by
    rw [norm_mul,norm_zpow,h,mul_one]
    intro eq
    have he := (zpow_eq_one_iff_right₀ (norm_nonneg p.q) p.q_lt.ne).mp eq
    obtain ⟨k,hk⟩ := ho
    omega
  constructor
  · intro e
    have hx : p.q^a*z = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e)
    exact ne (by rw [hx,norm_neg,norm_one])
  · intro e
    exact ne (by rw [← sub_eq_zero.mp e,norm_one])

theorem eventually_regular {p : ℕ → Line n}
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0)) (hz : z ≠ 0) (hp : z ≠ 1) (hm : z ≠ -1) :
    ∀ᶠ i in atTop, GoodPoint (p i) z ∧ ‖(p i).q‖ < ‖z‖ ∧ ‖(p i).q‖*‖z‖ < 1 := by
  have h := hq.norm
  rw [norm_zero] at h
  have h' := h.mul_const ‖z‖
  rw [zero_mul] at h'
  filter_upwards [h.eventually (gt_mem_nhds (norm_pos_iff.mpr hz)),
    h'.eventually (gt_mem_nhds zero_lt_one)] with i hi hi'
  exact ⟨goodPoint_of_norm (p i) hp hm hi hi',hi,hi'⟩

end XXZ.Step61.Fixed.Comparison.Fused.AtSign
