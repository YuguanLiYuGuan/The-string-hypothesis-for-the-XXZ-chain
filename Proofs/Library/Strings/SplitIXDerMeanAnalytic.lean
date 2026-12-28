import StringsIX.SplitIXDerMean
import AnnalsGibbs.Inversion
import Mathlib.Analysis.Complex.Liouville

/-! A finite cover by discs takes a bound on pointwise absolute means to
a bound valid on the whole compact set, without any restriction on the
rate. Use the local disc estimates in AnnalsGibbs/UniformMean.lean
and the Cauchy estimate in Mathlib.Analysis.Complex.Liouville. -/
noncomputable section
namespace XXZ.StringsIX.SplitIX
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000

open Metric XXZ.AnnalsGibbs.Inversion

variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] {w : Prob.Weights ι}
  {U : Set ℂ} {F G : Sigma ι → ℂ → ℂ}


/-- A submean estimate which also applies at the slower rate in eq:split. -/
theorem InMean.of_bound (hu : IsOpen U) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (F ⟨L,i⟩) U)
    (hm : ∀ᶠ L in atTop, ∀ z ∈ U, ∑ i, w.p L i * ‖F ⟨L,i⟩ z‖ ≤ b L) :
    InMean w U F := by
  intro K hku hk ε hε
  choose r hr hd using fun x : K =>
    Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (hku x.property))
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover
    (fun x : K => ball x.val (r x/2)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos (hr _))⟩)
  have ht := hb.const_mul ((s.card:ℝ)*2)
  rw [mul_zero] at ht
  filter_upwards [hf,hm,ht.eventually (gt_mem_nhds hε)] with L hL hL' hε'
  let m (x : K) := majorant (w.p L) (fun i => F ⟨L,i⟩) x.val (r x)
  have hF (x : K) (i : ι L) := (hL i).mono (hd x)
  have hn (x : K) (i : ι L) : 0 ≤ m x i :=
    (mul_nonneg (w.pos L i) (norm_nonneg _)).trans
      (majorant_controls (w.pos L) (hr x) (hF x) (mem_ball_self (half_pos (hr x))) i)
  refine ⟨fun i => ∑ x ∈ s, m x i,fun i => Finset.sum_nonneg fun x _ => hn x i,?_,
    fun i z hz => ?_⟩
  · calc
      _ = ∑ x ∈ s, ∑ i, m x i := Finset.sum_comm
      _ ≤ ∑ _x ∈ s, 2*b L :=
        Finset.sum_le_sum fun x _ => disc_mean (hr x) (hF x)
          (fun z hz => hL' z (hd x (sphere_subset_closedBall hz)))
      _ = (s.card:ℝ)*2*b L := by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
      _ < ε := hε'
  obtain ⟨x,hx,hb'⟩ := mem_iUnion₂.mp (hs hz)
  exact (majorant_controls (w.pos L) (hr x) (hF x) hb' i).trans
    (Finset.single_le_sum (f := fun y => m y i) (fun y _ => hn y i) hx)

theorem InMean.of_control (hu : IsOpen U) {γ : ℝ}
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (F ⟨L,i⟩) U)
    (hm : Control w.p (fun L i => F ⟨L,i⟩) U γ) : InMean w U F := by
  obtain ⟨hγ,⟨C,h⟩,_⟩ := hm
  have ht : Tendsto (fun L : ℕ => Real.exp (-γ * L)) atTop (𝓝 0) := by
    simpa only [mul_comm (-γ),Real.exp_nat_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-γ)).le
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ)))
  have ht' := ht.const_mul C
  rw [mul_zero] at ht'
  exact InMean.of_bound hu ht' hf h

theorem InMean.derivative (h : InMean w U F) (hu : IsOpen U)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (F ⟨L,i⟩) U) :
    InMean w U (fun n => deriv (F n)) := by
  intro K hku hk ε hε
  obtain ⟨δ,hδ,hKδ⟩ := hk.exists_cthickening_subset_open hu hku
  filter_upwards [h _ hKδ hk.cthickening _ (mul_pos hε hδ),hf] with L hL hF
  obtain ⟨a,ha,hs,hm⟩ := hL
  refine ⟨fun i => a i/δ,fun i => div_nonneg (ha i) hδ.le,?_,fun i z hz => ?_⟩
  · rw [← Finset.sum_div]
    exact (div_lt_iff₀ hδ).mpr hs
  let f := fun x => (w.p L i : ℂ) * F ⟨L,i⟩ x
  have h₀ : DifferentiableOn ℂ f U := (differentiableOn_const (w.p L i:ℂ)).mul (hF i)
  have h₁ := (closedBall_subset_cthickening hz δ).trans hKδ
  have h₂ : ∀ x ∈ sphere z δ, ‖f x‖ ≤ a i := by
    intro x hx
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (w.pos L i)]
    exact hm i x (closedBall_subset_cthickening hz δ (sphere_subset_closedBall hx))
  have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    (h₀.diffContOnCl_ball h₁) h₂
  unfold f at he
  rwa [deriv_const_mul_field,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (w.pos L i)] at he


#print axioms XXZ.StringsIX.SplitIX.InMean.of_bound
#print axioms XXZ.StringsIX.SplitIX.InMean.of_control
#print axioms XXZ.StringsIX.SplitIX.InMean.derivative
end XXZ.StringsIX.SplitIX
end
