import AnnalsGibbs.ShiftControl

/-! The comparison in ReorderPairSector and ReorderPairControl with a
linear loss instead of a square root. This still gives the same exponential
rate since the proof already allows a factor (L+1)² in the squared moment. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Matrix Finset WithLp
open scoped ComplexOrder
set_option maxHeartbeats 850000

variable {I : Type} [Fintype I] {L : ℕ} {p : I → ℝ} {x : I → State L}
    {S A : Product.Physical L} {q C B δ γ : ℝ}

theorem linear_moment (hC : 0 ≤ C) (hδ : 0 < δ) (hq : 0 < q)
    (hl : δ ≤ q * ((L:ℝ)+1))
    (h : ((C:ℂ) • (S * Sᴴ) - (q:ℂ) • density p x).PosSemidef)
    (ha : Real.sqrt (Product.weighted S A) ≤ B * Real.exp (-γ*L)) :
    ∑ i, p i * ‖op A (x i)‖^2 ≤
      (Real.sqrt (C/δ) * B * (((L:ℝ)+1)*Real.exp (-γ*L)))^2 := by
  have ht : ((L:ℝ)+1) ≤ ((L:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) L]
  have hc' : C ≤ q * (C / δ) * ((L:ℝ)+1)^2 := by
    have hd := hl.trans (mul_le_mul_of_nonneg_left ht hq.le)
    have hk := mul_le_mul_of_nonneg_left hd (div_nonneg hC hδ.le)
    rwa [div_mul_cancel₀ _ hδ.ne', ← mul_assoc, mul_comm (C/δ) q] at hk
  have hs : Product.weighted S A ≤ (B * Real.exp (-γ*L))^2 := by
    have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha 2
    rwa [Real.sq_sqrt (Product.weighted_nonneg _ _)] at he
  apply le_of_mul_le_mul_left _ hq
  refine (compare_trace h A).trans ((mul_le_mul hc' hs (Product.weighted_nonneg _ _)
    (hC.trans hc')).trans_eq ?_)
  simp only [mul_pow, Real.sq_sqrt (div_nonneg hC hδ.le)]
  ring

#print axioms linear_moment
end XXZ.AnnalsGibbs.Inversion.Reorder

namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Filter Matrix Real
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 850000

variable {T Z : Type} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace Z] [CompactSpace Z] {M : ℕ}
  {d : T → Data M (M+2)} {H C K δ : ℝ} {ρ : Z → Product.State}

variable {I : ℕ → Type} [∀ L, Fintype (I L)]
    {p : ∀ L, I L → ℝ} {x : ∀ L, I L → Reorder.State L}
    {P : ∀ L, I L → ℂ → ℂ} {U : Set ℂ} {u : U → T} {z : ℕ → Z} {q : ℕ → ℝ}

theorem linear_of_free (hd : Data.Family d) (hv : ∀ t, InStrip (d t))
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (hU : ∀ t L (σ : Equiv.Perm (Fin L)) i j a b,
      ‖Product.U M (d t).η (d t).v σ i j a b‖ ≤ H)
    (hρ : Free ρ C) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hq : ∀ᶠ L in atTop, 0 < q L ∧ δ ≤ q L * ((L:ℝ)+1))
    (hc : ∀ᶠ L in atTop, ((K:ℂ) • (ρ (z L) L * (ρ (z L) L)ᴴ) -
      (q L:ℂ) • density (p L) (x L)).PosSemidef)
    (ho : IsOpen U) (hu : Continuous u)
    (hp : ∀ L i, 0 ≤ p L i) (hs : ∀ L, ∑ i, p L i = 1)
    (hx : ∀ L i, ‖x L i‖ = 1)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hr : ∀ᶠ L in atTop, ∀ i, Dense {z : U | (d (u z)).Regular (x L i) (P L i z)}) :
    ∃ γ : ℝ, Control p (fun L i z => P L i z - 1) U γ := by
  obtain ⟨A,hA,hl⟩ := uniform_entry hd hv hU
  obtain ⟨B,γ,hB,hγ,hW⟩ := compact_decay hd hv hρ
    (fun t => ⟨H,fun r L => hU t L (Product.order r L)⟩)
  refine ⟨γ/2,ordinary_control (B:=Real.sqrt (K/δ)*B) hd hg ho hu hp hs hx hA.le
    (by positivity) hγ hf hr (Eventually.of_forall fun L t => hl t L Fin.revPerm) ?_⟩
  filter_upwards [hq,hc] with L hq' hc'
  intro t i j
  exact linear_moment hK hδ hq'.1 hq'.2 hc' (hW t (z L) L i j)

open Step61.Site.Fusion.Spin.MetricForm.Line
theorem linear_regular {b : Bool} {α r y : T → ℝ}
    (hd : Data.Family d)
    (ha : Continuous α) (hr' : Continuous r) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b (α t) (y t)) (hne : ∀ t, r t ≠ 0)
    (hη : ∀ t, (d t).η = anisotropy (α t))
    (hv : ∀ t, (d t).v = point (M+1) b (α t) (r t) (y t))
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (hρ : Free ρ C) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hq : ∀ᶠ L in atTop, 0 < q L ∧ δ ≤ q L * ((L:ℝ)+1))
    (hc : ∀ᶠ L in atTop, ((K:ℂ) • (ρ (z L) L * (ρ (z L) L)ᴴ) -
      (q L:ℂ) • density (p L) (x L)).PosSemidef)
    (ho : IsOpen U) (hu : Continuous u)
    (hp : ∀ L i, 0 ≤ p L i) (hs : ∀ L, ∑ i, p L i = 1)
    (hx : ∀ L i, ‖x L i‖ = 1)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hr : ∀ᶠ L in atTop, ∀ i, Dense {z : U | (d (u z)).Regular (x L i) (P L i z)}) :
    ∃ γ : ℝ, Control p (fun L i z => P L i z - 1) U γ := by
  obtain ⟨B,_,hb⟩ := operator_compact ha hr' hy h hne
  refine linear_of_free (H:=B) hd ?_ hg ?_ hρ hK hδ hq hc ho hu hp hs hx hf hr
  · exact fun t => ⟨b,α t,r t,y t,h t,hne t,hη t,hv t⟩
  intro t L σ i j c l
  rw [hη,hv]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hb t L σ i j c l (0,0) (0,0))

#print axioms linear_regular
end XXZ.AnnalsGibbs.Inversion.Reorder
end
