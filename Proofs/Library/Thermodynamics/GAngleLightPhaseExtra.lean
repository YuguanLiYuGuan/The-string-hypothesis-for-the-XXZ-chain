import XXZ.PhaseFourGAngleLightBuffer

/-! Step 70, step70_assignment.md §§3–5. It suffices to include
the zeros of 1+Ψ in a fixed enlarged rectangle. Every frontier
point of a selected component is at distance at least η from all
zeros, including the ones outside the enlarged rectangle. -/
noncomputable section
open Set Metric
open scoped Classical
namespace XXZ.Step70.Angles.Assignment.Discs

def enlarged (l M δ h : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc (l-δ) (M+δ) ∧ |z.im| ≤ h}

def extraZeros (f : ℂ → ℂ) (l M δ h : ℝ) : Set ℂ :=
  {z | z ∈ enlarged l M δ h ∧ 1+f z = 0}

variable {p l M δ h r D : ℝ} {f : ℂ → ℂ} {z w : ℂ} {K : Set ℂ}

theorem enlarged_iff :
    z ∈ enlarged l M δ h ↔ ∃ x ∈ Icc (l-δ) (M+δ), x = z.re ∧ z ∈ closedBall (x:ℂ) h := by
  have he : dist z (z.re:ℂ) = |z.im| := by
    rw [dist_eq_norm,show z - (z.re:ℂ) = (z.im:ℂ)*Complex.I by
      rw [sub_eq_iff_eq_add,add_comm,Complex.re_add_im],norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
  constructor
  · exact fun hz => ⟨z.re,hz.1,rfl,mem_closedBall.mpr (he.trans_le hz.2)⟩
  rintro ⟨_,hx,rfl,hz⟩
  exact ⟨hx,he.symm.trans_le (mem_closedBall.mp hz)⟩

theorem exists_extra (hb : ∀ I : Finset ℂ, (↑I : Set ℂ) ⊆ extraZeros f l M δ h →
    (I.card:ℝ) ≤ D) :
    ∃ E : Finset ℂ, (↑E : Set ℂ) = extraZeros f l M δ h ∧ (E.card:ℝ) ≤ D := by
  have hf : (extraZeros f l M δ h).Finite := by
    by_contra hn
    obtain ⟨N,hN⟩ := exists_nat_gt D
    obtain ⟨T,hT,he⟩ := Set.Infinite.exists_subset_card_eq hn N
    exact (not_le_of_gt hN) (he ▸ hb T hT)
  exact ⟨hf.toFinset,hf.coe_toFinset,hb _ hf.coe_toFinset.subset⟩

theorem inside_enlarged (hr : 2*r ≤ δ) (hh : 2*r ≤ h)
    (hz : z.re ∈ Icc (l-r/4) (M+r/4)) (hi : |z.im| < 3*r/4) (hd : dist w z ≤ r) :
    w ∈ enlarged l M δ h := by
  rw [dist_eq_norm] at hd
  have h₁ := (Complex.abs_re_le_norm (w-z)).trans hd
  have h₂ := (Complex.abs_im_le_norm (w-z)).trans hd
  rw [Complex.sub_re,abs_le] at h₁
  rw [Complex.sub_im,abs_le] at h₂
  rw [abs_lt] at hi
  exact ⟨⟨by linarith [hz.1],by linarith [hz.2]⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

namespace Family
variable {ι : Type*} {F : Family p ι} (hv : F.Valid) (hs : F.short r)
  (hr : 2*r ≤ δ) (hh : 2*r ≤ h) (hK : K ∈ F.chosen l M r)

include hs hr hh hK

theorem short.enlarged (hz : z ∈ K) : z ∈ enlarged l M δ h := by
  obtain ⟨hre,him⟩ := hs.location hK hz
  exact inside_enlarged hr hh hre him (by rw [dist_self]; linarith [abs_nonneg z.im])

theorem short.extra_iff (he : (↑F.extra : Set ℂ) = extraZeros f l M δ h) (hz : z ∈ K) :
    z ∈ F.extra ↔ 1+f z = 0 := by
  change z ∈ (↑F.extra : Set ℂ) ↔ _
  rw [he]
  exact ⟨fun hz => hz.2,fun h0 => ⟨hs.enlarged hr hh hK hz,h0⟩⟩

include hv

theorem Valid.frontier_separated (he : (↑F.extra : Set ℂ) = extraZeros f l M δ h)
    (hm : F.eta ≤ r) (hz : z ∈ frontier K) (hw : 1+f w = 0) :
    F.eta ≤ dist w z := by
  by_contra! hd
  have hk := chosen_subset hK
  obtain ⟨hre,him⟩ := hs.location hK ((hv.compact hk).isClosed.frontier_subset hz)
  have hw' : w ∈ F.extra := by
    change w ∈ (↑F.extra : Set ℂ)
    rw [he]
    exact ⟨inside_enlarged hr hh hre him (hd.le.trans hm),hw⟩
  exact hd.not_ge (hv.frontier_extra hk hz hw')

theorem Valid.frontier_nonzero (he : (↑F.extra : Set ℂ) = extraZeros f l M δ h)
    (hm : F.eta ≤ r) (hz : z ∈ frontier K) : 1+f z ≠ 0 := by
  intro h0
  have he' := hv.frontier_separated hs hr hh hK he hm hz h0
  rw [dist_self] at he'
  exact hv.positive.not_ge he'

end Family
end XXZ.Step70.Angles.Assignment.Discs
end
