import XXZ.Paper93BGBColumns
import XXZ.Paper93BHNode
/-! Appendix A.3: an individual norm bound and the actual inverse column. -/
noncomputable section
open Complex Matrix
open scoped Topology
namespace XXZ.Paper93B.H
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Chart Step65.Det Step65.Station
variable {n : ℕ} {α c : ℂ} {P : Formula n} {K R : ℝ}
  {w : Index n → ℂ} {v : Word n → ℂ}
local notation "ρ" => Matrix.toEuclideanCLM (n:=Word n) (𝕜:=ℂ)
set_option maxHeartbeats 1200000

lemma finite_bound (hP : UnscaledRead P) (he : ∀ θ, Eligible P α θ)
    (hp : Pivots n α) (hi : α.re = 0) :
    ∃ B : ℝ, ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) → ∀ j, ‖ρ (recovered P (α,θ) j)‖ ≤ B := by
  let S := insert (1:ℝ) ((Finset.Icc 1 n).image fun j : ℕ => ‖sinh (j*α)‖)
  have hS : (1:ℝ) ∈ S := Finset.mem_insert_self ..
  let d := S.min' ⟨_,hS⟩
  have hd : 0 < d := by
    have hm : d ∈ S := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with h|h
    · rw [h];exact one_pos
    obtain ⟨i,hi',h⟩ := Finset.mem_image.mp h
    rw [←h]
    obtain ⟨hi₀,hi₁⟩ := Finset.mem_Icc.mp hi'
    exact norm_pos_iff.mpr (hp.nonzero i hi₀ hi₁)
  have hg : ∀ j : ℕ, 1 ≤ j → j ≤ n → d ≤ ‖sinh (j*α)‖ := by
    intro j h₁ h₂
    apply Finset.min'_le S
    apply Finset.mem_insert_of_mem
    exact 
      (Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨h₁,h₂⟩,rfl⟩)
  refine ⟨(Fintype.card (Word n):ℝ)^2*(Real.exp (200*n)/d),fun θ ht j => ?_⟩
  exact op_le (by positivity) (Fusion.ordered_bound hP (he θ) hi hd (Finset.min'_le _ _ hS) hg ht j)

theorem component (hP : UnscaledRead P) (he : ∀ θ, Eligible P α θ)
    (hp : Pivots n α) (hi : α.re = 0) (hR : 0 < R) (hc : Step61.Site.Station.Curves P α R)
    (hv : v ≠ 0) (ha : ∀ j, recovered P (α,0) j *ᵥ v = w j • v)
    (k j : Index n) (hK : ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) →
      ‖ρ (recovered P (α,θ) j)‖ ≤ K) :
    Function.Bijective (fderiv ℂ (mapCoeff n (cosh α)) w) ∧
    ∀ y, fderiv ℂ (mapCoeff n (cosh α)) w y = Pi.single k 1 →
      ‖y j‖ ≤ K / (R/2)^(fcDirectionDegree k) := by
  obtain ⟨B,hb⟩ := finite_bound hP he hp hi
  let M := fun l : Index n => if l = j then K else B
  have hu (θ : FcSite n) (ht : ∀ s, ‖θ s‖ ≤ 1/8) (l : Index n) :
      ‖ρ (recovered P (α,θ) l)‖ ≤ M l := by
    by_cases heq : l=j
    · subst l;simpa [M] using hK θ ht
    simpa [M,heq] using hb θ ht l
  let L := fderiv ℂ (mapCoeff n (cosh α)) w
  choose y hy hy' using GB.regular_column hP he hR hc hu hv ha
  have hsur : Function.Surjective L := by
    intro u
    refine ⟨∑ k, u k • y k,?_⟩
    rw [map_sum]
    funext i
    simp [Finset.sum_apply,L,hy,Pi.single_apply]
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mpr hsur
  refine ⟨⟨hinj,hsur⟩,fun u h => ?_⟩
  rw [hinj (h.trans (hy k).symm)]
  simpa [M] using hy' k j

theorem scaled_component (hP : UnscaledRead P) (he : ∀ θ, Eligible P α θ)
    (hp : Pivots n α) (hi : α.re = 0) (hR : 0 < R) (hc : Step61.Site.Station.Curves P α R)
    (hv : v ≠ 0) (ha : ∀ j, recovered P (α,0) j *ᵥ v = w j • v) (hδ : c ≠ 0)
    (k j : Index n) (hK : ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) →
      ‖ρ (scaleMatrix n c (recovered P (α,θ)) j)‖ ≤ K)
    (y : Index n → ℂ) (hy : fderiv ℂ (mapCoeff n (cosh α)) w y = Pi.single k 1) :
    ‖unscaled n c y j‖ ≤ K / (R/2)^(fcDirectionDegree k) := by
  have hm := norm_pos_iff.mpr (multiplier_ne hδ j)
  have ht (θ : FcSite n) (hθ : ∀ i, ‖θ i‖ ≤ 1/8) :
      ‖ρ (recovered P (α,θ) j)‖ ≤ K / ‖multiplier c j‖ := by
    rw [le_div_iff₀ hm,mul_comm]
    have h := hK θ hθ
    rw [scaleMatrix,map_smul,norm_smul] at h
    exact h
  rw [unscaled_apply,norm_mul]
  change ‖multiplier c j‖*‖y j‖ ≤ _
  refine (mul_le_mul_of_nonneg_left
    ((component hP he hp hi hR hc hv ha k j ht).2 y hy) hm.le).trans_eq ?_
  rw [←mul_div_assoc,mul_div_cancel₀ _ hm.ne']

end XXZ.Paper93B.H

