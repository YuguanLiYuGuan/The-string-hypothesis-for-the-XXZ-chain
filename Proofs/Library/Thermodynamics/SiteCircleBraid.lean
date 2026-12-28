import XXZ.PhaseFourSiteCircleScalar
import XXZ.PhaseFourSiteCircleGroup

/-! Transfer the Yang–Baxter identity and disjoint commutation
to the normalized checked matrices in the physical sector. -/
noncomputable section
open Complex Matrix Equiv
namespace XXZ.Step61.Site.Station
open Bethe

variable {L : ℕ} {a b c d : Fin L} {η : ℂ}

theorem swaps_three (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (w : SpinAmplitudes (Fin L)) :
    swapSpin a b (swapSpin b c (swapSpin a b w)) =
      swapSpin b c (swapSpin a b (swapSpin b c w)) := by
  funext x
  unfold swapSpin
  apply congrArg w
  funext j
  by_cases ha : j = a
  · simp [ha,swap_apply_of_ne_of_ne ab ac,swap_apply_of_ne_of_ne ac.symm bc.symm]
  by_cases hb : j = b
  · simp [hb,swap_apply_of_ne_of_ne ab ac,swap_apply_of_ne_of_ne ac.symm bc.symm]
  by_cases hc : j = c
  · simp [hc,swap_apply_of_ne_of_ne ab ac,swap_apply_of_ne_of_ne ac.symm bc.symm]
  simp [swap_apply_of_ne_of_ne ha hb,swap_apply_of_ne_of_ne hb hc]

theorem raw_braid (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hs : sinh η ≠ 0) (u v : ℂ) :
    rawChecked a b η (u-v) * rawChecked b c η u * rawChecked a b η v =
      rawChecked b c η v * rawChecked a b η u * rawChecked b c η (u-v) := by
  apply LinearMap.ext
  intro w
  have ht := congrFun (spinR_yangBaxter ab ac bc hs u v)
    (swapSpin b c (swapSpin a b (swapSpin b c w)))
  simp only [mul_apply_eq_comp,rawChecked_apply,swapSpin_localR,
    swap_apply_of_ne_of_ne ab ac,swap_apply_of_ne_of_ne ac.symm bc.symm,
    swap_apply_right,swap_apply_left,swaps_three ab ac bc]
  exact ht

theorem raw_far (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (η u v : ℂ) :
    rawChecked a b η u * rawChecked c d η v =
      rawChecked c d η v * rawChecked a b η u := by
  apply LinearMap.ext
  intro w
  have e : swapSpin a b (swapSpin c d w) = swapSpin c d (swapSpin a b w) := by
    funext x
    unfold swapSpin
    apply congrArg w
    funext i
    by_cases ha : i=a <;> by_cases hb : i=b <;> by_cases hc : i=c <;> by_cases hd : i=d <;>
      simp_all [Function.comp_def,Equiv.swap_apply_def,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd]
  simp only [mul_apply_eq_comp,rawChecked_apply,swapSpin_localR,e,
    swap_apply_of_ne_of_ne ac ad,swap_apply_of_ne_of_ne bc bd,
    swap_apply_of_ne_of_ne ac.symm bc.symm,swap_apply_of_ne_of_ne ad.symm bd.symm]
  exact congrFun (spinR_disjoint ac ad bc bd η u v).eq _

theorem raw_pair (a b : Fin L) (η u v : ℂ) :
    rawChecked a b η u * rawChecked a b η v =
      rawChecked a b η v * rawChecked a b η u := by
  apply LinearMap.ext
  intro w
  have he (x : ℂ) : localR b a η x = localR a b η x := spinR_symm _ _ _ _
  simp only [mul_apply_eq_comp,rawChecked_apply,swapSpin_localR,
    swap_apply_right,swap_apply_left,swapSpin_twice,he]
  exact congrFun (spinR_commute a b η u v).eq w

theorem braid (M : ℕ) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hs : sinh η ≠ 0)
    (u v : ℂ) :
    checkedR M a b η (u-v) * checkedR M b c η u * checkedR M a b η v =
      checkedR M b c η v * checkedR M a b η u * checkedR M b c η (u-v) := by
  simp only [checkedR,Matrix.smul_mul,Matrix.mul_smul,sectorPart_mul _ _ _
    (fixed_rawChecked _ _ _ _),smul_smul]
  rw [raw_braid ab ac bc hs]
  apply congrArg (fun z : ℂ => z • sectorPart M (rawChecked b c η v * rawChecked a b η u * rawChecked b c η (u-v)))
  ring

theorem far (M : ℕ) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (η u v : ℂ) :
    checkedR M a b η u * checkedR M c d η v = checkedR M c d η v * checkedR M a b η u := by
  simp only [checkedR,Matrix.smul_mul,Matrix.mul_smul,sectorPart_mul _ _ _
    (fixed_rawChecked _ _ _ _)]
  rw [raw_far ac ad bc bd,smul_comm]

theorem same (M : ℕ) (a b : Fin L) (η u v : ℂ) :
    checkedR M a b η u * checkedR M a b η v = checkedR M a b η v * checkedR M a b η u := by
  simp only [checkedR,Matrix.smul_mul,Matrix.mul_smul,sectorPart_mul _ _ _
    (fixed_rawChecked _ _ _ _)]
  rw [raw_pair,smul_comm]

end XXZ.Step61.Site.Station

end

/-! Unitarity and conjugate transpose for the adjacent exchange
of two complex sites. -/
noncomputable section
open Complex Matrix Equiv
open scoped ComplexConjugate
namespace XXZ.Step61.Site.Station
open Bethe Step60.Fusion

variable {L : ℕ} {η v : ℂ}
variable (M : ℕ) (a b : Fin L)

theorem checked_inv (hs : sinh η ≠ 0) (hp : sinh (v+η) ≠ 0) (hm : sinh (-v+η) ≠ 0) :
    checkedR M a b η (-v) * checkedR M a b η v = 1 := by
  have he : sinh (-v) / sinh η * (sinh v / sinh η) + 1 =
      sinh (-v+η) / sinh η * (sinh (v+η) / sinh η) := by
    rw [sinh_neg,show -v+η=η-v by ring,add_comm v η]
    have h := Step60.Fusion.diff_s η v
    unfold Step37.FcWronskian.s at h
    field_simp
    linear_combination h
  have hh (w : SpinAmplitudes (Fin L)) (x : Fin L → Bool) :
      (rawChecked a b η (-v) * rawChecked a b η v) w x =
      (sinh (-v+η) / sinh η * (sinh (v+η) / sinh η)) * w x := by
    by_cases h : x a = x b
    · simp [mul_apply_eq_comp,rawChecked_entry,h,mul_assoc]
    have e : (x ∘ swap a b) ∘ swap a b = x := funext fun i => congrArg x (swap_apply_self _ _ i)
    rw [mul_apply_eq_comp,rawChecked_entry,ite_eq_right h,rawChecked_entry,
      rawChecked_entry,ite_eq_right h,ite_eq_right
        (show (x ∘ swap a b) a ≠ (x ∘ swap a b) b by simp [Ne.symm h]),e,←he,sinh_neg]
    ring
  rw [checkedR,checkedR,Matrix.smul_mul,Matrix.mul_smul,sectorPart_mul _ _ _
    (fixed_rawChecked _ _ _ _)]
  ext s t
  simp only [Matrix.smul_apply,smul_eq_mul,sectorPart,hh,sectorBasis_entry]
  field_simp

theorem crossed (hi : conj η = -η) (v : ℂ) :
    (checkedR M a b η (conj v))ᴴ = checkedR M a b η (-v) := by
  have hu : conj (sinh (conj v+η)/sinh η) = sinh (-v+η)/sinh η := by
    rw [map_div₀,←sinh_conj,←sinh_conj,map_add,starRingEnd_self_apply,hi,
      show v+-η = -(-v+η) by ring,sinh_neg,sinh_neg,neg_div_neg_eq]
  have hv : conj (sinh (conj v)/sinh η) = sinh (-v)/sinh η := by
    rw [map_div₀,←sinh_conj,←sinh_conj,starRingEnd_self_apply,hi,sinh_neg,sinh_neg,
      neg_div,div_neg]
  ext s t
  have e : sectorBits s ∘ swap a b = sectorBits t ↔ sectorBits t ∘ swap a b = sectorBits s := by
    constructor <;> intro h <;> rw [←h] <;> funext i <;> simp
  have sym : conj (basisAmplitude s (sectorBits t)) = basisAmplitude t (sectorBits s) := by
    simp [basisAmplitude,eq_comm]
  have ex : conj (basisAmplitude s (sectorBits t ∘ swap a b)) =
      basisAmplitude t (sectorBits s ∘ swap a b) := by
    simp [basisAmplitude,e]
  simp only [checkedR,conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,sectorPart,
    rawChecked_entry,←starRingEnd_apply,map_mul,map_inv₀,hu]
  split_ifs with ht hs hs
  · rw [map_mul,hu,sym]
  · have hst : sectorBits t ≠ sectorBits s := fun h => hs (h ▸ ht)
    have hex : sectorBits s ∘ swap a b ≠ sectorBits t := by
      intro h
      apply hs
      rw [←h] at ht
      simpa [eq_comm] using ht
    simp [basisAmplitude,hst,hst.symm,hex]
  · have hst : sectorBits s ≠ sectorBits t := fun h => ht (h ▸ hs)
    have hex : sectorBits t ∘ swap a b ≠ sectorBits s := by
      intro h
      apply ht
      rw [←h] at hs
      simpa [eq_comm] using hs
    simp [basisAmplitude,hst,hst.symm,hex]
  rw [map_add,map_mul,hv,ex,sym]

end XXZ.Step61.Site.Station

end

