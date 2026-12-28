import AnnalsGibbs.TerminalLift
import Mathlib.LinearAlgebra.StdBasis

/-! 745498f1, thermal/04_inversion.tex:213–231.
Here s = M + 2 and m = s - 1. Map Mathlib's Pi.basisFun into the
kernel of the actual root-of-unity projection. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Terminal
open scoped Real
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm.Line
open Product.ScalarQuotient
open Endpoints
set_option maxHeartbeats 1200000

variable {M q : ℕ} {α : ℝ}
abbrev Idx (M : ℕ) := Fin (2*(M+1)+1)
abbrev PiKer (M : ℕ) (α : ℝ) := LinearMap.ker (projection (M+1) (anisotropy α))

def diagMap (ha : (M+2:ℝ)*α = q*π) : (Idx M → ℂ) →ₗ[ℂ] PiKer M α where
  toFun c :=
    let f (n : ℕ) := if h : n < 2*(M+1)+1 then c ⟨n,h⟩ else 0
    ⟨fun z => wave (M+1) ((-1:ℂ)^q) f z.1 z.2,
      projection_of_relations ha (wave_relations _ _ _)⟩
  map_add' a b := by
    apply Subtype.ext; funext z; obtain ⟨i,j⟩ := z
    simp only [wave, dite_eq_left (by omega : i.val+j.val < 2*(M+1)+1),
      Pi.add_apply, Submodule.coe_add]
    rw [mul_add]
  map_smul' a x := by
    apply Subtype.ext; funext z; obtain ⟨i,j⟩ := z
    simp only [wave, dite_eq_left (by omega : i.val+j.val < 2*(M+1)+1),
      Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply, smul_eq_mul]
    ring

theorem diag_entry (ha : (M+2:ℝ)*α = q*π) (c : Idx M → ℂ)
    (i j : Fin (M+2)) :
    (diagMap ha c).val (i,j) = ((-1:ℂ)^q)^i.val * c ⟨i.val+j.val,by omega⟩ := by
  change _ * (if h : i.val+j.val < 2*(M+1)+1 then c ⟨i.val+j.val,h⟩ else 0) = _
  rw [dite_eq_left (by omega)]

theorem diag_bijective (ha : (M+2:ℝ)*α = q*π) (hp : Interior (M+1) (anisotropy α)) :
    Function.Bijective (diagMap ha) := by
  constructor
  · intro c c' h
    funext n
    let i : Fin (M+2) := ⟨min n.val (M+1), by omega⟩
    let j : Fin (M+2) := ⟨n.val-i.val, by dsimp [i]; omega⟩
    have he := congrArg (fun x : PiKer M α => x.val (i,j)) h
    have d : (⟨i.val+j.val,by omega⟩ : Idx M) = n := by
      apply Fin.ext
      dsimp [i,j]
      omega
    change (diagMap ha c).val (i,j) = (diagMap ha c').val (i,j) at he
    rw [diag_entry,diag_entry,d] at he
    exact mul_left_cancel₀ (by simp) he
  · intro x
    obtain ⟨c,h⟩ := description (by simp) (relations_of_projection ha hp x.property)
    refine ⟨fun n => c n.val, Subtype.ext ?_⟩
    funext z; obtain ⟨i,j⟩ := z
    rw [diag_entry]
    exact (congrFun (congrFun h i) j).symm

def kernelBasis (ha : (M+2:ℝ)*α = q*π) (hp : Interior (M+1) (anisotropy α)) :
    Module.Basis (Idx M) ℂ (PiKer M α) :=
  (Pi.basisFun ℂ (Idx M)).map (LinearEquiv.ofBijective _ (diag_bijective ha hp))

theorem kernelBasis_entry (ha : (M+2:ℝ)*α = q*π)
    (hp : Interior (M+1) (anisotropy α)) (n : Idx M) (i j : Fin (M+2)) :
    (kernelBasis ha hp n).val (i,j) =
      if i.val+j.val = n.val then ((-1:ℂ)^q)^i.val else 0 := by
  rw [kernelBasis,Module.Basis.map_apply,Pi.basisFun_apply]
  change (diagMap ha _).val (i,j) = _
  rw [diag_entry,Pi.single_apply]
  simp [Fin.ext_iff,mul_ite]

theorem kernelBasis_read (ha : (M+2:ℝ)*α = q*π)
    (hp : Interior (M+1) (anisotropy α)) (n : Idx M) (i : Fin (M+1)) :
    read false (kernelBasis ha hp n).val i =
       (if i.val = n.val then ((-1:ℂ)^q)^n.val else 0) ∧
    read true (kernelBasis ha hp n).val i =
       (if i.val+(M+2) = n.val then ((-1:ℂ)^q)^(n.val-(M+1)) else 0) := by
  constructor
  · change (kernelBasis ha hp n).val (i.castSucc,0) = _
    rw [kernelBasis_entry]
    simp only [Fin.val_castSucc, Fin.val_zero, add_zero]
    split <;> simp_all
  · change (kernelBasis ha hp n).val (i.succ,Fin.last (M+1)) = _
    rw [kernelBasis_entry]
    simp only [Fin.val_succ, Fin.val_last]
    by_cases h : i.val+(M+2) = n.val
    · rw [ite_eq_left (by omega),ite_eq_left h,show n.val-(M+1) = i.val+1 by omega]
    · rw [ite_eq_right (by omega),ite_eq_right h]

theorem kernelBasis_middle (ha : (M+2:ℝ)*α = q*π)
    (hp : Interior (M+1) (anisotropy α)) (n : Idx M) :
    (read false (kernelBasis ha hp n).val, read true (kernelBasis ha hp n).val) = 0
    ↔ n.val = M+1 := by
  constructor
  · intro h
    rcases lt_trichotomy n.val (M+1) with lo|eq|hi
    · have he := congrFun (congrArg Prod.fst h) ⟨n.val,lo⟩
      dsimp only at he
      rw [(kernelBasis_read ha hp n _).1] at he
      simp at he
    · exact eq
    · let i : Fin (M+1) := ⟨n.val-(M+2), by omega⟩
      have he := congrFun (congrArg Prod.snd h) i
      dsimp only at he
      rw [(kernelBasis_read ha hp n _).2,ite_eq_left (by dsimp [i]; omega)] at he
      simp at he
  · intro h
    apply Prod.ext
    · funext i
      exact (kernelBasis_read ha hp n i).1.trans (ite_eq_right (by omega))
    · funext i
      exact (kernelBasis_read ha hp n i).2.trans (ite_eq_right (by omega))

#print axioms kernelBasis
#print axioms kernelBasis_entry
#print axioms kernelBasis_read
#print axioms kernelBasis_middle
end XXZ.AnnalsGibbs.Terminal
end
