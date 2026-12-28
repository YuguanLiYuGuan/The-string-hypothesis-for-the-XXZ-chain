import XXZ.PhaseFourIntT
import XXZ.PhaseFourIntMatrix
/-! Integrality of the scaled coefficient Jacobian on every simultaneous
eigenline. The determinant here is taken first in coefficient space. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Integral
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}

open Det

theorem dir_integral (i j : Index n) :
    represented (n:=n) (fun _ => 4^(degIn i)*dir j i) := by
  by_cases h : i = j
  · subst i
    simp [dir,mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (4:ℂ) ≠ 0)),represented.one]
  simp [dir,Pi.single_apply,h,represented.zero]

theorem int_scaled (i j : Index n) :
    represented (n:=n) (fun p => scaled (cosh p.η) p.w i j) := by
  have hi : (finSumFinEquiv i).val ≤ 2*n := by have h := (finSumFinEquiv i).isLt; omega
  have hp := output (w:=fun p => p.w + dir j) (fun k => by
    simp only [Pi.add_apply,mul_add]
    exact (input_integral k).add (dir_integral k j)) _ hi
  have hm := output (w:=fun p => p.w - dir j) (fun k => by
    simp only [Pi.sub_apply,mul_sub]
    exact (input_integral k).sub (dir_integral k j)) _ hi
  simp_rw [coeff_scaled]
  exact hp.sub hm

theorem int_jacobian (n : ℕ) : represented (n:=n) (fun p => scale n * jdet p) := by
  simpa only [jdet,det_scaled] using
    (represented.det (M:=fun p : Line n => scaled (cosh p.η) p.w) int_scaled)

theorem int_jacobian_spin (n : ℕ) :
    ∃ N : ℂ → FcMat n, RealAction jdet N ∧
      (∀ i j, Ray.frac (fun z => N z i j)) ∧
      frac (fun z => scale n ^ Fintype.card (Word n) * (N z).det) := by
  obtain ⟨A,hA,hf⟩ := int_jacobian n
  refine ⟨fun z => (scale n)⁻¹ • A z,⟨?_,?_⟩,?_,?_⟩
  · exact fun i j z => (MeromorphicAt.const _ _).mul (hA.1 i j z)
  · intro p
    rw [smul_mulVec,hA.2 p,←mul_smul,inv_mul_cancel_left₀ scale_ne]
  · intro i j
    apply (Ray.frac.const _).mul
    obtain ⟨a,b,_,he⟩ := hf i j
    refine ⟨a.map (Int.castRingHom ℂ),b.map (Int.castRingHom ℂ),fun t ht => ?_⟩
    rw [eval_map,eval_map]
    exact he t ht
  convert frac.det (A:=A) hf using 1
  funext z
  rw [←Matrix.det_smul,smul_smul,mul_inv_cancel₀ scale_ne,one_smul]

end XXZ.Step65.Integral
end
