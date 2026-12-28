import XXZ.PhaseThreeChartNormal
import XXZ.PhaseThreeChartIdentity

/-! Step 61 (15). Affine identification of the normal output, including
the polynomial term that must be taken modulo the kernel. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d n k a e : ℕ} {R B S U : ℂ[X]}

theorem add_brackets {η : ℂ} (hη : sinh η ≠ 0) {R A B C : ℂ[X]}
    (h : ∀ u : ℂ, A.eval (s (u+η/2))*R.eval (s (u-η/2)) -
        A.eval (s (u-η/2))*R.eval (s (u+η/2)) =
      (B.eval (s (u+η/2))*R.eval (s (u-η/2)) -
        B.eval (s (u-η/2))*R.eval (s (u+η/2))) +
      (C.eval (s (u+η/2))*R.eval (s (u-η/2)) -
        C.eval (s (u-η/2))*R.eval (s (u+η/2)))) :
    W η A R = W η B R + W η C R := by
  apply positive_ext
  intro u hu
  have hs : s (u+η/2)-s (u-η/2) ≠ 0 := by
    rw [two_shifts,←sinh_two_mul]
    exact mul_ne_zero (sinh_right (v:=2*u) (by simp;linarith)) hη
  apply mul_left_cancel₀ hs
  rw [eval_add,mul_add,W_eval,W_eval,W_eval,h,mul_add]

def leading (m d : ℕ) (a : ℂ) (R B S : ℂ[X]) (y : Input n e) :=
  base m d a R B S + (W (angle d m) y.2.val.val (R*B.comp (orbitLambda m d)) +
    W (angle d m) (R*S.comp (orbitLambda m d)) y.1.val)

set_option maxHeartbeats 1500000 in
theorem normal_output (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : Size R (B.comp (orbitLambda m d)) (S.comp (orbitLambda m d)) a e (high n m k))
    (hc : IsCoprime (B.comp (orbitLambda m d)) (S.comp (orbitLambda m d)))
    (ho : NoOrbit (orbitLambda m d) R)
    (hk : k*m ≤ n) (hdeg : R.natDegree = n-k*m)
    (hs : R.natDegree+(B.natDegree+S.natDegree)*m ≤ high n m k) :
    ∃ (l : Coordinates n m k →ₗ[ℂ] Input a e) (z : Coordinates n m k),
      Function.Injective l ∧
      IsCompl (LinearMap.ker ((bracket (angle d m) R _).comp (differential h)))
        (LinearMap.range l) ∧
      ∀ (x : Coordinates n m k) (c : ℂ),
        leading m d c R B S (l (z+x)) =
        Limit.prodForm (cosh (angle d m)) R.natDegree R * (rhs d c B S).comp (orbitEll m d) +
          W (angle d m) (representative n m k x).val R := by
  have hm' : 0 < m := by omega
  have hη : sinh (angle d m) ≠ 0 := by simpa using angle_regular hm' hd 1 (by omega) hm
  obtain ⟨U,hu,he⟩ := correction hm hd
  obtain ⟨l,hl,hi,hh⟩ := normal_coordinates hm' hd h hc ho hk hdeg
  let T : Space (high n m k) := ⟨corr m d R B S U, mem_degreeLT.mpr
    ((small_corr hu le_rfl R B).trans_le (WithBot.coe_le_coe.mpr hs))⟩
  let F := bracket (angle d m) R (high n m k)
  let g := representative n m k
  obtain ⟨z,hz⟩ : F T ∈ LinearMap.range (F.comp g) := by
    rw [representatives hm' hd h.rmonic.ne_zero ho hk hdeg]
    exact ⟨T,rfl⟩
  refine ⟨l,z,hi,hh,fun x c => ?_⟩
  have ht : F (differential h (l (z+x))) = F T + F (g x) := by
    change (F.comp (differential h)).comp l (z+x) = _
    rw [hl, map_add]
    exact congrArg (· + F (g x)) hz
  rw [leading,linear_term hm' hη,←correct_value hm' hη he,add_assoc]
  exact congrArg (_ + ·) (add_brackets hη (fun u => congrFun ht u))

end XXZ.Step61.Chart

