import XXZ.PhaseThreeGridDiv
import XXZ.PhaseThreePrimitiveExtract

/-! Real anchor rows, step 26 §3. On the index range of Fused.test,
the coefficients of Y^(-H) B(Y) determine B(y) by a linear combination
which depends only on the shape data and the selected point y. -/

noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Fixed.Anchor
open Comparison

variable {d : ℕ} {ε : Bool} {O : Multiset ℂ} {B : ℂ[X]}

theorem Row.degree (h : Row d ε O B) : B.natDegree ≤ d + 1 := by
  have hf : B ∣ G d ε := by rw [h.factor]; exact dvd_mul_left _ _
  refine (natDegree_le_of_dvd hf h.G_ne).trans ?_
  unfold G
  apply natDegree_mul_le_of_le
  · exact (natDegree_sub_le _ _).trans (by simp)
  · split
    · exact (natDegree_add_le _ _).trans (by simp)
    · simp

theorem Row.eval_zero_eq_one (h : Row d ε O B) (ho : (occ O).eval 0 = 1) :
    B.eval 0 = 1 := by
  have he := congrArg (eval (0:ℂ)) h.factor
  rw [eval_mul,ho,one_mul] at he
  rw [← he,G,eval_mul,eval_sub,eval_pow,eval_X,zero_pow h.pos.ne']
  split <;> simp

def readCoeff (L H : ℕ) (y : ℂ) (i : Fin (4*L+1)) : ℂ :=
  y ^ ((i:ℤ) - ↑L + ↑H).toNat

theorem readCoeff_integral (L H : ℕ) {y : ℂ} (hy : IsIntegral ℤ y) (i : Fin (4*L+1)) :
    IsIntegral ℤ (readCoeff L H y i) := hy.pow _

theorem sum_readCoeff {L H : ℕ} (y : ℂ) {B : ℂ[X]} (hH : H ≤ L)
    (hB : B.natDegree ≤ 3*L) :
    ∑ i, readCoeff L H y i * Fused.shifted B H ((i:ℤ)-↑L) = B.eval y := by
  let f := fun i : ℕ => y^((i:ℤ)-↑L+↑H).toNat * Fused.shifted B H ((i:ℤ)-↑L)
  have h₀ : ∑ i ∈ range (L-H), f i = 0 := by
    apply sum_eq_zero
    intro i hi
    have h := mem_range.mp hi
    unfold f Fused.shifted
    rw [ite_eq_right (by omega),mul_zero]
  change (∑ i : Fin (4*L+1), f i.val) = _
  rw [Fin.sum_univ_eq_sum_range f,show 4*L+1 = (L-H)+(3*L+H+1) by omega,
    sum_range_add f,h₀,zero_add,eval_eq_sum_range' (by omega : B.natDegree < 3*L+H+1)]
  apply sum_congr rfl
  intro i _
  unfold f Fused.shifted
  rw [show (((L-H+i:ℕ):ℤ)-↑L+↑H) = (i:ℤ) by omega,ite_eq_left (by omega),Int.toNat_natCast]
  exact mul_comm _ _

end XXZ.Step61.Fixed.Anchor
