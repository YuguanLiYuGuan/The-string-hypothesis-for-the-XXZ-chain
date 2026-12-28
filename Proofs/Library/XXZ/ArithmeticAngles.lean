import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import XXZ.ArithmeticMeasure
import XXZ.ArithmeticGeometry

/-! The integral polynomials Qₛ of §4 of the arithmetic notes.
In the variable X = 2Δ, Qₛ(2Δ) = U_{s-1}(Δ). -/

noncomputable section
open Polynomial Polynomial.Chebyshev
namespace XXZ.Arithmetic

/-- The scaling keeps coefficients integral in X = 2Δ. -/
def angleQ (s : ℕ) : ℤ[X] := S ℤ ((s : ℤ) - 1)

theorem angleQ_one : angleQ 1 = 1 := by simp [angleQ]

theorem angleQ_two : angleQ 2 = X := by norm_num [angleQ]

theorem angleQ_add_two (s : ℕ) :
    angleQ (s + 2) = X * angleQ (s + 1) - angleQ s := by
  unfold angleQ
  rw [show ((↑(s + 1) : ℤ) - 1) = s by omega,
    show ((↑(s + 2) : ℤ) - 1) = s + 1 by omega]
  exact S_add_one ℤ s

theorem angleQ_five : angleQ 5 = testFive := by
  rw [angleQ_add_two 3, angleQ_add_two 2, angleQ_add_two 1, angleQ_two, angleQ_one]
  unfold testFive
  ring

theorem angleQ_succ (n : ℕ) : angleQ (n+1) = S ℤ n := by simp [angleQ]

theorem angleQ_natDegree {s : ℕ} (hs : 0 < s) :
    (angleQ s).natDegree = s-1 := by
  obtain _ | n := s
  · omega
  have h := congrArg natDegree (S_comp_two_mul_X ℤ n)
  rw [natDegree_comp, natDegree_U_natCast, natDegree_mul (by norm_num : (2 : ℤ[X]) ≠ 0)
    X_ne_zero, natDegree_X, natDegree_ofNat, zero_add, mul_one] at h
  simpa [angleQ_succ] using h

theorem angleQ_ne_zero {s : ℕ} (hs : 0 < s) : angleQ s ≠ 0 := by
  intro h
  have he := angleQ_natDegree hs
  rw [h, natDegree_zero] at he
  have h1 : s = 1 := by omega
  rw [h1, angleQ_one] at h
  exact one_ne_zero h

theorem angleQ_eval (s : ℕ) (z : ℂ) :
    (polyC (angleQ s)).eval (2 * z) = (U ℂ ((s:ℤ)-1)).eval z := by
  rw [polyC, angleQ, map_S, ← S_comp_two_mul_X, eval_comp, eval_mul, eval_X,
    eval_ofNat]

theorem angleQ_sin (s : ℕ) (θ : ℝ) :
    (polyC (angleQ s)).eval (2 * (Real.cos θ : ℂ)) * (Real.sin θ : ℂ) =
      (Real.sin (s * θ) : ℂ) := by
  rw [angleQ_eval, ← complex_ofReal_eval_U, ← Complex.ofReal_mul, U_real_cos]
  simp

private theorem roots_U_complex (n : ℕ) :
    (U ℂ n).roots = (U ℝ n).roots.map Complex.ofReal := by
  have card : (U ℝ n).roots.card = (U ℝ n).natDegree := by
    rw [natDegree_U_natCast, roots_U_real]
    change (Finset.image _ (Finset.range n)).card = n
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact (Finset.range n).nodup_map_iff_injOn.mp (roots_U_real_nodup n)
  have h : ((U ℝ n).map Complex.ofRealHom).roots = (U ℝ n).roots.map Complex.ofReal :=
    (roots_map_of_injective_of_card_eq_natDegree
      (f := Complex.ofRealHom) Complex.ofReal_injective card).symm
  rwa [map_U] at h

/-- This lists all complex roots in the Δ-plane, using exactly 1 ≤ k < s. -/
theorem angleQ_eval_eq_zero_iff {s : ℕ} (hs : 0 < s) (z : ℂ) :
    (polyC (angleQ s)).eval (2 * z) = 0 ↔
      ∃ k : ℕ, 0 < k ∧ k < s ∧ z = (Real.cos (k * Real.pi / s) : ℂ) := by
  obtain _ | n := s
  · omega
  rw [angleQ_eval, show ((↑(n+1):ℤ) - 1) = n by omega]
  change (U ℂ n).IsRoot z ↔ _
  rw [← mem_roots (U_ne_zero ℂ n (by omega)), roots_U_complex, roots_U_real]
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    rw [Finset.mem_val] at hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨k+1, Nat.succ_pos _, Nat.succ_lt_succ (Finset.mem_range.mp hk), by simp⟩
  · rintro ⟨k, hk, hks, rfl⟩
    obtain _ | k := k
    · omega
    refine Multiset.mem_map.mpr ⟨_, ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), by simp⟩

theorem angleQ_eval_cos {s k : ℕ} (hk : 0 < k) (hks : k < s) :
    (polyC (angleQ s)).eval (2 * (Real.cos (k * Real.pi / s) : ℂ)) = 0 :=
  (angleQ_eval_eq_zero_iff (hk.trans hks) _).mpr ⟨k, hk, hks, rfl⟩

theorem angleQ_eval_real {s : ℕ} (hs : 0 < s) {z : ℂ}
    (hz : (polyC (angleQ s)).eval z = 0) : z.im = 0 := by
  have h : (polyC (angleQ s)).eval (2 * (z / 2)) = 0 := by
    rw [show 2 * (z / 2) = z by ring, hz]
  obtain ⟨k, _, _, e⟩ := (angleQ_eval_eq_zero_iff hs _).mp h
  rw [div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)] at e
  rw [e, Complex.mul_im, Complex.ofReal_im]
  simp

theorem angleQ_roots_nodup {s : ℕ} (hs : 0 < s) :
    (polyC (angleQ s)).roots.Nodup := by
  obtain _ | n := s
  · omega
  have hu := U_ne_zero ℂ n (by omega)
  have hnd : (U ℂ n).roots.Nodup := by
    rw [roots_U_complex, roots_U_real]
    exact Multiset.Nodup.map Complex.ofReal_injective (Finset.nodup _)
  let T := (U ℂ n).roots.toFinset.image (fun x : ℂ => 2 * x)
  have ht : (polyC (angleQ (n+1))).roots = T.val := by
    apply roots_eq_of_degree_eq_card
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      rw [angleQ_eval, show ((↑(n+1):ℤ) - 1) = n by omega]
      exact (mem_roots hu).mp (Multiset.mem_toFinset.mp hz)
    · have hinj : Function.Injective (fun z : ℂ => 2 * z) := by
        intro x y h
        exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h
      unfold T
      rw [Finset.card_image_of_injective _ hinj, Multiset.toFinset_card_of_nodup hnd,
        ← (IsAlgClosed.splits (U ℂ n)).natDegree_eq_card_roots,
        natDegree_U_natCast, degree_eq_natDegree (polyC_ne_zero (angleQ_ne_zero hs)),
        natDegree_polyC, angleQ_natDegree hs, Nat.add_sub_cancel]
  rw [ht]
  exact T.nodup

theorem angleQ_rootMultiplicity {s k : ℕ} (hk : 0 < k) (hks : k < s) :
    (polyC (angleQ s)).rootMultiplicity (2 * (Real.cos (k * Real.pi / s) : ℂ)) = 1 := by
  rw [← count_roots]
  exact Multiset.count_eq_one_of_mem (angleQ_roots_nodup (hk.trans hks))
    ((mem_roots (polyC_ne_zero (angleQ_ne_zero (hk.trans hks)))).mpr (angleQ_eval_cos hk hks))

theorem NoRealRoots.angleQ {P : ℤ[X]} (h : NoRealRoots P) {s : ℕ} (hs : 0 < s) :
    ∀ z ∈ (polyC P).roots, (polyC (angleQ s)).eval z ≠ 0 :=
  fun z hz hz' => h z hz (angleQ_eval_real hs hz')

end XXZ.Arithmetic

