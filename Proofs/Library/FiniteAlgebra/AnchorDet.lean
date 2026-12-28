import XXZ.PhaseThreePrimitive
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Integral linear combinations of limiting rows. Step 60 values (1)
only needs an upper bound. Interpolation at the occupied roots themselves
is allowed after showing that the divisibility estimate survives this
change of rows. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed.Anchor

inductive Lift {ι : Type} (P : (ι → ℂ) → Prop) : (ι → ℂ) → Prop
| basic {u} (h : P u) : Lift P u
| add {u v} (hu : Lift P u) (hv : Lift P v) : Lift P (u + v)
| mul {u} {c : ℂ} (hc : IsIntegral ℤ c) (hu : Lift P u) : Lift P (c • u)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

private theorem integral_det_aux {w : ℂ} (P : (ι → ℂ) → Prop)
    (h : ∀ V : M, (∀ i, P (V i)) → IsIntegral ℤ (V.det/w))
    (s : Finset ι) (V : M) (hV : ∀ i, Lift P (V i))
    (h0 : ∀ i ∉ s, P (V i)) : IsIntegral ℤ (V.det/w) := by
  induction s using Finset.induction_on generalizing V with
  | empty => exact h V (fun i => h0 i (notMem_empty i))
  | @insert i s hi ih =>
    have he (v : ι → ℂ) (hv : Lift P v) :
        IsIntegral ℤ ((V.updateRow i v).det/w) := by
      induction hv with
      | basic hv =>
        apply ih
        · intro j
          by_cases hj : j=i
          · subst j
            rw [updateRow_self]
            exact .basic hv
          rw [updateRow_ne hj]
          exact hV j
        · intro j hj
          by_cases he : j=i
          · subst j
            rwa [updateRow_self]
          rw [updateRow_ne he]
          exact h0 j (by simp [he,hj])
      | add _ _ ha hb =>
        rw [det_updateRow_add,add_div]
        exact ha.add hb
      | mul hc _ ha =>
        rw [det_updateRow_smul,mul_div_assoc]
        exact hc.mul ha
    simpa only [updateRow_eq_self] using he _ (hV i)

theorem integral_det (P : (ι → ℂ) → Prop) {a : ℚ} (ha : a ≠ 0)
    (h : ∀ V : M, (∀ i, P (V i)) → ∃ t : ℤ, V.det^2 = (t:ℂ)^2 * a)
    (V : M) (hV : ∀ i, Lift P (V i)) : IsIntegral ℤ (V.det^2 / (a:ℂ)) := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (a:ℂ) (by decide : 0<2)
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact (show (a:ℂ) ≠ 0 by exact_mod_cast ha) (hw.symm.trans (zero_pow (by decide)))
  have hb (U : M) (hU : ∀ i, P (U i)) : IsIntegral ℤ (U.det/w) := by
    obtain ⟨t,ht⟩ := h U hU
    have hh : (U.det/w)^2 = (t:ℂ)^2 := by rw [div_pow,hw,ht,mul_div_cancel_right₀ _ (by exact_mod_cast ha)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he|he
    · rw [he]
      exact isIntegral_intCast _
    rw [he]
    exact (isIntegral_intCast _).neg
  rw [← hw,← div_pow]
  exact (integral_det_aux P hb univ V hV (by simp)).pow _

theorem le_of_integral {a : ℚ} (ha : a ≠ 0) {d : ℕ} (hd : d ≠ 0)
    (h : IsIntegral ℤ ((d:ℂ)^2 / a)) : |(a:ℝ)| ≤ (d:ℝ)^2 := by
  have hi : IsIntegral ℤ ((d:ℚ)^2/a) :=
    (isIntegral_ratCast_iff (K := ℂ)).mp (by push_cast; exact h)
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [algebraMap_int_eq,eq_div_iff ha] at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply (pow_ne_zero 2 (show (d:ℚ) ≠ 0 by exact_mod_cast hd))
    simpa using hk.symm
  have hb : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have hr : (k:ℝ)*a = (d:ℝ)^2 := by exact_mod_cast hk
  calc
    _ ≤ |(k:ℝ)| * |(a:ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hb
    _ = _ := by rw [← abs_mul, hr, abs_of_nonneg (sq_nonneg _)]

end XXZ.Step61.Fixed.Anchor

