import XXZ.PhaseFourGAngleKernelBound


/-! Step 70 §5.1. Uniform estimate on each row of the Euclidean algorithm. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace XXZ.Step70.Angles

variable {u v : ℕ} {R A B α : ℝ}

theorem stringDensity_decomp (hu : 0 < u) (hv : 0 < v) (A B x : ℝ) :
    stringDensity u v A B x = stringMass u v *
      (v*densityKernel A x + (u:ℝ)/2 * (densityKernel A x - densityKernel (A-2*B) x)) := by
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  rw [stringDensity,stringMass]
  field_simp
  ring

theorem stringDensity_bound (hu : 0 < u) (hv : 0 < v)
    (hR : R ∈ Ico (0:ℝ) 1) (hA : A ≤ R) (hB : 0 < B) (h : B < A)
    (hi : u*B+v*A = 1) (x : ℝ) :
    stringDensity u v A B x ≤ stringMass u v * (densityBound R * exp (-|x|)) := by
  have ha : |A| ≤ R := by rwa [abs_of_pos (hB.trans h)]
  have hc : |A-2*B| ≤ R := abs_le.mpr ⟨by linarith,by linarith⟩
  have h1 := (le_abs_self _).trans (densityKernel_bound hR ha x)
  rw [abs_of_pos (hB.trans h)] at h1
  have h2 := (le_abs_self _).trans (densityKernel_sub_bound hR ha hc x)
  rw [sub_sub_cancel,abs_of_pos (show 0 < 2*B by positivity)] at h2
  have hm : 0 ≤ stringMass u v := by unfold stringMass; positivity
  rw [stringDensity_decomp hu hv]
  refine mul_le_mul_of_nonneg_left ?_ hm
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg v))
    (mul_le_mul_of_nonneg_left h2 (show 0 ≤ (u:ℝ)/2 by positivity))).trans ?_
  exact le_of_eq (by linear_combination densityBound R * exp (-|x|) * hi)

theorem state_le (hα : α ∈ Ioo (0:ℝ) 1) (ha : 1-α ≤ R) (hb : α ≤ R) (n : ℕ) :
    (state α n).a α ≤ R ∧ (state α n).b α ≤ R := by
  induction n with
  | zero => simpa [state,Pair.start,Pair.a,Pair.b] using And.intro ha hb
  | succ n ih =>
    have h := state_active hα n
    rw [state,Pair.advance]
    split
    · exact ⟨by rw [Pair.a_left]; exact (sub_le_self _ h.2.1.le).trans ih.1,ih.2⟩
    split
    · exact ⟨ih.1,by rw [Pair.b_right]; exact (sub_le_self _ h.1.1.le).trans ih.2⟩
    exact ih

theorem rowDensity_bound (hα : α ∈ Ioo (0:ℝ) 1) (hR : R ∈ Ico (0:ℝ) 1)
    (ha : 1-α ≤ R) (hb : α ≤ R) (n : ℕ) (x : ℝ) :
    (state α n).rowDensity α x ≤
      (∫ t, (state α n).rowDensity α t) * (densityBound R * exp (-|x|)) := by
  have hr := state_le hα ha hb n
  have hp := state_active hα n
  generalize state α n = p at hp hr ⊢
  rcases lt_trichotomy (p.a α) (p.b α) with h | h | h
  · have he : p.v*p.a α + p.u*p.b α = 1 := by rw [add_comm,p.invariant]
    rw [Pair.rowDensity,ite_eq_right (not_lt.mpr h.le),ite_eq_left h,
      stringDensity_integral p.hv p.hu hp.2.2 hp.1.1 h he]
    exact stringDensity_bound p.hv p.hu hR hr.2 hp.1.1 h he x
  · simp [Pair.rowDensity,h]
  · rw [Pair.rowDensity,ite_eq_left h,stringDensity_integral p.hu p.hv hp.1.2 hp.2.1 h (p.invariant α)]
    exact stringDensity_bound p.hu p.hv hR hr.1 hp.2.1 h (p.invariant α) x

end XXZ.Step70.Angles
