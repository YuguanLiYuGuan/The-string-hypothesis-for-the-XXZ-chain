import XXZ.PhaseFourGAngleWGrouped

/-! Step 69, step69_sum_alt.md (3). We use the signed residue A
measured in radians. In rational notation A is π σ Aᵢ/s. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles
namespace StringAngles

def argument (α : ℝ) (r : DetRow) (x : ℝ) := r.phase + x*(π*α)
def residue (α : ℝ) (r : DetRow) := π - argument α r r.len
def principal (θ : ℝ) := foldedAngle (θ+π) - π
def orientation (A : ℝ) : ℝ := if 0 ≤ A then 1 else -1

variable {a α θ : ℝ} {r t : DetRow}

theorem principal_add (θ : ℝ) :
    principal θ + ⌊(θ+π)/(2*π)⌋*(2*π) = θ := by
  unfold principal
  linarith [foldedAngle_add (θ+π)]

theorem principal_periodic (θ : ℝ) (n : ℤ) : principal (θ+n*(2*π)) = principal θ := by
  have hp : 2*π ≠ 0 := by positivity
  rw [principal,principal,foldedAngle,foldedAngle,
    show (θ+n*(2*π)+π)/(2*π) = (θ+π)/(2*π) + n by field_simp; ring,
    Int.fract_add_intCast]

theorem foldedAngle_eq (h : θ ∈ Ico 0 (2*π)) : foldedAngle θ = θ := by
  have hπ : 0 < 2*π := by positivity
  rw [foldedAngle,Int.fract_eq_self.mpr ⟨div_nonneg h.1 hπ.le,(div_lt_one hπ).mpr h.2⟩,
    mul_div_cancel₀ _ hπ.ne']

theorem principal_eq (h : |θ| < π) : principal θ = θ := by
  rcases abs_lt.mp h with ⟨h1,h2⟩
  rw [principal,foldedAngle_eq ⟨by linarith,by linarith⟩,add_sub_cancel_right]

theorem principal_eq_shift (h : |θ| < π) (n : ℤ) : principal (θ+n*(2*π)) = θ := by
  rw [principal_periodic,principal_eq h]

theorem angleFactor_eq (ha : 0 < a) (h : θ ∈ Icc 0 (2*π)) :
    sinh (π*a) * angleFactor θ a = cosh ((π-θ)*a) := by
  have h₁ := cylinderSymbol_factor θ ha
  rw [cylinderSymbol_eq ha h,mul_div_assoc] at h₁
  have h₂ := mul_left_cancel₀ (mul_pos pi_pos ha).ne' h₁
  rw [← h₂,mul_div_cancel₀ _ (sinh_pos_iff.mpr (mul_pos pi_pos ha)).ne']

theorem angleFactor_abs (ha : 0 < a) (h : |θ| ≤ 2*π) :
    sinh (π*a) * angleFactor θ a = cosh ((π-|θ|)*a) := by
  have hx : angleFactor |θ| a = angleFactor θ a := by
    rcases le_total 0 θ with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht,angleFactor_neg ha]
  rw [← hx]
  exact angleFactor_eq ha ⟨abs_nonneg _,h⟩

theorem angleFactor_endpoint (hr : r.Symmetric) (ha : 0 < a)
    (hA : |residue α r| ≤ π) :
    sinh (π*a) * angleFactor (r.endpoint α) a = cosh (residue α r*a) := by
  obtain ⟨m,hm⟩ := hr.2
  have he : r.endpoint α = -(π-residue α r) + m*(2*π) := by
    rw [DetRow.endpoint,residue,argument,hm]
    ring
  rcases abs_le.mp hA with ⟨h1,h2⟩
  rw [he,angleFactor_periodic ha,angleFactor_neg ha,
    angleFactor_eq ha (show π-residue α r ∈ Icc 0 (2*π) by constructor <;> linarith),
    sub_sub_cancel]

theorem cosh_residue_diff {A B : ℝ} (h : |B| ≤ |A|) (a : ℝ) :
    cosh ((π-|A+B|)*a) - cosh ((π-|A-B|)*a) =
      -2 * orientation A * sinh ((π-|A|)*a) * sinh (B*a) := by
  by_cases hA : 0 ≤ A
  · rw [abs_of_nonneg hA] at h
    rcases abs_le.mp h with ⟨h1,h2⟩
    rw [abs_of_nonneg (show 0 ≤ A+B by linarith),abs_of_nonneg (sub_nonneg.mpr h2),
      orientation,ite_eq_left hA,abs_of_nonneg hA,
      show (π-(A+B))*a = (π-A)*a - B*a by ring,
      show (π-(A-B))*a = (π-A)*a + B*a by ring,cosh_sub,cosh_add]
    ring
  · have h0 := (not_le.mp hA).le
    rw [abs_of_nonpos h0] at h
    rcases abs_le.mp h with ⟨h1,h2⟩
    rw [abs_of_nonpos (show A+B ≤ 0 by linarith),abs_of_nonpos (show A-B ≤ 0 by linarith),
      orientation,ite_eq_right hA,abs_of_nonpos h0,
      show (π - -(A+B))*a = (π - -A)*a + B*a by ring,
      show (π - -(A-B))*a = (π - -A)*a - B*a by ring,cosh_add,cosh_sub]
    ring

theorem rowFactor_endpoint_diff (ht : t.Symmetric) (ha : 0 < a)
    (hA : |residue α r| ≤ π) (hB : |residue α t| ≤ |residue α r|) :
    sinh (π*a) * (rowFactor α r t a (r.len + (t.len:ℝ)) -
      rowFactor α r t a (r.len - (t.len:ℝ))) =
      -2 * orientation (residue α r) * sinh ((π-|residue α r|)*a) * sinh (residue α t*a) := by
  obtain ⟨m,hm⟩ := ht.2
  have h1 : |residue α r+residue α t| ≤ 2*π := (abs_add_le _ _).trans (by linarith)
  have h2 : |residue α r-residue α t| ≤ 2*π := (abs_sub _ _).trans (by linarith)
  have hp : r.phase+t.phase + (r.len+(t.len:ℝ))*(π*α) =
      -(residue α r+residue α t) + ((1:ℤ):ℝ)*(2*π) := by
    unfold residue argument
    push_cast
    ring
  have hn : r.phase+t.phase + (r.len-(t.len:ℝ))*(π*α) =
      -(residue α r-residue α t) + m*(2*π) := by
    unfold residue argument
    rw [hm]
    ring
  rw [rowFactor,rowFactor,hp,hn,angleFactor_periodic ha,angleFactor_periodic ha,
    angleFactor_neg ha,angleFactor_neg ha,mul_sub,angleFactor_abs ha h1,
    angleFactor_abs ha h2,cosh_residue_diff hB]

end StringAngles
end XXZ.Step70.Angles
