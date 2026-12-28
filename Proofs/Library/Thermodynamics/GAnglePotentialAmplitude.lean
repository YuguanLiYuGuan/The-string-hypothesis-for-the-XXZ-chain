import XXZ.PhaseFourGAnglePotentialFrequency

/-! Step 68, step68_exact.md §3. We keep the coefficient of 1/a²
separate from the coefficient of π/a. Only the sum of the former
coefficients vanishes. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

def HasAmplitude (m : ℝ) (F : ℝ → ℝ) (v : ℝ) :=
  FrequencyIntegral (fun a => (m + π*a*F a)/a^2) v

namespace HasAmplitude

variable {m n v w : ℝ} {F G : ℝ → ℝ}

theorem add (h : HasAmplitude m F v) (k : HasAmplitude n G w) :
    HasAmplitude (m+n) (fun a => F a + G a) (v+w) := by
  exact (FrequencyIntegral.add h k).congr (fun _ _ => by ring) rfl

theorem sub (h : HasAmplitude m F v) (k : HasAmplitude n G w) :
    HasAmplitude (m-n) (fun a => F a - G a) (v-w) := by
  exact (FrequencyIntegral.sub h k).congr (fun _ _ => by ring) rfl

theorem const_mul (h : HasAmplitude m F v) (d : ℝ) :
    HasAmplitude (d*m) (fun a => d*F a) (d*v) := by
  exact (FrequencyIntegral.const_mul h d).congr (fun _ _ => by ring) rfl

theorem sum {ι : Type*} {f : ι → ℝ → ℝ} {u r : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, HasAmplitude (r i) (f i) (u i)) :
    HasAmplitude (∑ i ∈ s, r i) (fun a => ∑ i ∈ s, f i a) (∑ i ∈ s, u i) := by
  have k := FrequencyIntegral.sum (f:=fun i a => (r i + π*a*f i a)/a^2)
    (u:=u) s h
  refine k.congr ?_ rfl
  intro a _
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.mul_sum]

theorem congr (h : HasAmplitude m F v) (hm : m = n) (hF : ∀ a : ℝ, 0 < a → F a = G a)
    (hv : v = w) : HasAmplitude n G w := by
  refine FrequencyIntegral.congr h ?_ hv
  intro a ha
  rw [hm,hF a ha]

theorem integral (h : HasAmplitude 0 F v) :
    IntegrableOn (fun a => F a/a) (Ioi (0:ℝ)) ∧ v = ∫ a in Ioi (0:ℝ), F a/a := by
  have hi := FrequencyIntegral.const_mul h (1/π)
  have hs : FrequencyIntegral (fun a => F a/a) (1/π*v) := by
    refine hi.congr ?_ rfl
    intro a ha
    simp only [zero_add]
    field_simp
  refine ⟨hs.integrable,?_⟩
  have he := hs.eq
  rw [one_div,inv_mul_eq_div,div_left_inj₀ pi_ne_zero] at he
  exact he

end HasAmplitude

def foldedAngle (θ : ℝ) := (2*π) * Int.fract (θ/(2*π))
def angleFactor (θ a : ℝ) := cosh ((π-foldedAngle θ)*a)/sinh (π*a)

theorem foldedAngle_mem (θ : ℝ) : foldedAngle θ ∈ Ico 0 (2*π) :=
  ⟨mul_nonneg (by positivity) (Int.fract_nonneg _),
    mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)⟩

theorem foldedAngle_add (θ : ℝ) :
    foldedAngle θ + ⌊θ/(2*π)⌋*(2*π) = θ := by
  rw [foldedAngle,Int.fract,mul_sub,mul_div_cancel₀ _ (by positivity)]
  ring

theorem cylinderSymbol_periodic (θ a : ℝ) (n : ℤ) :
    cylinderSymbol (θ+n*(2*π)) a = cylinderSymbol θ a := by
  have he : logRemainder (θ+n*(2*π)) = logRemainder θ := by
    ext x
    rw [logRemainder,logRemainder,cylinderLog_periodic]
  rw [cylinderSymbol,he,cylinderSymbol]

theorem cylinderSymbol_factor (θ : ℝ) {a : ℝ} (ha : 0 < a) :
    cylinderSymbol θ a = π*a * angleFactor θ a := by
  have h := cylinderSymbol_periodic (foldedAngle θ) a ⌊θ/(2*π)⌋
  rw [foldedAngle_add] at h
  rw [h,cylinderSymbol_eq ha (Ico_subset_Icc_self (foldedAngle_mem θ)),angleFactor,mul_div_assoc]

theorem reference_amplitude {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*π)) :
    HasAmplitude (-2) (fun a => 2*cosh ((π-θ)*a)/sinh (π*a)) (-2*cylinderLog 0 θ) := by
  refine (reference_frequency hθ).congr ?_ rfl
  intro a ha
  rw [cylinderSymbol_eq ha (Ioo_subset_Icc_self hθ)]
  ring

variable {r t : DetRow} {d e : ℝ → ℝ}

def singleAmplitude (α : ℝ) (r : DetRow) (d : ℝ → ℝ) (a : ℝ) :=
  2*(r.len:ℝ) * (-(d a) * angleFactor (r.endpoint α) a)

def membersAmplitude (α : ℝ) (t : DetRow) (d e : ℝ → ℝ) (θ a : ℝ) :=
  ∑ j ∈ Finset.range t.len, -(d a*e a) * angleFactor (θ - t.member α j) a / 2

def pairAmplitude (α : ℝ) (r t : DetRow) (d e : ℝ → ℝ) (a : ℝ) :=
  let F := fun θ => membersAmplitude α t d e θ a
  ∑ i ∈ Finset.range r.len,
    ((F (r.member α i + 2*(π*α)) + F (r.member α i - 2*(π*α)))/2 -
       F (r.endpoint α + π*α) - F (r.endpoint α - π*α))

theorem single_amplitude (hr : r.Symmetric) (hp : InvertibleProfile r.density)
    (hd : ∀ a : ℝ, 0 < a → cosineTransform r.density a = d a) (α : ℝ) :
    HasAmplitude (2*r.weight) (singleAmplitude α r d) (axisDetSingle α r) := by
  refine ((axisSingle_frequency hr.1 hp (r.endpoint α)).const_mul (2*(r.len:ℝ))).congr ?_ rfl
  intro a ha
  rw [kernelFrequency,div_one,cylinderSymbol_factor _ ha,hd a ha,
    singleAmplitude,DetRow.weight,DetRow.mass]
  ring

theorem members_amplitude (hr : r.Symmetric) (ht : t.Symmetric)
    (hp : InvertibleProfile r.density)
    (hd : ∀ a : ℝ, 0 < a → cosineTransform r.density a = d a)
    (he : ∀ a : ℝ, 0 < a → cosineTransform t.density a = e a) (α θ : ℝ) :
    HasAmplitude (r.mass*t.weight/2) (membersAmplitude α t d e θ)
      (axisMembers α r t θ) := by
  have h (j : ℕ) :
      HasAmplitude (r.mass*t.mass/2)
        (fun a => -(d a*e a) * angleFactor (θ-t.member α j) a / 2)
        (axisPair r.density t.density 1 (θ-t.member α j)/2) := by
    refine ((axisPair_frequency hr.1 ht.1 hp (c:=1) le_rfl (θ-t.member α j)).const_mul
      (1/2)).congr ?_ (by ring)
    intro a ha
    rw [kernelFrequency,div_one,cylinderSymbol_factor _ ha,hd a ha,he a ha,DetRow.mass,DetRow.mass]
    ring
  have k := HasAmplitude.sum (f:=fun j a => -(d a*e a) * angleFactor (θ-t.member α j) a / 2)
    (r:=fun _ => r.mass*t.mass/2)
    (u:=fun j => axisPair r.density t.density 1 (θ-t.member α j)/2)
    (Finset.range t.len) (fun j _ => h j)
  refine k.congr ?_ (fun _ _ => rfl) rfl
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,DetRow.weight]
  ring

theorem pair_amplitude (hr : r.Symmetric) (ht : t.Symmetric)
    (hp : InvertibleProfile r.density)
    (hd : ∀ a : ℝ, 0 < a → cosineTransform r.density a = d a)
    (he : ∀ a : ℝ, 0 < a → cosineTransform t.density a = e a) (α : ℝ) :
    HasAmplitude (-(r.weight*t.weight)/2) (pairAmplitude α r t d e)
      (axisDetPair α r t) := by
  let F := axisMembers α r t
  let L := membersAmplitude α t d e
  let W := r.mass*t.weight/2
  let A := fun i => r.member α i + 2*(π*α)
  let B := fun i => r.member α i - 2*(π*α)
  let C := r.endpoint α + π*α
  let D := r.endpoint α - π*α
  have h := members_amplitude hr ht hp hd he α
  have k (i : ℕ) :
      HasAmplitude (-W) (fun a => (L (A i) a + L (B i) a)/2 - L C a - L D a)
        ((F (A i) + F (B i))/2 - F C - F D) := by
    refine (((((h (A i)).add (h (B i))).const_mul (1/2)).sub (h C)).sub (h D)).congr
      ?_ ?_ ?_
    · unfold W
      ring
    · intro a _
      unfold L
      ring
    · unfold F
      ring
  have hu := HasAmplitude.sum
    (f:=fun i a => (L (A i) a + L (B i) a)/2 - L C a - L D a)
    (r:=fun _ => -W) (u:=fun i => (F (A i) + F (B i))/2 - F C - F D)
    (Finset.range r.len) (fun i _ => k i)
  refine hu.congr ?_ (fun _ _ => rfl) rfl
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,DetRow.weight]
  unfold W
  ring

end XXZ.Step70.Angles
