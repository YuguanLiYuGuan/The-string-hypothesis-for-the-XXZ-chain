import XXZ.Paper93BSinh

/-! Frozen 93B, (fus-rho), (arith-N) and the value in (lim-G).
Use the combined rows on the positive half-line. No limiting density
is prescribed for the individual centre polynomial of a retained group. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Paper93B.Merged
open Step70.Angles Step70.Angles.StringAngles

variable {α z : ℝ} {p s i : ℕ}

/-- The coefficient s/(2u) here multiplies (4/s) K_{1/s}, giving (2/u) K_{1/s}.
The length and phase are those of the Euclidean table. -/
def row (α : ℝ) (s i : ℕ) : DetRow :=
  let r := rationalRow α s i
  { r with density := if i < s then r.density
      else fun x => (s:ℝ)/(2*r.len)*centerDensity s x }

theorem ordinary (α : ℝ) (hi : i < s) : row α s i = ordinaryRow α i := by
  simp only [row,ite_eq_left hi,rationalRow]

theorem terminal (α : ℝ) (hs : 1 < s) :
    let w := state α s
    (row α s s).density = (fun x => 2/(w.u:ℝ)*densityKernel (1/(s:ℝ)) x) ∧
    (row α s (s+1)).density = (fun x => 2/(w.v:ℝ)*densityKernel (1/(s:ℝ)) x) := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : 0 < ((state α s).u:ℝ) := Nat.cast_pos.mpr (state α s).hu
  have hv : 0 < ((state α s).v:ℝ) := Nat.cast_pos.mpr (state α s).hv
  simp only [row,rationalRow,lt_self_iff_false,Nat.not_succ_lt_self,Nat.succ_ne_self,
    ite_false,ite_true,DetRow.terminal,centerDensity]
  constructor <;> funext x <;> field_simp <;> norm_num

theorem weight_sum (hα : α ∈ Ioo (0:ℝ) 1) (hs : 1 < s) (he : α*s = p) (hr : Nat.Coprime p s) :
    (∑ i ∈ Finset.range (s+2), (row α s i).weight) = 2 := by
  have h := rational_lengths hα (by omega) he hr
  have h₀ : (∑ i ∈ Finset.range s, (row α s i).weight) =
      ∑ i ∈ Finset.range s, rowMass α i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ordinary α (Finset.mem_range.mp hi),ordinaryRow_weight]
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : 0 < ((state α s).u:ℝ) := Nat.cast_pos.mpr (state α s).hu
  have hv : 0 < ((state α s).v:ℝ) := Nat.cast_pos.mpr (state α s).hv
  rw [Finset.sum_range_succ,Finset.sum_range_succ,h₀,mass_used hα,Pair.remainder,
    remainingMass,← Nat.cast_add,h]
  simp only [row,rationalRow,lt_self_iff_false,Nat.not_succ_lt_self,Nat.succ_ne_self,
    ite_false,ite_true,DetRow.terminal,DetRow.weight,DetRow.mass,integral_const_mul,
    (centerDensity_data hs).2.2]
  field_simp
  ring

private theorem angle (hp : 0 < p) (hs : p < s) : (p:ℝ)/s ∈ Ioo (0:ℝ) 1 := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (hp.trans hs)
  exact ⟨by positivity,(div_lt_one hs').mpr (by exact_mod_cast hs)⟩

theorem symmetric (hp : 0 < p) (hs : p < s) (i : ℕ) :
    (row ((p:ℝ)/s) s i).Symmetric := by
  have h := rationalRow_symm hp hs i
  refine ⟨?_,h.2⟩
  simp only [row]
  split
  · exact h.1
  have hc := centerAxisDensity (s:=s) (by omega)
  let d := (s:ℝ)/(2*(rationalRow ((p:ℝ)/s) s i).len)
  obtain ⟨C,hC⟩ := hc.bound
  refine ⟨hc.integrable.const_mul _,measurable_const.mul hc.measurable,
    fun x => by rw [hc.even],⟨|d| * C,fun x => ?_⟩⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

theorem profile (hα : α ∈ Ioo (0:ℝ) 1) (hs : 1 < s) (i : ℕ) :
    InvertibleProfile (row α s i).density := by
  simp only [row]
  split
  · exact rationalRow_profile hα hs i
  exact (centerDensity_profile hs).const_mul _

def transform (α : ℝ) (s i : ℕ) := cosineTransform (row α s i).density

theorem scaled (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hz : 0 < z)
    (hi : i ∈ Finset.range (s+2)) :
    sinh (s*z)*transform ((p:ℝ)/s) s i (s/π*z) = (Sinh.shifted ((p:ℝ)/s) s z i).r := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (hp.trans hs)
  have hy := sinh_pos_iff.mpr (mul_pos hs' hz)
  have ha := mul_pos (div_pos hs' pi_pos) hz
  by_cases h : i < s
  · simp only [transform,row,ite_eq_left h,rationalTransform_eq (s:=s) (angle hp hs) (by omega) i _ ha,
      Sinh.shifted,Sinh.combined,actualEntry,entryFor]
  have ht := Sinh.terminal hp hs hr hz
  rw [Finset.mem_range] at hi
  rcases (show i = s ∨ i = s+1 by omega) with hi₁|hi₁ <;> subst i
  · rw [ht.1]
    have hu : 0 < ((state ((p:ℝ)/s) s).u:ℝ) := Nat.cast_pos.mpr (state ((p:ℝ)/s) s).hu
    simp only [transform,row,rationalRow,lt_self_iff_false,ite_false,ite_true,DetRow.terminal,
      cosineTransform_const_mul,centerDensity_transform (s:=s) (by omega) ha,
      show π*(s/π*z) = s*z by field_simp,mul_div_cancel_left₀ z hs'.ne']
    field_simp
    norm_num
  · rw [ht.2]
    have hv : 0 < ((state ((p:ℝ)/s) s).v:ℝ) := Nat.cast_pos.mpr (state ((p:ℝ)/s) s).hv
    simp only [transform,row,rationalRow,Nat.not_succ_lt_self,Nat.succ_ne_self,ite_false,
      ite_true,DetRow.terminal,cosineTransform_const_mul,centerDensity_transform (s:=s) (by omega) ha,
      show π*(s/π*z) = s*z by field_simp,mul_div_cancel_left₀ z hs'.ne']
    field_simp
    norm_num

/-- The finite A_a on the positive half-line, with member and endpoint terms. -/
def energy (α : ℝ) (s : ℕ) (R : ℕ → DetRow) :=
  (∑ i ∈ Finset.range (s+2), detSingle α (R i)) +
    ∑ i ∈ Finset.range (s+2), ∑ j ∈ Finset.range (s+2), detPair α (R i) (R j)

def value (p s : ℕ) := -2*log (sin (π*((p:ℝ)/s))) +
  energy ((p:ℝ)/s) s (row ((p:ℝ)/s) s)

private def axis (α : ℝ) (s : ℕ) (R : ℕ → DetRow) :=
  (∑ i ∈ Finset.range (s+2), axisDetSingle α (R i)) +
    ∑ i ∈ Finset.range (s+2), ∑ j ∈ Finset.range (s+2), axisDetPair α (R i) (R j)

private theorem axis_eq (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) :
    value p s = -2*cylinderLog 0 (2*(π*((p:ℝ)/s))) + axis ((p:ℝ)/s) s (row ((p:ℝ)/s) s) := by
  have hα := angle hp hs
  have hs' := (Nat.cast_pos (α:=ℝ)).mpr (hp.trans hs)
  have hθ := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hα.1) (mul_lt_of_lt_one_right pi_pos hα.2)
  have hm := weight_sum hα (s:=s) (by omega) (div_mul_cancel₀ _ hs'.ne') hr
  have h := symmetric hp hs
  rw [value,cylinderLog_origin hθ,energy,axis]
  simp only [detSingle_axis (h _),detPair_axis (h _) (h _),Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_div,← Finset.mul_sum,hm]
  ring

private def terms (α : ℝ) (s : ℕ) (a : ℝ) :=
  let R := row α s
  let d := transform α s
  (∑ i ∈ Finset.range (s+2), singleAmplitude α (R i) (d i) a) +
    ∑ i ∈ Finset.range (s+2), ∑ j ∈ Finset.range (s+2),
      pairAmplitude α (R i) (R j) (d i) (d j) a

private theorem axis_terms (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) :
    HasAmplitude 2 (terms ((p:ℝ)/s) s) (axis ((p:ℝ)/s) s (row ((p:ℝ)/s) s)) := by
  let α := (p:ℝ)/s
  let J := Finset.range (s+2)
  let R := row α s
  let d := transform α s
  have h (i : ℕ) : (R i).Symmetric := symmetric hp hs i
  have hP (i : ℕ) : InvertibleProfile (R i).density := profile (angle hp hs) (by omega) i
  have hd (i : ℕ) (a : ℝ) (_ : 0 < a) : cosineTransform (R i).density a = d i a := rfl
  have hs' := (Nat.cast_pos (α:=ℝ)).mpr (hp.trans hs)
  have hm : (∑ i ∈ J, (R i).weight) = 2 :=
    weight_sum (angle hp hs) (by omega) (div_mul_cancel₀ _ hs'.ne') hr
  have ht := HasAmplitude.sum (r:=fun j => 2*(R j).weight)
    (f:=fun j => singleAmplitude α (R j) (d j)) (u:=fun j => axisDetSingle α (R j)) J
    (fun j _ => single_amplitude (h j) (hP j) (hd j) α)
  have hu (j : ℕ) := HasAmplitude.sum (r:=fun k => -((R j).weight*(R k).weight)/2)
    (f:=fun k => pairAmplitude α (R j) (R k) (d j) (d k))
    (u:=fun k => axisDetPair α (R j) (R k)) J
    (fun k _ => pair_amplitude (h j) (h k) (hP j) (hd j) (hd k) α)
  have hv := HasAmplitude.sum (r:=fun j => ∑ k ∈ J, -((R j).weight*(R k).weight)/2)
    (f:=fun j a => ∑ k ∈ J, pairAmplitude α (R j) (R k) (d j) (d k) a)
    (u:=fun j => ∑ k ∈ J, axisDetPair α (R j) (R k)) J (fun j _ => hu j)
  refine (ht.add hv).congr ?_ (fun _ _ => rfl) rfl
  simp only [← Finset.sum_div,Finset.sum_neg_distrib,← Finset.mul_sum,← Finset.sum_mul,hm]
  ring

private def amplitude (p s : ℕ) (a : ℝ) :=
  2*cosh ((π-2*(π*((p:ℝ)/s)))*a)/sinh (π*a) + terms ((p:ℝ)/s) s a

private theorem amplitude_eq (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) :
    HasAmplitude 0 (amplitude p s) (value p s) := by
  have hα := angle hp hs
  have hs₀ := hp.trans hs
  have hθ : 2*(π*((p:ℝ)/s)) ∈ Ioo (0:ℝ) (2*π) :=
    ⟨by positivity,mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right pi_pos hα.2) (by norm_num)⟩
  exact ((reference_amplitude hθ).add (axis_terms hp hs hr)).congr (by ring)
    (fun _ _ => rfl) (axis_eq hp hs hr).symm

private theorem numerator (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hz : 0 < z) :
    Sinh.NoverY p s z = 2*sinh (s*z)*cosh (s*z-2*p*z) +
      sinh (s*z)^2 * terms ((p:ℝ)/s) s (s/π*z) := by
  let α := (p:ℝ)/s
  let Y := sinh (s*z)
  let a := (s:ℝ)/π*z
  let J := Finset.range (s+2)
  let R := row α s
  let d := transform α s
  have hy : 0 < Y := sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr (hp.trans hs)) hz)
  have ha : 0 < a := mul_pos (div_pos (Nat.cast_pos.mpr (hp.trans hs)) pi_pos) hz
  have h₁ : linearRows J R d α a Y =
      -2 * ∑ i ∈ J, (rationalRow α s i).len * (Sinh.shifted α s z i).r *
        (Y * angleFactor ((rationalRow α s i).endpoint α) a) := by
    rw [linearRows]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have h : Y*d i a = (Sinh.shifted α s z i).r := scaled hp hs hr hz hi
    rw [h]
    rfl
  have h₂ : quadraticRows J R d α a Y =
      (∑ i ∈ J, ∑ j ∈ J, (Sinh.shifted α s z i).r*(Sinh.shifted α s z j).r*
        Sinh.Wij α s z i j)/(2*Y) := by
    rw [quadraticRows]
    congr 1
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi' : Y*d i a = (Sinh.shifted α s z i).r := scaled hp hs hr hz hi
    have hj' : Y*d j a = (Sinh.shifted α s z j).r := scaled hp hs hr hz hj
    rw [hi',hj']
    rfl
  have ht : Y^2 * terms α s a = linearRows J R d α a Y + quadraticRows J R d α a Y := by
    rw [linearRows_eq,quadraticRows_eq (symmetric hp hs) ha hy,← mul_add]
    rfl
  rw [h₁,h₂] at ht
  change Sinh.NoverY p s z = 2*Y*cosh (s*z-2*p*z) + Y^2 * terms α s a
  rw [ht]
  simp only [Sinh.NoverY,α,Y,a,J]
  ring

theorem integral (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) :
    IntegrableOn (fun z => Sinh.NoverY p s z/(z*sinh (s*z)^2)) (Ioi (0:ℝ)) ∧
      value p s = ∫ z in Ioi (0:ℝ), Sinh.NoverY p s z/(z*sinh (s*z)^2) := by
  let g (a : ℝ) := amplitude p s a/a
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (hp.trans hs)
  have hb : 0 < (s:ℝ)/π := div_pos hs' pi_pos
  obtain ⟨hi,he⟩ := (amplitude_eq hp hs hr).integral
  have hu : IntegrableOn (fun z => g (s/π*z)) (Ioi (0:ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff g 0 hb).mpr (by simpa [g] using hi)
  have h : (fun z => s/π * g (s/π*z)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun z => Sinh.NoverY p s z/(z*sinh (s*z)^2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hy := sinh_pos_iff.mpr (mul_pos hs' hz)
    unfold g
    rw [amplitude,numerator hp hs hr hz,
      show (π-2*(π*((p:ℝ)/s)))*(s/π*z) = s*z-2*p*z by field_simp,
      show π*(s/π*z) = s*z by field_simp]
    field_simp
  refine ⟨(hu.const_mul _).congr h,?_⟩
  rw [← integral_congr_ae h,integral_const_mul,← smul_eq_mul,
    integral_comp_mul_left_Ioi' g 0 hb,mul_zero]
  exact he

theorem value_eq_rationalDetValue (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) :
    value p s = rationalDetValue p s := by
  rw [(integral hp hs hr).2,(directQuotient_integral hp hs hr).2]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Sinh.combined_eq_row hp hs hr hz,directQuotient_eq_row hp hs hz]

theorem value_eq_G (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) :
    value p s = G ((p:ℝ)/s) :=
  (value_eq_rationalDetValue hp hs hr).trans (rationalDetValue_eq_G hp hs hr)

theorem energy_eq (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) :
    energy ((p:ℝ)/s) s (row ((p:ℝ)/s) s) =
      detIntegral ((p:ℝ)/s) (rationalRow ((p:ℝ)/s) s) + (s:ℝ)/4*centerEnergy p s := by
  have h := value_eq_rationalDetValue hp hs hr
  rw [value,rationalDetValue,add_assoc] at h
  exact add_left_cancel h

#print axioms XXZ.Paper93B.Merged.integral
#print axioms XXZ.Paper93B.Merged.value_eq_G
#print axioms XXZ.Paper93B.Merged.energy_eq
#print axioms XXZ.Paper93B.Merged.terminal
#print axioms XXZ.Paper93B.Merged.weight_sum
end XXZ.Paper93B.Merged
