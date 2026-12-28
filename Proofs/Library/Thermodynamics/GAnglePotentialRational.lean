import XXZ.PhaseFourGAnglePotentialAmplitude

/-! Step 68, step68_exact.md §3. An explicit finite formula in the row
variables, obtained before regrouping the sums by angles modulo 2π. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

def stringTransform (u v : ℕ) (A B a : ℝ) :=
  2*v / ((u:ℝ)+v) * (sinh (π*A*a) / u - sinh (π*(A-2*B)*a) / ((u:ℝ)+2*v)) /
    sinh (π*a)

def ordinaryTransform (α : ℝ) (n : ℕ) (a : ℝ) :=
  let q := state α n
  if q.b α < q.a α then stringTransform q.u q.v (q.a α) (q.b α) a
  else if q.a α < q.b α then stringTransform q.v q.u (q.b α) (q.a α) a
  else 0

def rationalTransform (α : ℝ) (s n : ℕ) (a : ℝ) :=
  let q := state α s
  if n < s then ordinaryTransform α n a
  else if n = s then 2*(q.v:ℝ)/((s:ℝ)*q.u) * sinh (π*a/s) / sinh (π*a)
  else if n = s+1 then 2*(q.u:ℝ)/((s:ℝ)*q.v) * sinh (π*a/s) / sinh (π*a)
  else 0

variable {α a : ℝ} {p s : ℕ}

theorem ordinaryTransform_eq (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) (ha : 0 < a) :
    cosineTransform (ordinaryRow α n).density a = ordinaryTransform α n a := by
  have h := state_active hα n
  simp only [ordinaryRow,Pair.rowDensity,ordinaryTransform]
  split
  · exact stringDensity_transform _ _ h.1.2 h.2.1 ‹_› ha
  split
  · exact stringDensity_transform _ _ h.2.2 h.1.1 ‹_› ha
  simp [cosineTransform]

theorem rationalTransform_eq (hα : α ∈ Ioo (0:ℝ) 1) (hs : 1 < s)
    (n : ℕ) (a : ℝ) (ha : 0 < a) :
    cosineTransform (rationalRow α s n).density a = rationalTransform α s n a := by
  simp only [rationalRow,rationalTransform]
  split
  · exact ordinaryTransform_eq hα n ha
  split
  · exact terminalDensity_transform _ _ hs ha
  split
  · exact terminalDensity_transform _ _ hs ha
  simp [DetRow.empty,cosineTransform]

def centerAmplitude (s : ℕ) (a : ℝ) :=
  -2*sinh (π*a/s)*cosh (π*a/s)/s / sinh (π*a)^2

theorem center_amplitude (hs : 1 < s) :
    HasAmplitude (2/(s:ℝ)^2) (centerAmplitude s)
      ((s:ℝ)/8 * axisPair (centerDensity s) (centerDensity s) s 0) := by
  have h := centerAxisDensity hs
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs.le
  have hu := one_pos.trans_le hs'
  refine ((axisPair_frequency h h (centerDensity_profile hs) hs' 0).const_mul
    ((s:ℝ)/8)).congr ?_ rfl
  intro a ha
  have hq := sinh_pos_iff.mpr (mul_pos pi_pos ha)
  have hz := sinh_pos_iff.mpr (div_pos (mul_pos pi_pos ha) hu)
  rw [kernelFrequency,centerAmplitude,(centerDensity_data hs).2.2,
    centerDensity_transform hs ha,cylinderSymbol_center (div_pos ha hu),← mul_div_assoc π a (s:ℝ)]
  field_simp
  ring

def axisAmplitude (α : ℝ) (s : ℕ) (a : ℝ) :=
  let R := rationalRow α s
  let d := rationalTransform α s
  (∑ j ∈ Finset.range (s+2), singleAmplitude α (R j) (d j) a) +
    ∑ j ∈ Finset.range (s+2), ∑ k ∈ Finset.range (s+2),
      pairAmplitude α (R j) (R k) (d j) (d k) a

theorem axis_amplitude (hα : α ∈ Ioo (0:ℝ) 1) (hs : 1 < s)
    (he : α*s = p) (hr : Nat.Coprime p s) :
    HasAmplitude (2-2/(s:ℝ)^2) (axisAmplitude α s) (axisDetIntegral α s) := by
  obtain ⟨U,hU,h1,h2⟩ := compact_interval hα
  have h0 : U ∈ Ico (0:ℝ) 1 := ⟨(hα.1.trans h2).le,hU⟩
  let J := Finset.range (s+2)
  let R := rationalRow α s
  let d := rationalTransform α s
  have h (n : ℕ) : (R n).Symmetric :=
    rationalRow_symmetric (rationalRow_bounded hα h0 (by linarith) h2.le hs n)
  have hp := rationalRow_profile hα hs
  have hd := rationalTransform_eq hα hs
  have hz (n : ℕ) (hn : n ∉ J) : (R n).weight = 0 := by
    unfold R
    simp [rationalRow_empty α hn,DetRow.empty,DetRow.weight]
  have hm : (∑ n ∈ J, (R n).weight) = 2 - 2/(s:ℝ) :=
    (tsum_eq_sum hz).symm.trans (rationalRow_weight_sum hα (by omega) he hr).tsum_eq
  have ht := HasAmplitude.sum (r:=fun j => 2*(R j).weight)
    (f:=fun j => singleAmplitude α (R j) (d j)) (u:=fun j => axisDetSingle α (R j)) J
    (fun j _ => single_amplitude (h j) (hp j) (hd j) α)
  have hu (j : ℕ) := HasAmplitude.sum (r:=fun k => -((R j).weight*(R k).weight)/2)
    (f:=fun k => pairAmplitude α (R j) (R k) (d j) (d k))
    (u:=fun k => axisDetPair α (R j) (R k)) J
    (fun k _ => pair_amplitude (h j) (h k) (hp j) (hd j) (hd k) α)
  have hv := HasAmplitude.sum (r:=fun j => ∑ k ∈ J, -((R j).weight*(R k).weight)/2)
    (f:=fun j a => ∑ k ∈ J, pairAmplitude α (R j) (R k) (d j) (d k) a)
    (u:=fun j => ∑ k ∈ J, axisDetPair α (R j) (R k)) J (fun j _ => hu j)
  refine (ht.add hv).congr ?_ (fun _ _ => rfl) rfl
  simp only [← Finset.sum_div,Finset.sum_neg_distrib,← Finset.mul_sum,← Finset.sum_mul,hm]
  ring

def rationalAmplitude (p s : ℕ) (a : ℝ) :=
  2*cosh ((π-2*(π*((p:ℝ)/s)))*a)/sinh (π*a) +
    axisAmplitude ((p:ℝ)/s) s a + centerAmplitude s a

theorem rational_amplitude (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) :
    HasAmplitude 0 (rationalAmplitude p s) (rationalDetValue p s) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hp.trans hs
  have hα : (p:ℝ)/s ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one hs').mpr (by exact_mod_cast hs)⟩
  have hθ : 2*(π*((p:ℝ)/s)) ∈ Ioo (0:ℝ) (2*π) := by
    exact ⟨by positivity,mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right pi_pos hα.2)
      (by norm_num)⟩
  have h1 := axis_amplitude hα (by omega) (div_mul_cancel₀ _ hs'.ne') hr
  have h2 := center_amplitude (s:=s) (by omega)
  exact (((reference_amplitude hθ).add h1).add h2).congr (by ring)
    (fun _ _ => rfl) (rationalDetValue_eq_axis hp hs hr).symm

theorem rationalDetValue_integral (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) :
    IntegrableOn (fun a => rationalAmplitude p s a / a) (Ioi (0:ℝ)) ∧
    rationalDetValue p s = ∫ a in Ioi (0:ℝ), rationalAmplitude p s a / a :=
  (rational_amplitude hp hs hr).integral

/-- The numerator divided by sinh(s z), before regrouping by the angle. -/
def directQuotient (p s : ℕ) (z : ℝ) :=
  2*sinh (s*z)*cosh (s*z-2*p*z) +
    sinh (s*z)^2 * axisAmplitude ((p:ℝ)/s) s (s/π*z) -
    2*sinh z*cosh z/s

theorem directQuotient_eq (p : ℕ) (hs : 0 < s) {z : ℝ} (hz : 0 < z) :
    (s/π) * (rationalAmplitude p s (s/π*z) / (s/π*z)) =
      directQuotient p s z / (z*sinh (s*z)^2) := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hy := sinh_pos_iff.mpr (mul_pos hs' hz)
  rw [rationalAmplitude,directQuotient,centerAmplitude,
    show (π-2*(π*((p:ℝ)/s)))*(s/π*z) = s*z-2*p*z by field_simp,
    show π*(s/π*z) = s*z by field_simp,mul_div_cancel_left₀ z hs'.ne']
  field_simp
  ring

theorem directQuotient_integral (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) :
    IntegrableOn (fun z => directQuotient p s z / (z*sinh (s*z)^2)) (Ioi (0:ℝ)) ∧
    rationalDetValue p s = ∫ z in Ioi (0:ℝ), directQuotient p s z / (z*sinh (s*z)^2) := by
  let g (a : ℝ) := rationalAmplitude p s a / a
  have hb : 0 < (s:ℝ)/π := div_pos (Nat.cast_pos.mpr (hp.trans hs)) pi_pos
  obtain ⟨hi,he⟩ := rationalDetValue_integral hp hs hr
  have hu : IntegrableOn (fun z => g (s/π*z)) (Ioi (0:ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff g 0 hb).mpr (by simpa [g] using hi)
  have h : (fun z => s/π * g (s/π*z)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun z => directQuotient p s z/(z*sinh (s*z)^2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact directQuotient_eq p (hp.trans hs) hz
  refine ⟨(hu.const_mul _).congr h,?_⟩
  rw [← integral_congr_ae h,integral_const_mul,← smul_eq_mul,
    integral_comp_mul_left_Ioi' g 0 hb,mul_zero]
  exact he

theorem scatteringIntegral_eq_of_direct (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s)
    (h : ∀ z : ℝ, 0 < z → scatteringQuotient p s z = directQuotient p s z) :
    scatteringIntegral p s = rationalDetValue p s := by
  rw [scatteringIntegral,(directQuotient_integral hp hs hr).2]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [h z hz]

theorem detIntegral_G_of_direct (hα : α ∈ Ioo (0:ℝ) (1/2)) (hi : Irrational α)
    (h : ∀ p s : ℕ, 0 < p → 2*p < s → Nat.Coprime p s →
      ∀ z : ℝ, 0 < z → scatteringQuotient p s z = directQuotient p s z) :
    -2*log (sin (π*α)) + detIntegral α (ordinaryRow α) = G α := by
  exact detIntegral_G_of_scattering hα hi fun _ _ hp hs hr =>
    scatteringIntegral_eq_of_direct hp (by omega) hr (h _ _ hp hs hr)

end XXZ.Step70.Angles
