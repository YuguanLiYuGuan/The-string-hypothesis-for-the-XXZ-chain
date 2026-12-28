import XXZ.PhaseThreePrimitivePoint
import XXZ.PhaseThreePrimitiveSumPhysical

/-! Ordinary spectral points for all the finite sums. At fixed size,
outside a finite set, every shifted Baxter denominator in a fixed row
is eventually nonzero. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused
open Step37 FusionPhysicalFrozenRows

variable {n : ℕ} {p : ℕ → Line n} {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}

def admissible (b : Fin (2*n) → ℂ) (z : ℂ) : Prop :=
  z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 ∧ ∀ r, z ≠ b r

theorem admissible_cofinite (b : Fin (2*n) → ℂ) :
    ∀ᶠ z in cofinite, admissible b z ∧ admissible b z⁻¹ := by
  have h : ∀ᶠ z in cofinite, admissible b z :=
    (eventually_cofinite_ne _).and ((eventually_cofinite_ne _).and
      ((eventually_cofinite_ne _).and (eventually_all.mpr fun r => eventually_cofinite_ne (b r))))
  filter_upwards [h,eventually_all.mpr (fun r => eventually_cofinite_ne ((b r)⁻¹))] with z hz hr
  refine ⟨hz,inv_ne_zero hz.1,?_,?_,?_⟩
  · exact fun e => hz.2.1 (by simpa using congrArg Inv.inv e)
  · exact fun e => hz.2.2.1 (by simpa using congrArg Inv.inv e)
  · exact fun r e => hr r (by simpa using congrArg Inv.inv e)

theorem admissible_layer {z : ℂ} (hz : admissible b z) (hb : ∀ r, b r ≠ 0) (e : ℤ) :
    layer f b e z ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  unfold factor
  split_ifs
  · exact neg_ne_zero.mpr (hb i)
  · exact hz.1
  · exact sub_ne_zero.mpr (hz.2.2.2 i)

theorem admissible_regular {z : ℂ} (hz : admissible b z) (hb : ∀ r, b r ≠ 0) (e : ℤ) :
    RegularAt f b e z := by
  refine ⟨?_,admissible_layer hz hb _,admissible_layer hz hb _⟩
  unfold edge
  split
  · exact fun h => hz.2.2.1 (eq_neg_of_add_eq_zero_left h)
  · simp

def familyA (p : ℕ → Line n) (i : ℕ) := FcWronskian.A n (p i).w

theorem family_balanced (g : Germ atTop (fun i => (p i).q) (familyA p) f b)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0)) (hb : ∀ r, b r ≠ 0) :
    ∑ r, f r = 0 := by
  apply balanced g (Eventually.of_forall fun i => (p i).q_ne) hq _ hb
  exact Eventually.of_forall fun i => by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact (FcWronskian.A_leading n (p i).w).2.2

theorem value_eq_W_eventually (g : Germ atTop (fun i => (p i).q) (familyA p) f b)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0)) (hb : ∀ r, b r ≠ 0)
    {z : ℂ} (hz : admissible b z) (j : ℕ) :
    ∀ᶠ i in atTop, value (p i) j z =
      ((-2:ℂ)⁻¹ * z^(2*n) * (if Even j then 1+z else 1)) *
        (p i).baxter ((p i).q^(j+1)*z⁻¹) * (p i).baxter ((p i).q^(j+1)*z) *
          FusionWidePhysical.W (2*n) (p i).q (familyA p i) j z := by
  have hn : ∀ᶠ i in atTop, ∀ k ∈ range (j+2),
      (p i).baxter ((p i).q^(-(j:ℤ)+2*(k:ℤ)-1)*z) ≠ 0 := by
    apply (eventually_all_finset _).mpr
    intro k _
    let e := -(j:ℤ)+2*(k:ℤ)-1
    have h := eval g (Eventually.of_forall fun i => (p i).q_ne) hq e
      (tendsto_const_nhds (x := z))
    exact (h.eventually_ne (admissible_layer hz hb e)).mono fun i hi =>
      fun ha => hi (by rw [show (familyA p i).eval ((p i).q^e*z) = 0 from ha,zero_div])
  have hl := hq.norm
  rw [norm_zero] at hl
  have hs := hl.mul_const ‖z‖
  rw [zero_mul] at hs
  filter_upwards [hn,hl.eventually (gt_mem_nhds (norm_pos_iff.mpr hz.1)),
    hs.eventually (gt_mem_nhds zero_lt_one)] with i hi h1 h2
  exact value_eq_W hz.1 (goodPoint_of_norm (p i) hz.2.1 hz.2.2.1 h1 h2)
    j (fun k hk => hi k (mem_range.mpr (by omega)))

end XXZ.Step61.Fixed.Comparison.Fused

namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37 FusionPhysicalFrozenRows

theorem small_frames (n : ℕ) : ∃ p : ℕ → Frame n, Tendsto (fun i => (p i).q) atTop (𝓝 0) := by
  choose p hp using fun i : ℕ => frame_exists n (show 0 < (i:ℝ)+1 by positivity)
  have hl : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨p,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  simp only [Frame.q,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,hp]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hl)

def Frame.line_germ {n : ℕ} {p : ℕ → Frame n} (a : Word n)
    {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}
    (g : Germ atTop (fun i => (p i).q) (fun i => FcWronskian.A n ((p i).line a).w) f b) :
    Germ atTop (fun i => ((p i).line a).q) (Fused.familyA (fun i => (p i).line a)) f b := by
  simp only [Frame.q_eq]
  exact g

end XXZ.Step61.Fixed.Comparison
