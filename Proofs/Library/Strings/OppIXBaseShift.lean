import StringsIX.OppIXOpenPair
import StringsIX.CoreUnit
import AnnalsGibbs.NormEdgeFinal

/-! The terminal level need not satisfy Regular. We use the two copies
of the auxiliary representation with nonzero internal weights only,
via Reorder.Interior.norm_pair_of_U in AnnalsGibbs.NormPackPair and
PassNorm.Admissible.local_U in AnnalsGibbs.NormEdgeUniform.

Changing the spectral parameter by qπi multiplies the individual entries
of each row by signs from the two auxiliary indices and one overall sign.
The two signs from the factors of Spin.scalar cancel. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Filter Matrix Product XXZ.StringsIX.Returns
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 390000

open Model
variable {m n : ℕ}

theorem run_shift (η v : ℂ) (q : ℕ) (w : List Letter) (i j : Fin (m+1)) :
    run (fun x : Letter => block m η (v+q*(Real.pi:ℂ)*I) x.1 x.2) w i j *
        Gauge.sign q ^ j.val =
      Gauge.sign q ^ w.length * (Gauge.sign q ^ i.val *
        run (fun x : Letter => block m η v x.1 x.2) w i j) := by
  induction w generalizing i with
  | nil => by_cases h : i = j <;> simp [run_nil,h]
  | cons x w ih =>
    rw [run_cons,run_cons,Matrix.mul_apply,Matrix.mul_apply,List.length_cons,
      Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc,ih k]
    generalize run _ w k j = a
    rw [show block m η (v+q*(Real.pi:ℂ)*I) x.1 x.2 i k *
      (Gauge.sign q ^ w.length * (Gauge.sign q ^ k.val * a)) =
      Gauge.sign q ^ w.length * (block m η (v+q*(Real.pi:ℂ)*I) x.1 x.2 i k *
        Gauge.sign q ^ k.val) * a by ring, Gauge.shift,pow_succ]
    ring

theorem row_shift (η v : ℂ) (q : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin (m+1)) :
    row m η (v+q*(Real.pi:ℂ)*I) σ i j =
      (Gauge.sign q ^ n * Gauge.sign q ^ i.val / Gauge.sign q ^ j.val) • row m η v σ i j := by
  ext x y
  have h := run_shift η v q (letters σ x y) i j
  rw [letters_length] at h
  simp only [row_entry,Matrix.smul_apply,smul_eq_mul]
  simp only [run,letters,List.map_reverse,List.map_ofFn] at h
  rw [div_mul_eq_mul_div,eq_div_iff (by simp [Gauge.sign] : Gauge.sign q ^ j.val ≠ 0),
    mul_assoc (Gauge.sign q ^ n)]
  exact h

theorem scalar_shift (m : ℕ) (η v : ℂ) (q : ℕ) :
    Spin.scalar m η (v+q*(Real.pi:ℂ)*I) = Spin.scalar m η v := by
  rw [Spin.scalar,Spin.scalar,Spin.S,Spin.S,add_right_comm,Reorder.Fusion.Ends.sinh_period,
    Reorder.Fusion.Ends.sinh_period,mul_mul_mul_comm]
  rw [show (-1:ℂ)^q * (-1:ℂ)^q = 1 from Gauge.pair q,one_mul]

theorem norm_pair_shift (η v : ℂ) (q : ℕ) (σ : Equiv.Perm (Fin n))
    (i j : DoubleIndex m m) :
    let u := v+q*(Real.pi:ℂ)*I
    ‖Opp.pair m n η u (Spin.scalar m η u) 0 σ i j‖ =
      ‖Opp.pair m n η v (Spin.scalar m η v) 0 σ i j‖ := by
  dsimp only
  rw [scalar_shift,pair_zero,pair_zero,add_right_comm v _ η,row_shift,row_shift,
    Matrix.smul_mul,Matrix.mul_smul]
  simp only [norm_smul,norm_div,norm_mul,Gauge.unit,one_mul,div_one]

/-- The constant is independent of both auxiliary indices and of the
order of the sites. The angle can be a reduced rational multiple of π. -/
theorem admissible_pair {M : ℕ} {b : Bool} {t x y : ℝ}
    (h : PassNorm.Admissible (M+1) b t y) (hx : x ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ (L : ℕ) (σ : Equiv.Perm (Fin L)) (i j : DoubleIndex (M+1) (M+1)),
      let η := anisotropy t
      let v := point (M+1) b t x y
      ‖Opp.pair (M+1) L η v (Spin.scalar (M+1) η v) 0 σ i j‖ ≤ B := by
  let η := anisotropy t
  let v := point (M+1) b t x y
  let d : Data (M+1) (M+1) := ⟨η,v,Spin.scalar (M+1) η v,0,0,0⟩
  have hp : ScalarQuotient.Interior (M+1) d.η := Product.Recovery.interior_nonzero h.positive
  obtain ⟨H,hH⟩ := PassNorm.Admissible.local_U
    (show Continuous (fun _ : Unit => t) from continuous_const)
    (show Continuous (fun _ : Unit => x) from continuous_const)
    (show Continuous (fun _ : Unit => y) from continuous_const) (fun _ => h) (fun _ => hx) ()
  obtain ⟨C,hC⟩ := (Set.finite_range (fun p : Fin (M+2) × Fin (M+2) =>
    ‖wt (M+1) η p.1.val / wt (M+1) η p.2.val‖)).bddAbove
  have hw (i j : Fin (M+2)) : ‖wt (M+1) d.η i.val / wt (M+1) d.η j.val‖ ≤ |C| :=
    (hC (Set.mem_range_self (i,j))).trans (le_abs_self C)
  refine ⟨|C| * |H| + 1,by positivity,fun L σ i j => ?_⟩
  change ‖Opp.pair (M+1) L d.η d.v d.g 0 σ i j‖ ≤ _
  rw [pair_data d]
  exact (Interior.norm_pair_of_U (d:=d) hp rfl σ
    (hH.self_of_nhds L σ) (abs_nonneg C) hw i j).trans
    ((mul_le_mul_of_nonneg_left (le_abs_self H) (abs_nonneg C)).trans
      (le_add_of_nonneg_right zero_le_one))

#print axioms XXZ.StringsIX.Resonance.Opp.run_shift
#print axioms XXZ.StringsIX.Resonance.Opp.row_shift
#print axioms XXZ.StringsIX.Resonance.Opp.scalar_shift
#print axioms XXZ.StringsIX.Resonance.Opp.norm_pair_shift
#print axioms XXZ.StringsIX.Resonance.Opp.admissible_pair
end XXZ.StringsIX.Resonance.Opp
end
