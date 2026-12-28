import AnnalsGibbs.DVIIIRatBlocks
import AnnalsGibbs.DVIIIRatJoint
import AnnalsGibbs.DVIIIRatHS

/-! Rational normalized Hilbert-Schmidt bounds in the open strip. The path bound is uniform for all words after summing their squared matrix entries, in every physical ordering. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion.Spin (EndSpace depth opposite depth_le opposite_spec spinLift lowerIndex higherIndex reflected residue residue_trace Label residue_continuous trace_continuous)
set_option maxHeartbeats 1150000
variable {M k : ℕ} {η v : ℂ} {G H : EndSpace M} {Q : EndSpace M → ℝ}

open Step61.Site.Fusion.Spin.MetricForm (form_smul)
open ScalarQuotient PassNorm
variable {m : ℕ} {x t : ℝ}

theorem local_sq (hm : 0 < m) {T : Type} [TopologicalSpace T] {u y : T → ℝ}
    (hu : Continuous u) (hy : Continuous y)
    (h : ∀ z, |y z| < 1) (hx : ∀ z, u z ≠ 0) (s : T) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ z in 𝓝 s, ∀ n (p : Equiv.Perm (Fin n)) (i j : Coord m),
      meanSq (entry m I (pt m (u z) (y z)) p i j)
        ≤ B * Real.exp (-γ*n) := by
  let Q (z : T) := value m (y z)
  let η (z : T) := I
  let v (z : T) := pt m (u z) (y z)
  have hη : Continuous η := continuous_const
  have hv : Continuous v := by unfold v pt;fun_prop
  have hc := value_cont (y:=y) m hy h
  have hQ : ∀ z (c : ℂ) G, Q z (c • G) = ‖c‖^2*Q z G := fun _ => form_smul _ _
  obtain ⟨C,hC,hnear⟩ := field_near Q s hc hQ (value_positive m (h s) (hx s))
  have hs := h s
  obtain ⟨r,hr,hr',he⟩ := Rational.near_ratio (Q:=Q) hη hv hc hQ
    (strict_pt m hs (hx s))
  obtain ⟨B,γ,hB,hγ,hg⟩ := geometric_blocks (N:=3*m) hr hr' (by omega)
  obtain ⟨D,hD,hd⟩ := bound_units (Q:=Q) hc s
  refine ⟨(4*C+1)*D*B,γ,by positivity,hγ,?_⟩
  filter_upwards [hnear,he,hd] with z hz hb hunit n p i j
  have hf := (pt_shifts m (y z) (hx z)).factor_pos m
  have hw := (conserved m (h z) (hx z)).blocks hm hr hb n (residue (unit j)) (residue_trace _)
  refine (Rational.entry_bound hz p i j).trans ?_
  apply (div_le_iff₀ (pow_pos hf n)).mpr
  have ht := hw.trans (mul_le_mul_of_nonneg_left (hunit j)
    (mul_nonneg (pow_nonneg hr _) (pow_nonneg hf.le _)))
  have ht' := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hg n) (pow_nonneg hf.le _)) hD.le)
  refine (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 4*C)).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity)).trans_eq ?_
  change _ = _ * (factor m (η z) (v z))^n
  ring


theorem actual_meanSq (hm : 0 < m) (ht : |t| < 1) (hx : x ≠ 0) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ n (p : Equiv.Perm (Fin n)) (i j : Coord m),
      meanSq (entry m I (pt m x t) p i j) ≤ B * Real.exp (-γ*n) := by
  obtain ⟨B,γ,hB,hγ,he⟩ := local_sq hm (u:=fun _ : Unit => x) (y:=fun _ => t) continuous_const continuous_const
    (fun _ : Unit => ht) (fun _ => hx) ()
  exact ⟨B,γ,hB,hγ,he.self_of_nhds⟩

#print axioms local_sq
#print axioms actual_meanSq
end XXZ.AnnalsGibbs.Product.Rational
end