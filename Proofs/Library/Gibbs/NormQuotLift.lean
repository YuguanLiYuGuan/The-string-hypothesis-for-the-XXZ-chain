import AnnalsGibbs.NormQuotEntry

/-! The trace-zero representatives give a linear section independent of
the chain length. On a neighbourhood the squared coordinate norm on the
quotient controls the squared norm of the representative. For the latter
we use the maximum absolute row sum on the fixed auxiliary space.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Matrix Filter Finset
open scoped Topology
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 900000

open Paper117B.Periodic
open scoped Matrix.Norms.Operator Real
variable {M : ℕ} {η : ℂ} {T : Type} [TopologicalSpace T] {α : T → ℂ}

def quotientLift (hp : Regular M η) : After M →ₗ[ℂ] EndSpace M :=
  (traceless M).subtype ∘ₗ
    (LinearEquiv.ofBijective (quotient M η) (quotient_bijective hp)).symm.toLinearMap

theorem quotientLift_right (hp : Regular M η) (F : After M) :
    quotientMap M η (quotientLift hp F) = F :=
  (LinearEquiv.ofBijective (quotient M η) (quotient_bijective hp)).apply_symm_apply F

theorem quotientLift_trace (hp : Regular M η) (F : After M) :
    (quotientLift hp F).trace = 0 :=
  ((LinearEquiv.ofBijective (quotient M η) (quotient_bijective hp)).symm F).property

theorem quotientLift_local (hα : Continuous α) (hp : ∀ z, Regular M (α z)) (s : T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 s,
      (∀ F : After M, ‖quotientLift (hp z) F‖^2 ≤ C * sqNorm F) ∧
      (∀ A : EndSpace M, readNorm (α z) A ≤ C * ‖residue A‖^2) := by
  obtain ⟨C,hC,h⟩ := compare_near (s:=s) (M:=M) (Q:=fun _ G => ‖G‖^2)
    (W:=fun z => readNorm (α z)) (continuous_snd.norm.pow 2) (readNorm_continuous hα hp)
    (fun _ _ _ => by rw [norm_smul,mul_pow]) (fun z => readNorm_smul (α z))
    (fun _ hG _ => sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hG))
    (fun _ hG htr => readNorm_positive (hp s) hG htr)
  refine ⟨C,hC,h.mono ?_⟩
  intro z hz
  constructor
  · intro F
    have e := (hz _ (quotientLift_trace (hp z) F)).1
    rwa [readNorm,quotientLift_right] at e
  · intro A
    have e := (hz _ (residue_trace A)).2
    rwa [readNorm,residue_quotient (hp z) A] at e

theorem quotient_coefficients (hα : Continuous α) (hp : ∀ z, Regular (M+1) (α z)) (s : T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 s, ∀ (k l : Index M) (i j a b : Fin (M+2)),
      ‖quotientLift (hp z) (Pi.single l 1) i j *
        quotientMap (M+1) (α z) (Matrix.single a b 1) k‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := quotientLift_local hα hp s
  let R (a b : Fin (M+2)) := ‖residue (Matrix.single a b 1 : EndSpace (M+1))‖^2
  have hr (a b) : 0 ≤ R a b := sq_nonneg _
  refine ⟨√C * √(C * ∑ a, ∑ b, R a b),by positivity,h.mono ?_⟩
  rintro z ⟨hf,hg⟩ k l i j a b
  rw [norm_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (Real.sqrt_nonneg _)
  · refine (Matrix.norm_apply_le_linfty_opNorm _ _ _).trans (Real.le_sqrt_of_sq_le ?_)
    have hs : sqNorm (M:=M+1) (Pi.single l 1) = 1 := by
      simp [sqNorm,Pi.single_apply,apply_ite]
    exact (hf _).trans_eq (by rw [hs,mul_one])
  · apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ ((hg (Matrix.single a b 1)).trans (mul_le_mul_of_nonneg_left ?_ hC))
    · exact single_le_sum (f:=fun t =>
        ‖quotientMap (M+1) (α z) (Matrix.single a b 1) t‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ k)
    · exact (single_le_sum (f:=R a) (fun t _ => hr a t) (mem_univ b)).trans
        (single_le_sum (f:=fun u => ∑ t, R u t)
          (fun u _ => sum_nonneg fun t _ => hr u t) (mem_univ a))

#print axioms quotientLift
#print axioms quotientLift_right
#print axioms quotientLift_trace
#print axioms quotientLift_local
#print axioms quotient_coefficients
end XXZ.AnnalsGibbs.Product
end
