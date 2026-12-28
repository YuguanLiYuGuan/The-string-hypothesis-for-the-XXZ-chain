import XXZ.Paper93BHSLineDiagonal

/-! Local analytic labelling of a commuting family at a point with simple
joint spectrum. No normality, positivity or self-adjointness is assumed. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.HS
variable {ι κ E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Z : E → κ → Matrix ι ι ℂ} {W : Matrix ι ι ℂ} {x : ι → κ → ℂ}

omit [Fintype κ] in
private theorem basis_move {U V : κ → Matrix ι ι ℂ} (hw : IsUnit W.det)
    (he : ∀ j, U j * W = W * V j) (y : κ → ℂ) : Line.Joint U y ↔ Line.Joint V y := by
  have inj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hw)
  constructor
  · rintro ⟨u,hu,h⟩
    let v := W⁻¹ *ᵥ u
    have h0 : W *ᵥ v = u := by
      unfold v
      rw [mulVec_mulVec,mul_nonsing_inv _ hw,one_mulVec]
    refine ⟨v,fun hz => hu (h0.symm.trans (by rw [hz,mulVec_zero])),fun j => ?_⟩
    apply inj
    change W *ᵥ (V j *ᵥ v) = W *ᵥ (y j • v)
    rw [mulVec_mulVec,←he,←mulVec_mulVec,h0,h,mulVec_smul,h0]
  · rintro ⟨u,hu,h⟩
    refine ⟨W *ᵥ u,fun hz => hu (inj (hz.trans (mulVec_zero _).symm)),fun j => ?_⟩
    rw [mulVec_mulVec,he,←mulVec_mulVec,h,mulVec_smul]

theorem joint_line_unique (ha : ∀ j, AnalyticAt ℂ (fun t => Z t j) 0)
    (hc : ∀ᶠ t in 𝓝 (0:E), ∀ j k, Commute (Z t j) (Z t k))
    (hw : IsUnit W.det) (hx : Function.Injective x)
    (hd : ∀ j, Z 0 j * W = W * Matrix.diagonal (fun i => x i j)) (i : ι) :
    ∃ χ : E → κ → ℂ, AnalyticAt ℂ χ 0 ∧ χ 0 = x i ∧
      (∀ᶠ t in 𝓝 (0:E), ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ j, Z t j *ᵥ v = χ t j • v) ∧
      (∀ᶠ p in 𝓝 ((0:E),x i), (∃ v : ι → ℂ, v ≠ 0 ∧
        ∀ j, Z p.1 j *ᵥ v = p.2 j • v) → χ p.1 = p.2) := by
  let U := fun t j => W⁻¹ * (Z t j * W)
  have hu (t : E) j : Z t j * W = W * U t j := by
    unfold U
    rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hw,one_mul]
  have ha' : ∀ j, AnalyticAt ℂ (fun t => U t j) 0 := fun j =>
    (show AnalyticAt ℂ (fun _ : E => W⁻¹) 0 from analyticAt_const).mul
      ((ha j).mul (show AnalyticAt ℂ (fun _ : E => W) 0 from analyticAt_const))
  have hd' (j : κ) : U 0 j = diagonal (fun i => x i j) := by
    unfold U
    rw [hd,←Matrix.mul_assoc,nonsing_inv_mul _ hw,one_mul]
  have hprod (t : E) j k : U t j * U t k = W⁻¹ * ((Z t j * Z t k) * W) := by
    rw [Matrix.mul_assoc (Z t j),hu t k,←Matrix.mul_assoc (Z t j),←Matrix.mul_assoc W⁻¹]
  have hc' : ∀ᶠ t in 𝓝 (0:E), ∀ j k, Commute (U t j) (U t k) := by
    filter_upwards [hc] with t h j k
    show U t j * U t k = U t k * U t j
    rw [hprod,hprod,(h j k).eq]
  obtain ⟨χ,hχ,h₀,h,huniq⟩ := Line.on_diagonal ha' hc' hx hd' i
  exact ⟨χ,hχ,h₀,h.mono fun t ht => (basis_move hw (hu t) _).mpr ht,
    huniq.mono fun p hp hh => hp ((basis_move hw (hu p.1) _).mp hh)⟩

theorem joint_line (ha : ∀ j, AnalyticAt ℂ (fun t => Z t j) 0)
    (hc : ∀ᶠ t in 𝓝 (0:E), ∀ j k, Commute (Z t j) (Z t k))
    (hw : IsUnit W.det) (hx : Function.Injective x)
    (hd : ∀ j, Z 0 j * W = W * Matrix.diagonal (fun i => x i j)) (i : ι) :
    ∃ χ : E → κ → ℂ, AnalyticAt ℂ χ 0 ∧ χ 0 = x i ∧
      (∀ᶠ t in 𝓝 (0:E), ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ j, Z t j *ᵥ v = χ t j • v) := by
  obtain ⟨χ,hχ,h₀,h,_⟩ := joint_line_unique ha hc hw hx hd i
  exact ⟨χ,hχ,h₀,h⟩

end XXZ.Paper93B.HS
end
