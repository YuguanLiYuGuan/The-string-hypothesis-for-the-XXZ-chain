import XXZ.PhaseThreeSaturatedSlope

/-! Step 61 §4. A single analytic frame works for every polynomial
member of the saturated order and reads the true transfer derivatives.
The statement includes all real X and does not assert that different
branches always have different first derivatives. -/
noncomputable section
open Polynomial Matrix Filter
open scoped Classical Topology
namespace XXZ.Step61.RealPoint
open Step33 Step34 Step37 Step60.Direct Step60.Free Arithmetic.Axis Fixed Fixed.Comparison
variable {n : ℕ}

theorem eigen_derivative {U : Mat n} {x : ℝ} {W : ℂ → Sq n ℂ}
    (hu : Uᵀ*U = 1) (hw : Entry W (x:ℂ)) (hw0 : W (x:ℂ) = toComplex U)
    {j : ℕ} {b c : Word n → ℝ}
    (hc : opCoeff n x j * U = U * diagonal b)
    (hd : ∀ i k, b i = b k → (Uᵀ * opSlope n x j * U) i k = diagonal c i k)
    (i : Word n) :
    eigen (toComplex U) W (value (transferCoeff n j)) (x:ℂ) i = b i ∧
    HasDerivAt (fun z => eigen (toComplex U) W (value (transferCoeff n j)) z i)
      (c i : ℂ) (x:ℂ) := by
  have he := real_action (P:=transferCoeff n j) (x:=x) hc
  have hs : (value (transferCoeff n j) (x:ℂ))ᵀ=value (transferCoeff n j) (x:ℂ) := by
    rw [value,←transpose_map,order_transpose _ (coeffCommute_all n) (transferCoeff_mem_order n j)]
  have hh := slope_eigen (slope_matrix _ x) hw hw0 (orthog_complex hu) hs he i
  refine ⟨hh.1,?_⟩
  have hh' : (Uᵀ * opSlope n x j * U) i i = c i := by
    rw [hd i i rfl,diagonal_apply_eq]
  have hq : ((toComplex U)ᵀ * toComplex (Step60.Direct.slope x (transferCoeff n j)) *
      toComplex U) i i = (c i:ℂ) := by
    rw [toComplex,toComplex,←transpose_map,←Matrix.map_mul,←Matrix.map_mul,Matrix.map_apply]
    exact congrArg Complex.ofRealHom hh'
  rw [←hq]
  exact hh.2

theorem branches (n : ℕ) (x : ℝ) :
    ∃ (U : Mat n) (W : ℂ → Sq n ℂ) (b c : ℕ → Word n → ℝ),
      Uᵀ * U = 1 ∧ SaturatedFrame x U ∧ W (x:ℂ) = toComplex U ∧ Entry W (x:ℂ) ∧
      (∀ᶠ z in 𝓝 (x:ℂ), IsUnit (W z).det ∧ ∀ P ∈ order n,
        value P z * W z = W z * diagonal (eigen (toComplex U) W (value P) z)) ∧
      (∀ P ∈ order n, ∀ i,
        AnalyticAt ℂ (fun z => eigen (toComplex U) W (value P) z i) (x:ℂ)) ∧
      (∀ j i, eigen (toComplex U) W (value (transferCoeff n j)) (x:ℂ) i = b j i ∧
        HasDerivAt (fun z => eigen (toComplex U) W (value (transferCoeff n j)) z i)
          (c j i : ℂ) (x:ℂ)) ∧
      (∀ j, opCoeff n x j * U = U * diagonal (b j)) ∧
      ∀ j i k, b j i = b j k → (Uᵀ * opSlope n x j * U) i k = diagonal (c j) i k := by
  obtain ⟨U,b,c,hu,hs,hb,hc⟩ := saturated_frame n x
  obtain ⟨W,hw,hw0,ha,he⟩ := continue_frame hu hs
  exact ⟨U,W,b,c,hu,hs,hw0,hw,he,ha,fun j => eigen_derivative hu hw hw0 (hb j) (hc j),hb,hc⟩

end XXZ.Step61.RealPoint

