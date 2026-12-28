import XXZ.PhaseFourSiteJacobian
import XXZ.FcDifferential

/-! Resolve §4. At nonexceptional η apply the matrix derivative
calculation to the original site coefficients, then restore the
scaling in the second block. The columns and inverse rows of H
are used only at the homogeneous point. -/
noncomputable section
open Polynomial Complex Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Fixed.Comparison

variable {n : ℕ} {z c : ℂ}

def scaleMatrix (n : ℕ) (c : ℂ) (M : Var n 0 → Sq n ℂ) (j : Var n 0) :=
  Sum.elim (fun _ => 1) (fun _ => c) j • M j

def frameEntry (W M : Sq n ℂ) (i : Word n) := (W⁻¹ * (M * W)) i i

theorem matrix_direction {W : Sq n ℂ} (hu : IsUnit W.det) (hs : sinh z ≠ 0)
    (M : Values n 0 → Var n 0 → Sq n ℂ) (x : Word n → Values n 0)
    (hm : ∀ j, DifferentiableAt ℂ (fun y => M y j) 0)
    (he : ∀ j, M 0 j * W = W * diagonal (fun i => x i j))
    (hid : ∀ᶠ y in 𝓝 (0 : Values n 0), ∀ j,
      (expressions n (cosh z) j).matrix (scaleMatrix n c (M y)) = y j • (1 : Sq n ℂ))
    (i : Word n) (v : Values n 0) :
    Jac.partialMap (fun p : ℂ × Values n 0 => original n p.1 p.2)
      (z,unscaled n c (x i))
      (unscaled n c (fun j => frameEntry W (fderiv ℂ (fun y => M y j) 0 v) i)) = v := by
  let l := fun j => W⁻¹ i j
  let r := fun j => W j i
  let D := fun y : Values n 0 => scaleMatrix n c (M y)
  let a : Var n 0 → ℂ := Sum.elim (fun _ => 1) (fun _ => c)
  have hlr : l ⬝ᵥ r = 1 := by
    change (W⁻¹ * W) i i = 1
    rw [nonsing_inv_mul _ hu,one_apply_eq]
  have hl (j : Var n 0) : l ᵥ* D 0 j = unscaled n c (x i) j • l := by
    have h' : W⁻¹ * M 0 j = diagonal (fun k => x k j) * W⁻¹ := by
      calc
        _ = W⁻¹ * (M 0 j * W) * W⁻¹ := by
          rw [Matrix.mul_assoc,Matrix.mul_assoc,mul_nonsing_inv _ hu,mul_one]
        _ = _ := by rw [he,← Matrix.mul_assoc,nonsing_inv_mul _ hu,one_mul]
    funext k
    rw [unscaled_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
    change (W⁻¹ * (a j • M 0 j)) i k = a j * _
    rw [Matrix.mul_smul,h',Matrix.smul_apply,diagonal_mul];rfl
  have hr (j : Var n 0) : D 0 j *ᵥ r = unscaled n c (x i) j • r := by
    funext k
    rw [unscaled_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
    change ((a j • M 0 j) * W) k i = a j * _
    rw [Matrix.smul_mul,he,Matrix.smul_apply,mul_diagonal,mul_comm (W k i)];rfl
  have hm' (j : Var n 0) : DifferentiableAt ℂ (fun y => D y j) 0 :=
    (hm j).const_smul (a j)
  have hf := (fc_differential (mapCoeff n (cosh z)) D (expressions n (cosh z))
    0 (unscaled n c (x i)) l r (mapCoeff_eq _ _) hm' hid hlr hl hr).2 v
  have hpartial := (Jac.partial_has (analytic_original n z (unscaled n c (x i)))).fderiv
  change fderiv ℂ (original n z) _ = _ at hpartial
  rw [original_eq _ hs] at hpartial
  rw [←hpartial]
  refine Eq.trans ?_ hf
  congr 1
  funext j
  have hder : fderiv ℂ (fun y => D y j) 0 =
      a j • fderiv ℂ (fun y => M y j) 0 :=
    fderiv_const_smul (hm j) (a j)
  change _ = l ⬝ᵥ ((fderiv ℂ (fun y => D y j) 0 v) *ᵥ r)
  rw [unscaled_apply,hder,_root_.smul_apply,smul_mulVec,dotProduct_smul];rfl

end XXZ.Step61.Site

end

/-! Holomorphy in η and the coefficients of the site polynomial
implies regularity of the scalar responses. -/
noncomputable section
open Polynomial Complex Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary
  Fixed.Comparison

variable {n m d : ℕ} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

def siteMatrix (H : ℂ → Sq n ℂ) (A B : Word n → ℂ → ℂ[X])
    (z : ℂ) (j : Var n 0) :=
  localMatrix H (fun i t => data n (A i) (B i) t j) z

structure MatrixVariation (m d : ℕ) (H : ℂ → Sq n ℂ)
    (A B : Word n → ℂ → ℂ[X]) (M : ℂ × Values n 0 → Var n 0 → Sq n ℂ) : Prop where
  regular : ∀ j, AnalyticAt ℂ (fun p => M p j) (angle d m,0)
  homogeneous : ∀ᶠ z in 𝓝[≠] angle d m, M (z,0) = siteMatrix H A B z
  equation : ∀ᶠ z in 𝓝[≠] angle d m, ∀ᶠ y in 𝓝 (0 : Values n 0), ∀ j,
    (expressions n (cosh z) j).matrix (scaleMatrix n (δ m z)⁻¹ (M (z,y))) =
      y j • (1 : Sq n ℂ)

variable {M : ℂ × Values n 0 → Var n 0 → Sq n ℂ}

theorem frame_differentiable (hp : PhysicalFrame (center d m) U H)
    {D : ℂ → Sq n ℂ} (hD : DifferentiableAt ℂ D (angle d m)) (i : Word n) :
    DifferentiableAt ℂ (fun z => frameEntry (along H z) (D z) i) (angle d m) := by
  let α := angle d m
  have hw : AnalyticAt ℂ (along H) α := Bethe.matrix_analyticAt_of_entries hp.regular
  have hi : AnalyticAt ℂ (fun z => (along H z)⁻¹) α := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (analyticAt_inverse (𝕜:=ℂ) ((Matrix.isUnit_iff_isUnit_det _).mpr
      hp.unit.self_of_nhds).unit).comp_of_eq (f:=along H) hw rfl
  have hh : DifferentiableAt ℂ (fun z => (along H z)⁻¹ * (D z * along H z)) α :=
    hi.differentiableAt.mul (hD.mul hw.differentiableAt)
  exact (Matrix.entryLinearMap ℂ ℂ i i).toContinuousLinearMap.differentiableAt.comp α hh

def Responses (M : ℂ × Values n 0 → Var n 0 → Sq n ℂ) (α : ℂ) :=
  ∀ (v : Values n 0) (j : Var n 0), ∃ D : ℂ → Sq n ℂ, DifferentiableAt ℂ D α ∧
    ∀ᶠ z in 𝓝[≠] α, DifferentiableAt ℂ (fun y => M (z,y) j) 0 ∧
      fderiv ℂ (fun y => M (z,y) j) 0 v = D z

theorem MatrixVariation.responses (h : MatrixVariation m d H A B M) :
    Responses M (angle d m) := by
  intro v j
  let α := angle d m
  let p := fun z : ℂ => (z,(0 : Values n 0))
  have ha : AnalyticAt ℂ p α := analyticAt_id.prod analyticAt_const
  refine ⟨fun z => Jac.partialMap (fun y => M y j) (p z) v,
    (partial_diff ha (h.regular j)).clm_apply (differentiableAt_const _),?_⟩
  have ht := ha.continuousAt.tendsto.eventually (h.regular j).eventually_analyticAt
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with z hz
  have hD : HasFDerivAt (fun y => M (z,y) j) (Jac.partialMap (fun y => M y j) (p z)) 0 :=
    Jac.partial_has hz
  exact ⟨hD.differentiableAt,DFunLike.congr_fun hD.fderiv v⟩

theorem Responses.directions (h : Responses M (angle d m))
    (h0 : ∀ᶠ z in 𝓝[≠] angle d m, M (z,0) = siteMatrix H A B z)
    (he : ∀ᶠ z in 𝓝[≠] angle d m, ∀ᶠ y in 𝓝 (0 : Values n 0), ∀ j,
      (expressions n (cosh z) j).matrix (scaleMatrix n (δ m z)⁻¹ (M (z,y))) =
        y j • (1 : Sq n ℂ))
    (hp : PhysicalFrame (center d m) U H) (hm : 2 ≤ m) (hd : d.Coprime m)
    (i : Word n) : SiteVariation n m d (A i) (B i) := by
  intro v
  choose D ha hd' using h v
  let e := fun z j => frameEntry (along H z) (D j z) i
  refine ⟨e,differentiableAt_pi.mpr (fun j => frame_differentiable hp (ha j) i),?_⟩
  filter_upwards [eventually_all.mpr hd',h0,he,Jac.delta_event hm hd,
    hp.unit.filter_mono nhdsWithin_le_nhds] with z hz h₀ he' hδ hu
  have hu' (j : Var n 0) : M (z,0) j * along H z =
      along H z * diagonal (fun k => data n (A k) (B k) z j) := by
    rw [h₀,siteMatrix,localMatrix,Matrix.mul_assoc _ (along H z)⁻¹,nonsing_inv_mul _ hu,mul_one]
  have he'' : e z = (fun j => frameEntry (along H z) (fderiv ℂ (fun y => M (z,y) j) 0 v) i) :=
    funext fun j => congrArg (fun X => frameEntry (along H z) X i) (hz j).2.symm
  rw [he'']
  exact matrix_direction (n:=n) (c:=(δ m z)⁻¹) hu hδ.1 (fun y => M (z,y))
    (fun k => data n (A k) (B k) z) (fun j => (hz j).1) hu' he' i v

theorem MatrixVariation.directions (h : MatrixVariation m d H A B M)
    (hp : PhysicalFrame (center d m) U H) (hm : 2 ≤ m) (hd : d.Coprime m)
    (i : Word n) : SiteVariation n m d (A i) (B i) :=
  h.responses.directions h.homogeneous h.equation hp hm hd i


theorem Homogeneous.first_order_of_matrix (h : Homogeneous n m d U H A B τ)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m) (hv : MatrixVariation m d H A B M) :
    Function.Injective (fun i => (values U (center d m) i, slopeValues U (center d m) i)) :=
  h.first_order hn hm hd (hv.directions h.frame hm hd)

end XXZ.Step61.Site

end




