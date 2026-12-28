import StringsIX.OppIXGeneralAction

/-! The diagonal in the sector frame, including at a zero of either
factor. Matrix.submatrix and EuclideanSpace.inner_eq_star_dotProduct
are used with the conventions of mathlib4 (Apache 2.0, commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842). -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Matrix Finset Complex Filter
open scoped Topology
set_option maxHeartbeats 600000
open AnnalsGibbs.Q.Generic AnnalsGibbs.Gibbs.Bond Selection WithLp

variable {per : Bool} {L N : ℕ} {t b g : ℝ} {u : ℂ}
  {V : Frame L N} {f : Values L N} {a : Coeff L N}

def wordAt (i : Sector L N) : Bits L := (sectorEquiv L N i).val

def element (V : Frame L N) (i : Sector L N) : Product.Physical L →ₗ[ℂ] ℂ where
  toFun T := star (V i).ofLp ⬝ᵥ (T.submatrix wordAt wordAt) *ᵥ (V i).ofLp
  map_add' X Y := by
    simp only [Matrix.submatrix_add,Pi.add_apply,Matrix.add_mulVec,dotProduct_add]
  map_smul' k X := by
    simp only [Matrix.submatrix_smul,Pi.smul_apply,Matrix.smul_mulVec,dotProduct_smul,RingHom.id_apply]

theorem lifted_value (V : Frame L N) (i j : Sector L N) :
    liftVector (spinBasis V i) (wordAt j) = V i j := by
  rw [wordAt,spinBasis,OrthonormalBasis.map_apply,liftVector,ofLp_toLp,
    dite_eq_left (sectorEquiv L N j).property]
  exact spinCoords_apply (V i) j

theorem projected_action (V : Frame L N) (i : Sector L N) (T : Product.Physical L)
    (j : Sector L N) :
    (T *ᵥ (liftVector (spinBasis V i)).ofLp) (wordAt j) =
      ((T.submatrix wordAt wordAt) *ᵥ (V i).ofLp) j := by
  simp only [mulVec,dotProduct]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w : Bits L => Bethe.numberDown w = N),
      add_comm,Finset.sum_eq_zero (fun k _ => by simp [liftVector,k.property]),zero_add]
  rw [←Equiv.sum_comp (sectorEquiv L N)]
  change (∑ k : Sector L N, T (wordAt j) (wordAt k) * liftVector (spinBasis V i) (wordAt k)) = _
  simp only [lifted_value,Matrix.submatrix_apply]

theorem element_eigen (V : Frame L N) (i : Sector L N) {T : Product.Physical L} {z : ℂ}
    (h : T *ᵥ (liftVector (spinBasis V i)).ofLp = z • (liftVector (spinBasis V i)).ofLp) :
    element V i T = z := by
  have he : T.submatrix wordAt wordAt *ᵥ (V i).ofLp = z • (V i).ofLp := by
    funext j
    rw [←projected_action,h,Pi.smul_apply,lifted_value]
    rfl
  have hv := (orthonormal_iff_ite.mp V.orthonormal) i i
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm,ite_eq_left rfl] at hv
  change star (V i).ofLp ⬝ᵥ (T.submatrix wordAt wordAt) *ᵥ (V i).ofLp = z
  rw [he,dotProduct_smul,hv,smul_eq_mul,mul_one]

theorem product_element (hu : u.re ≠ 0) (hf : Fixed per L N t b g V f a)
    (M : ℕ) (i : Sector L N) :
    element V i (spin per M L t b g u 0) = product per M L t b g u (f i) :=
  element_eigen V i (spin_zero hu hf M i)

theorem derivative_element (hn : sinh (I*t) ≠ 0) (hu : u.re ≠ 0)
    (hf : Fixed per L N t b g V f a) (M : ℕ) (i : Sector L N) :
    element V i (derivM (spin per M L t b g u)) =
      deriv (General.value per M L t b g u (f i)) 0 :=
  element_eigen V i (spin_deriv hn hu hf M i)

theorem error_element (hn : sinh (I*t) ≠ 0) (hu : u.re ≠ 0)
    (hf : Fixed per L N t b g V f a) (M : ℕ) (i : Sector L N) (d : ℂ) :
    element V i (residual per M L t b g u d) =
      deriv (General.value per M L t b g u (f i)) 0 -
        mult per * (L:ℂ) * d * product per M L t b g u (f i) :=
  element_eigen V i (residual_action hn hu hf M i d)

theorem error_scaled (hn : sinh (I*t) ≠ 0) (hu : u.re ≠ 0) (hL : 0 < L)
    (hf : Fixed per L N t b g V f a) (M : ℕ) (i : Sector L N) (d : ℂ) :
    element V i (residual per M L t b g u d) / (mult per * L) =
      deriv (General.value per M L t b g u (f i)) 0 / (mult per * L) -
        d * product per M L t b g u (f i) := by
  rw [error_element hn hu hf,sub_div,mul_assoc (mult per * (L:ℂ)),mul_div_cancel_left₀ _ (rn_ne per hL)]

theorem periodic_element (hn : sinh (I*t) ≠ 0) (hu : u.re ≠ 0)
    (hf : Fixed true L N t b g V f a) (M : ℕ) (i : Sector L N) (d : ℂ) :
    deriv (General.value true M L t b g u (f i)) 0 -
      (L:ℂ)*d*product true M L t b g u (f i) =
    ∑ j, twistW M b j * element V i
      (Opp.error M L (anisotropy t) u (Spin.scalar M (anisotropy t) u) d 1 j j) := by
  have he := error_element hn hu hf M i d
  rw [mult,ite_eq_left rfl,one_mul,periodic_error,map_sum] at he
  simpa only [map_smul,smul_eq_mul] using he.symm

theorem open_element (hn : sinh (I*t) ≠ 0) (hu : u.re ≠ 0)
    (hf : Fixed false L N t b g V f a) (M : ℕ) (i : Sector L N) (d : ℂ) :
    deriv (General.value false M L t b g u (f i)) 0 -
      (2:ℂ)*L*d*product false M L t b g u (f i) =
    ∑ j, element V i (insertion L (anisotropy t) u (Spin.scalar M (anisotropy t) u) d
      (edgeWeight (Ends.mk t b g) M u) j) := by
  have he := error_element hn hu hf M i d
  rw [open_error hn hu,map_sum] at he
  exact he.symm

theorem element_model (c : Model) (V : c.Basis) (i : c.Site) (T : Product.Physical c.L) :
    element V i T = c.element V i (c.sectorPart T) := rfl

#print axioms XXZ.StringsIX.Resonance.Opp.General.projected_action
#print axioms XXZ.StringsIX.Resonance.Opp.General.element_eigen
#print axioms XXZ.StringsIX.Resonance.Opp.General.product_element
#print axioms XXZ.StringsIX.Resonance.Opp.General.derivative_element
#print axioms XXZ.StringsIX.Resonance.Opp.General.error_element
#print axioms XXZ.StringsIX.Resonance.Opp.General.error_scaled
#print axioms XXZ.StringsIX.Resonance.Opp.General.periodic_element
#print axioms XXZ.StringsIX.Resonance.Opp.General.open_element
#print axioms XXZ.StringsIX.Resonance.Opp.General.element_model
end XXZ.StringsIX.Resonance.Opp.General
end
