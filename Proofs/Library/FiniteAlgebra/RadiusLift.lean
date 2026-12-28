import XXZ.PhaseThreeRadiusGraph
import XXZ.BetheJointStability

/-! FusionPhysicalOccupationRankFactor.lift and PhysicalBaxterGraphLine
in the finite interpolation coordinates. Diagonalize only one common
invariant subspace of the actual coefficient algebra. -/
noncomputable section
open Polynomial Matrix Complex Module
namespace XXZ.Arithmetic.Exterior
open Step33 Step37 Step61.Fixed.Comparison
variable {n : ℕ} {η : ℂ} {x : ℂ}

theorem commutes {M N : Sq n ℂ} (hm : M ∈ fcAlgebra n x) (hn : N ∈ fcAlgebra n x) :
    Commute M N := by
  refine cmt_adjoin_commute ℂ _ ?_ _ hm _ hn
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [← Matrix.map_mul, ← Matrix.map_mul, (coeffCommute_all n i j).eq]

private theorem refine_eigenline {k : ℕ} (B : Fin k → Sq n ℂ)
    (hb : ∀ i, B i ∈ fcAlgebra n x) (χ : Fin k → ℂ) (v : Word n → ℂ)
    (nv : v ≠ 0) (hv : ∀ i, B i *ᵥ v = χ i • v) :
    ∃ w : Word n → ℂ, w ≠ 0 ∧ (∀ i, B i *ᵥ w = χ i • w) ∧
      ∀ M ∈ fcAlgebra n x, ∃ μ : ℂ, M *ᵥ w = μ • w := by
  let U := ⨅ i, End.eigenspace (B i).toLin' (χ i)
  have nz : U ≠ ⊥ := by
    intro e
    have h : v ∈ U := (Submodule.mem_iInf _).mpr fun i => End.mem_eigenspace_iff.mpr (hv i)
    exact nv (by simpa [e] using h)
  let b := Module.finBasis ℂ (fcAlgebra n x)
  let T := fun i => (b i).val.toLin'
  have cc (i j) : Commute (T i) (T j) := by
    apply LinearMap.ext
    intro w
    change (b i).val *ᵥ ((b j).val *ᵥ w) = (b j).val *ᵥ ((b i).val *ᵥ w)
    rw [mulVec_mulVec,mulVec_mulVec,(commutes (b i).property (b j).property).eq]
  have pr (i) : Set.MapsTo (T i) U U := by
    intro w hw
    refine (Submodule.mem_iInf _).mpr fun j => End.mem_eigenspace_iff.mpr ?_
    have h : B j *ᵥ w = χ j • w := End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hw j)
    change B j *ᵥ ((b i).val *ᵥ w) = χ j • ((b i).val *ᵥ w)
    rw [mulVec_mulVec,(commutes (hb j) (b i).property).eq,← mulVec_mulVec,h,mulVec_smul]
  obtain ⟨μ,w,hw,nw,he⟩ := Bethe.exists_joint_eigenvector_in _ T cc U nz pr
  refine ⟨w,nw,fun i => End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hw i),?_⟩
  intro M hM
  let m : fcAlgebra n x := ⟨M,hM⟩
  have e : ∑ i, b.repr m i • (b i).val = M := by
    have e := congrArg (fcAlgebra n x).val.toLinearMap (b.sum_repr m)
    rw [map_sum] at e
    simp only [map_smul] at e
    exact e
  refine ⟨∑ i, b.repr m i * μ i,?_⟩
  have h (i) : (b i).val *ᵥ w = μ i • w := he i
  rw [← e,sum_mulVec,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec,h,mul_smul]

abbrev samples (n : ℕ) (η : ℂ) (i : Fin (2*n+1)) : Sq n ℂ :=
  value n η (i.val:ℂ)

private theorem samples_poly (sm : ‖exp (-η)‖ < 1) {w : Word n → ℂ}
    (nw : w ≠ 0) (he : ∀ M ∈ fcAlgebra n (2*cosh η), ∃ μ : ℂ, M *ᵥ w = μ • w) :
    ∃ P, PhysicalLine n η P ∧ ∀ y, value n η y *ᵥ w = P.eval y • w := by
  choose τ hτ using fun u => he _ (fc_homogeneous_complex_mem n (sinh_ne sm) u)
  choose μ hμ using fun y => he _ (value_mem n sm y)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nw
  change w i ≠ 0 at hi
  let P := C (w i)⁻¹ * ∑ j, baxter n η i j * C (w j)
  have ev (y : ℂ) : P.eval y = μ y := by
    have h : ∑ j, (baxter n η i j).eval y * w j = μ y * w i := congrFun (hμ y) i
    simp only [P,eval_mul,eval_C,eval_finsetSum,h]
    field_simp
  have degree : P.natDegree ≤ 2*n := by
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply (natDegree_mul_C_le _ _).trans
    apply natDegree_sum_le_of_forall_le
    intro r _
    exact (natDegree_monomial_le _).trans (by omega)
  have endpt (k : ℕ) (hk : k = 0 ∨ k = 2*n) : P.coeff k = 1 := by
    have hc (j : Word n) : (baxter n η i j).coeff k = (1 : Sq n ℂ) i j := by
      let r : Fin (2*n+1) := ⟨k,by omega⟩
      rw [baxter,finsetSum_coeff,Finset.sum_eq_single r]
      · have em : min k (2*n-k) = 0 := by omega
        simp [r,em,physical]
      · intro l _ hl
        have hne : l.val ≠ k := fun e => hl (Fin.ext e)
        simp [coeff_monomial,hne]
      · simp
    rw [coeff_C_mul,finsetSum_coeff]
    simp only [coeff_mul_C,hc]
    change (w i)⁻¹ * (((1 : Sq n ℂ) *ᵥ w) i) = 1
    rw [one_mulVec,inv_mul_cancel₀ hi]
  have act (y : ℂ) : value n η y *ᵥ w = P.eval y • w := by rw [ev,hμ]
  have lead := endpt _ (Or.inr rfl)
  exact ⟨P,⟨w,τ,nw,hτ,monic_of_natDegree_le_of_coeff_eq_one _ degree lead,
    natDegree_eq_of_le_of_coeff_ne_zero degree (lead.trans_ne one_ne_zero),
    by rw [← coeff_zero_eq_eval_zero]; exact endpt _ (Or.inl rfl),act⟩,act⟩

theorem sample_iff (sm : ‖exp (-η)‖ < 1) (c : Coords n) :
    PhysicalLine n η (recover n c) ↔
    ∃ v : Word n → ℂ, v ≠ 0 ∧ ∀ i, samples n η i *ᵥ v = c i • v := by
  constructor
  · rintro ⟨v,_,nv,_,_,_,_,h⟩
    refine ⟨v,nv,fun i => ?_⟩
    rw [samples,h]
    exact congrArg (fun z : ℂ => z • v) (congrFun (code c) i)
  · rintro ⟨v,nv,hv⟩
    obtain ⟨w,nw,hw,he⟩ := refine_eigenline (samples n η)
      (fun _ => value_mem n sm _) c v nv hv
    obtain ⟨P,hP,act⟩ := samples_poly sm nw he
    have hc : c = encode n P := funext fun i =>
      smul_left_injective ℂ nw ((hw i).symm.trans (act _))
    rwa [hc,encoded hP]

theorem spectrum_iff (sm : ‖exp (-η)‖ < 1) (c : Coords n) :
    PhysicalLine n η (recover n c) ↔ ∀ t : ℂ, (∑ i, t^i.val*c i) ∈
      spectrum ℂ (∑ i, t^i.val • samples n η i) := by
  rw [sample_iff sm]
  constructor
  · rintro ⟨v,nv,hv⟩ t
    exact (WallExchange.spectrum_mulVec_iff _ _).mpr
      ⟨v,nv,Bethe.weighted_mulVec _ _ _ _ hv⟩
  · intro h
    let S := fun i => (samples n η i).charpoly.roots.toFinset
    obtain ⟨t,ht⟩ := Bethe.exists_separating_linear_combination S c
    obtain ⟨b,v,nv,hv,e⟩ := Bethe.joint_for_combination (samples n η)
      (fun i j => commutes (value_mem _ sm _) (value_mem _ sm _)) _ _ (h t)
    have eq : b = c := ht b (fun i => Multiset.mem_toFinset.mpr
      ((Bethe.spectral_root_iff _ _).mpr
        ((WallExchange.spectrum_mulVec_iff _ _).mpr ⟨v,nv,hv i⟩))) e
    exact ⟨v,nv,eq ▸ hv⟩

end XXZ.Arithmetic.Exterior
