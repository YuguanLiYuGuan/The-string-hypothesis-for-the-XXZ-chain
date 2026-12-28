import XXZ.PhaseThreeRadiusRegular
import XXZ.PhaseThreeRadiusPath
import XXZ.PhaseThreeRamifiedAnnulus

/-! Scalar equations on each compact connected component, as in
PhysicalWronskianAllLengths.equations, FusionPhysicalGermMarking.equations_of_matrix,
FusionPhysicalFiberSeparation and StepElevenRadiusBound.compatible_wideNineEleven.
Only the scalar comparisons of occupations and signs remain after this step. -/
noncomputable section
open Complex Polynomial Matrix Finset
namespace XXZ.Arithmetic.Exterior
open Step33 Step37 Step61.Fixed.Comparison Wronskian
variable {n : ℕ} {η : ℂ} {P : ℂ[X]}

/-- Full data of the scalar polynomial pair, including normalization.
The degree field in the older Equations was an equality. -/
structure Equations (L : ℕ) (q : ℂ) (A B : ℂ[X]) : Prop extends
    FusionPhysicalMarkedContinuation.Equations L q A B where
  positive : 0 < L
  monic : A.Monic
  exact_degree : A.natDegree = L
  origin : A.eval 0 = 1
  gauge : B.eval 0 = 0

theorem PhysicalLine.reciprocal (p : PhysicalLine n η P) (z : ℂ) (nz : z ≠ 0) :
    P.eval z = z^(2*n) * P.eval z⁻¹ := by
  obtain ⟨v,_,nv,_,_,hd,_,ev⟩ := p
  have h (i : ℕ) (hi : i ≤ 2*n) : P.coeff (2*n-i) = P.coeff i := by
    have h₁ := coefficients_on_line (baxter n η) P v ev (2*n-i)
    have h₂ := coefficients_on_line (baxter n η) P v ev i
    have e : matrixCoeff (baxter n η) (2*n-i) = matrixCoeff (baxter n η) i := by
      change spinA n η (2*n-i) = spinA n η i
      rw [spin_eq,spin_eq,ite_eq_left hi,ite_eq_left (Nat.sub_le _ _),
        Nat.sub_sub_self hi,min_comm]
    exact smul_left_injective ℂ nv (h₁.symm.trans ((congrArg (· *ᵥ v) e).trans h₂))
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd.le),
    eval_eq_sum_range' (Nat.lt_succ_of_le hd.le),Finset.mul_sum,
    ←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro i
  have hi : i.val ≤ 2*n := by omega
  rw [Fin.revPerm_apply,show i.rev.val = 2*n-i.val by simp [Fin.rev],h _ hi]
  rw [inv_pow,show z^(2*n) = z^i.val * z^(2*n-i.val) by rw [←pow_add,Nat.add_sub_of_le hi]]
  field_simp

theorem PhysicalLine.equations (p : PhysicalLine n η P) (hn : 0 < n)
    (sm : ‖exp (-η)‖ < 1) : ∃ B : ℂ[X], Equations (2*n) (exp (-η)) P B := by
  have reci := p.reciprocal
  obtain ⟨v,_,nv,_,mon,deg,org,ev⟩ := p
  obtain ⟨B,db,z,wr⟩ := scalar_of_matrix nv P
    (coefficients_on_line (baxter n η) P v ev) (2*n) (exp (-η)) (full sm)
  exact ⟨B,⟨deg.le,reci,wr,db⟩,by omega,mon,deg,org,z⟩

def Across (n : ℕ) (a : ℂ) (P Q : ℂ[X]) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : PreconnectedSpace Y) (e : Y → ℂ) (A B : Y → ℂ[X]) (x y : Y),
    Continuous e ∧ (∀ j : ℕ, Continuous fun i => (A i).coeff j) ∧
      (∀ i, ‖exp (-e i)‖ ≤ 1/4294967296) ∧
      (∀ i, Equations (2*n) (exp (-e i)) (A i) (B i)) ∧
      e x = a ∧ e y = a ∧ A x = P ∧ A y = Q

theorem continuous_coeff (n j : ℕ) : Continuous fun v : Coords n => (recover n v).coeff j := by
  simp only [recover,Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

theorem Joined.across {b : ℂ} {p t : Line n} (h : Joined b p t)
    (hn : 0 < n) (sm : ‖exp (-b)‖ ≤ 1/4294967296) :
    Across n p.η (FcWronskian.A n p.w) (FcWronskian.A n t.w) := by
  obtain ⟨a,hp,_,ha,l,r,eq⟩ := h
  let Y := segment ℝ (a:ℂ) b
  have hc : IsCompact Y := by
    unfold Y
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have size := segment_size (by norm_num)
    (ha.trans (by norm_num : 1/2^188 ≤ (1:ℝ)/4294967296)) sm
  have lt : ∀ z ∈ Y, ‖exp (-z)‖ < 1 := fun z hz => (size z hz).trans_lt (by norm_num)
  let _ : CompactSpace (graph n Y) := isCompact_iff_compactSpace.mp (graph_compact n hc lt)
  let x : graph n Y := atChar (left_mem_segment ..) l
  let y : graph n Y := atChar (left_mem_segment ..) r
  let D := connectedComponent x
  have hy : y ∈ D := by
    change y ∈ connectedComponent x
    rw [show connectedComponent x = connectedComponent y from eq]
    exact mem_connectedComponent
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_connectedComponent
  let e (i : D) := i.val.val.1.val
  let A (i : D) := recover n i.val.val.2
  choose B hB using fun i : D => PhysicalLine.equations i.val.property hn
    (lt _ i.val.val.1.property)
  rw [hp]
  exact ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,e,A,B,
    ⟨x,mem_connectedComponent⟩,⟨y,hy⟩,by unfold e;fun_prop,
    fun j => (continuous_coeff n j).comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)),
    fun i => size _ i.val.val.1.property,hB,rfl,rfl,encoded l,encoded r⟩

end XXZ.Arithmetic.Exterior
