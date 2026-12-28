import XXZ.Paper93BGASaturation

/-! The specialization at C(y)=y^(2n) has exactly its defining
equations as the kernel, including nilpotents. The map to the spin
space sends a polynomial to its action on a single cyclic vector. -/
noncomputable section
open Complex Matrix MvPolynomial Finset
namespace XXZ.Paper93B.GA
open Step33 Step37 FcWronskian Step61.Site Step65.Det Bethe
variable {n : ℕ} {α : ℂ}

def equations (n : ℕ) (z : ℂ) : Ideal (Inputs n) :=
  Ideal.span (Set.range (coordinate z))

private theorem constant_mod (z : ℂ) (u : Inputs n) (hu : u ∈ outputRing n z) :
    ∃ a : ℂ, u - C a ∈ equations n z := by
  unfold outputRing at hu
  induction hu using Algebra.adjoin_induction with
  | mem v hv =>
    refine ⟨0,?_⟩
    rw [map_zero,sub_zero]
    exact Ideal.subset_span hv
  | algebraMap a =>
    refine ⟨a,?_⟩
    rw [MvPolynomial.algebraMap_eq,sub_self]
    exact Ideal.zero_mem _
  | add u v _ _ hu hv =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    refine ⟨a+b,?_⟩
    rw [map_add,add_sub_add_comm]
    exact (equations n z).add_mem ha hb
  | mul u v _ _ hu hv =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    refine ⟨a*b,?_⟩
    rw [map_mul,show u*v-C a*C b = v*(u-C a)+C a*(v-C b) by ring]
    exact (equations n z).add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)

private theorem reduce_mod {z : ℂ} {ι : Type} [Fintype ι]
    (b : Module.Basis ι (outputRing n z) (Inputs n)) (Q : Inputs n) :
    ∃ a : ι → ℂ, Q - ∑ i, a i • b i ∈ equations n z := by
  choose a ha using fun i => constant_mod z _ (b.repr Q i).property
  refine ⟨a,?_⟩
  have he : Q = ∑ i, (b.repr Q i).val * b i := (b.sum_repr Q).symm
  rw [he,←Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,←sub_mul,mul_comm]
  exact Ideal.mul_mem_left _ _ (ha i)

theorem faithful (h : Flat.Regular n (2*cosh α)) :
    RingHom.ker (pivots h).representation = equations n (cosh α) := by
  let ρ := (pivots h).representation
  have he : equations n (cosh α) ≤ RingHom.ker ρ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact RingHom.mem_ker.mpr ((pivots h).equation i)
  refine le_antisymm ?_ he
  obtain ⟨v,hv⟩ := cyclic (pivots h)
  have hb := h.basis
  rw [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℂ) ≠ 0)] at hb
  obtain ⟨b⟩ := hb
  let B := fun i => ρ (b i) *ᵥ v
  have hr (Q : Inputs n) : ∃ a : Fin ((2*n).choose n) → ℂ,
      Q - ∑ i, a i • b i ∈ equations n (cosh α) ∧ ρ Q *ᵥ v = ∑ i, a i • B i := by
    obtain ⟨a,ha⟩ := reduce_mod b Q
    have hh := RingHom.mem_ker.mp (he ha)
    rw [map_sub,sub_eq_zero] at hh
    refine ⟨a,ha,?_⟩
    simp only [hh,map_sum,map_smul,sum_mulVec,smul_mulVec,B]
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range B) := by
    intro w _
    obtain ⟨M,⟨⟨Q,rfl⟩,hw⟩,_⟩ := hv w
    obtain ⟨a,_,ha⟩ := hr Q
    change ρ Q *ᵥ v = w at hw
    rw [←hw,ha]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  have hi : LinearIndependent ℂ B :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hsp
      (by rw [Fintype.card_fin,Module.finrank_pi,sector_card])
  intro Q hQ
  have hz : ρ Q = 0 := RingHom.mem_ker.mp hQ
  obtain ⟨a,ha,heq⟩ := hr Q
  rw [hz,zero_mulVec] at heq
  have ha0 : ∀ i, a i = 0 := Fintype.linearIndependent_iff.mp hi a heq.symm
  simpa [ha0] using ha

end XXZ.Paper93B.GA
