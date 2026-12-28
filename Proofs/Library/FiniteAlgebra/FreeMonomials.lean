import XXZ.PhaseThreeFreeSlope

/-! Step 60, free point §5. Equation (7) reduces multiplication by
any coordinate to squarefree monomials. For distinct tuples this gives
all functions by finite interpolation as in PhaseThreeDirect.lean.
For a simultaneous choice across all signs, take a nonzero minor of
smallest total degree and expand using the row multilinearity of the
determinant, as in PhaseThreeWedgeRows.lean. -/
noncomputable section
open Finset Matrix
namespace XXZ.Step60.Free
variable {d m : ℕ} {l : Fin m → ℂ} {ell : Fin d → Fin m → ℂ}

def monomialRow (ell : Fin d → Fin m → ℂ) (s : Finset (Fin m)) (k : Fin d) :=
  ∏ j ∈ s, ell k j

def monomialTable (ell : Fin d → Fin m → ℂ) (I : Fin d → Finset (Fin m)) :=
  Matrix.of fun i => monomialRow ell (I i)

private def coor (ell : Fin d → Fin m → ℂ) (j : Fin m) (k : Fin d) := ell k j
private def rows (ell : Fin d → Fin m → ℂ) :=
  Submodule.span ℂ (Set.range (monomialRow ell))

private theorem row_mem (ell : Fin d → Fin m → ℂ) (s : Finset (Fin m)) :
    monomialRow ell s ∈ rows ell :=
  Submodule.subset_span (Set.mem_range_self _)

private theorem coord_row_mem (hl : ∀ j, l j ≠ 0)
    (he : ∀ k, SlopeEquations l (ell k)) (s : Finset (Fin m)) (j : Fin m) :
    coor ell j * monomialRow ell s ∈ rows ell := by
  induction s using Finset.strongInductionOn generalizing j with
  | _ s ih =>
    by_cases hj : j ∈ s
    · let t := s.erase j
      have ht : t ⊂ s := erase_ssubset hj
      have eq :
          coor ell j * monomialRow ell s =
          (l j)⁻¹ • ∑ i ∈ univ.erase j, (l j - l i)⁻¹ •
            (l j • (coor ell j * monomialRow ell t) -
              l i • (coor ell i * monomialRow ell t)) := by
        funext k
        simp only [Pi.mul_apply,coor,monomialRow,Pi.smul_apply,Finset.sum_apply,Pi.sub_apply,
          smul_eq_mul]
        rw [←mul_prod_erase _ (ell k) hj, ←mul_assoc, ←sq]
        apply (eq_inv_mul_iff_mul_eq₀ (hl j)).mpr
        rw [←mul_assoc,he k j,sum_mul]
        refine sum_congr rfl fun i _ => ?_
        simp only [t,div_eq_mul_inv]
        ring
      rw [eq]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (ih t ht j)) (Submodule.smul_mem _ _ (ih t ht i)))
    · have eq : coor ell j * monomialRow ell s = monomialRow ell (insert j s) := by
        funext k
        simp [coor,monomialRow,hj]
      rw [eq]
      exact row_mem ell _

private theorem coord_mem (hl : ∀ j, l j ≠ 0)
    (he : ∀ k, SlopeEquations l (ell k)) (j : Fin m)
    {y : Fin d → ℂ} (hy : y ∈ rows ell) : coor ell j * y ∈ rows ell := by
  unfold rows at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s,rfl⟩ := hz
    exact coord_row_mem hl he s j
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add];exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [mul_smul_comm];exact Submodule.smul_mem _ _ ha

private theorem delta_mem (hl : ∀ j, l j ≠ 0)
    (he : ∀ k, SlopeEquations l (ell k)) (hs : Function.Injective ell) (a : Fin d) :
    Pi.single a (1:ℂ) ∈ rows ell := by
  have gen (s : Finset (Fin d)) (ha : a ∉ s) :
      ∃ y ∈ rows ell, y a = 1 ∧ ∀ j ∈ s, y j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,row_mem ell ∅, by simp [monomialRow],by simp⟩
    | @insert b s _ ih =>
      obtain ⟨hab,ha'⟩ := not_or.mp (by simpa only [mem_insert] using ha)
      obtain ⟨y,hy,hu,hz⟩ := ih ha'
      obtain ⟨j,hj⟩ := Function.ne_iff.mp (hs.ne hab)
      refine ⟨(ell a j - ell b j)⁻¹ • (coor ell j * y - ell b j • y), ?_,?_,?_⟩
      · exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (coord_mem hl he j hy) (Submodule.smul_mem _ _ hy))
      · simp [coor,hu,inv_mul_cancel₀ (sub_ne_zero.mpr hj)]
      · intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · simp [coor]
        · simp [hz _ hk]
  obtain ⟨y,hy,h₁,h₀⟩ := gen (univ.erase a) (by simp)
  have hy' : Pi.single a (1:ℂ) = y := by
    funext b
    by_cases hb : b = a
    · subst b; simp [h₁]
    · simp [hb,h₀ b (by simp [hb])]
  rwa [hy']

theorem monomial_span (hl : ∀ j, l j ≠ 0)
    (he : ∀ k, SlopeEquations l (ell k)) (hs : Function.Injective ell) :
    Submodule.span ℂ (Set.range (monomialRow ell)) = ⊤ := by
  apply top_unique
  intro y _
  have h : y = ∑ a, y a • Pi.single a (1:ℂ) := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (delta_mem hl he hs i)

private theorem det_sum (ell : Fin d → Fin m → ℂ) (c : Fin d → Finset (Fin m) → ℂ) :
    (Matrix.of fun i => ∑ s, c i s • monomialRow ell s).det =
      ∑ I : Fin d → Finset (Fin m), (∏ i, c i (I i)) * (monomialTable ell I).det := by
  have he := (Matrix.detRowAlternating (n := Fin d) (R := ℂ)).toMultilinearMap.map_sum
    (α := fun _ => Finset (Fin m)) (fun i s => c i s • monomialRow ell s)
  refine he.trans ?_
  refine sum_congr rfl fun I _ => ?_
  exact Matrix.det_mul_column (fun i => c i (I i)) (monomialTable ell I)

private theorem exists_det (hl : ∀ j, l j ≠ 0)
    (he : ∀ k, SlopeEquations l (ell k)) (hs : Function.Injective ell) :
    ∃ I, (monomialTable ell I).det ≠ 0 := by
  have h (i : Fin d) : ∃ c : Finset (Fin m) → ℂ, ∑ s, c s • monomialRow ell s =
      (1 : Matrix (Fin d) (Fin d) ℂ) i := by
    rw [← Submodule.mem_span_range_iff_exists_fun,monomial_span hl he hs]
    trivial
  choose c hc using h
  have hu : (Matrix.of fun i => ∑ s, c i s • monomialRow ell s).det ≠ 0 := by
    simp_rw [hc]
    exact ne_zero_of_eq_one Matrix.det_one
  rw [det_sum] at hu
  obtain ⟨I,_,hI⟩ := exists_ne_zero_of_sum_ne_zero hu
  exact ⟨I,right_ne_zero_of_mul hI⟩

private def coefficient (u v : Fin m → ℂ) (s t : Finset (Fin m)) : ℂ :=
  if t ⊆ s then (∏ j ∈ t, v j) * (∏ j ∈ s \ t, u j) else 0

private theorem shift_row (ell : Fin d → Fin m → ℂ) (u v : Fin m → ℂ)
    (s : Finset (Fin m)) :
    monomialRow (fun i j => u j + v j * ell i j) s =
      ∑ t, coefficient u v s t • monomialRow ell t := by
  funext k
  simp only [monomialRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coefficient,ite_mul,
    zero_mul,←sum_filter]
  have hp : univ.filter (fun t => t ⊆ s) = s.powerset := by ext; simp
  rw [hp]
  simp_rw [add_comm (u _)]
  rw [prod_add (fun j => v j * ell k j) u s]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib]
  ring

def monomialWeight (I : Fin d → Finset (Fin m)) := ∑ i, (I i).card

theorem det_affine (ell : Fin d → Fin m → ℂ) (I : Fin d → Finset (Fin m))
    (hmin : ∀ J, (monomialTable ell J).det ≠ 0 → monomialWeight I ≤ monomialWeight J)
    (u v : Fin m → ℂ) :
    (monomialTable (fun k j => u j + v j * ell k j) I).det =
      (∏ i, ∏ j ∈ I i, v j) * (monomialTable ell I).det := by
  unfold monomialTable at *
  simp_rw [shift_row]
  rw [det_sum ell (fun i t => coefficient u v (I i) t)]
  rw [sum_eq_single I]
  · simp [coefficient,monomialTable]
  · intro J _ hne
    by_cases hJ : ∀ i, J i ⊆ I i
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
      have hlt : monomialWeight J < monomialWeight I := sum_lt_sum (fun k _ => card_le_card (hJ k))
        ⟨i,mem_univ _,card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJ i,hi⟩)⟩
      have hzero : (monomialTable ell J).det = 0 :=
        Classical.byContradiction fun hn => (not_le.mpr hlt) (hmin J hn)
      rw [hzero,mul_zero]
    · obtain ⟨i,hi⟩ := not_forall.mp hJ
      rw [prod_eq_zero (mem_univ i) (show coefficient u v (I i) (J i) = 0 by
        simp [coefficient,hi]),zero_mul]
  · simp

/-- One family of monomials works for every coordinatewise affine
change. In particular the same sets can be used for all signs in (8). -/
theorem common_monomials (hl : ∀ j, l j ≠ 0)
    (he : ∀ k, SlopeEquations l (ell k)) (hs : Function.Injective ell) :
    ∃ I : Fin d → Finset (Fin m), Function.Injective I ∧
      (monomialTable ell I).det ≠ 0 ∧
      ∀ u v : Fin m → ℂ, (∀ j, v j ≠ 0) →
        (monomialTable (fun k j => u j + v j * ell k j) I).det ≠ 0 := by
  classical
  let S := univ.filter fun I => (monomialTable ell I).det ≠ 0
  obtain ⟨I₀,h₀⟩ := exists_det hl he hs
  obtain ⟨I,hi,hmin⟩ := exists_min_image S monomialWeight ⟨I₀,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  have hI := (mem_filter.mp hi).2
  refine ⟨I,?_,hI,?_⟩
  · intro i j hij
    by_contra hne
    exact hI (Matrix.det_zero_of_row_eq hne (show monomialTable ell I i = monomialTable ell I j
      from congrArg (monomialRow ell) hij))
  · intro u v hv
    rw [det_affine ell I (fun J hJ => hmin _ (mem_filter.mpr ⟨mem_univ _,hJ⟩))]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ =>
      prod_ne_zero_iff.mpr fun j _ => hv j) hI

end XXZ.Step60.Free
