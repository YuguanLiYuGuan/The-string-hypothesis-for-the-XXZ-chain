import XXZ.FcRank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Step 60, fusion §4.3. The homogeneous TQ system has n+1
coefficient unknowns. We specialize its maximal minors instead of making
a choice of a normalized polynomial across the exceptional parameters. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step60.Fusion
variable {m : ℕ} {ι S : Type*} [Fintype ι] [DecidableEq ι]

theorem common_kernel (a : S → Fin m → ℂ)
    (h : ∀ u : Fin m → S, (Matrix.of fun i j => a (u i) j).det = 0) :
    ∃ c : Fin m → ℂ, c ≠ 0 ∧ ∀ z, (∑ j, a z j * c j) = 0 := by
  let U := Submodule.span ℂ (Set.range a)
  have hlt : U < ⊤ := by
    refine lt_top_iff_ne_top.mpr ?_
    intro hu
    have hr : Module.finrank ℂ (Submodule.span ℂ (Set.range a)) = m := by
      change Module.finrank ℂ U = _
      rw [hu,finrank_top,Module.finrank_pi,Fintype.card_fin]
    have hsub := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range a)
    rw [hr] at hsub
    obtain ⟨f,hf,hs,-⟩ := hsub
    choose u he using hf
    obtain ⟨c,hc,heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (h u)
    have hevery (b : Fin m → ℂ) : b ⬝ᵥ c = 0 := by
      have hb : b ∈ Submodule.span ℂ (Set.range f) := by rw [hs]; exact hu.ge trivial
      induction hb using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        rw [← he i]
        exact congrFun heq i
      | zero => simp
      | add _ _ _ _ hx hy => rw [add_dotProduct,hx,hy,zero_add]
      | smul _ _ _ hx => rw [smul_dotProduct,hx,smul_zero]
    exact hc (funext fun j => by simpa using hevery (Pi.single j 1))
  obtain ⟨φ,hφ,hl⟩ := U.exists_le_ker_of_lt_top hlt
  let c := fun j => φ (Pi.single j 1)
  have expand (y : Fin m → ℂ) : φ y = ∑ j, y j * c j := by
    have e : y = ∑ j, y j • Pi.single j (1:ℂ) := by
      ext i
      simp [Pi.single_apply]
    rw [e,map_sum]
    simp only [map_smul,smul_eq_mul,c]
    simp [Pi.single_apply]
  refine ⟨c,fun he => hφ ?_,fun z => ?_⟩
  · apply LinearMap.ext
    intro y
    simpa [he] using expand y
  · rw [← expand]
    exact hl (Submodule.subset_span (Set.mem_range_self z))

def alt (W : Fin m → Fin m → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • (List.ofFn (fun j => W (σ j) j)).prod

private theorem eigen_list (l : List S) (W : S → Matrix ι ι ℂ) (a : S → ℂ)
    (v : ι → ℂ) (he : ∀ j, W j *ᵥ v = a j • v) :
    (l.map W).prod *ᵥ v = (l.map a).prod • v := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,← mulVec_mulVec,
      ih,mulVec_smul,he,smul_smul,mul_comm]

theorem alt_eigen (W : Fin m → Fin m → Matrix ι ι ℂ) (a : Fin m → Fin m → ℂ)
    (v : ι → ℂ) (he : ∀ i j, W i j *ᵥ v = a i j • v) :
    alt W *ᵥ v = (Matrix.of a).det • v := by
  rw [alt,sum_mulVec,Matrix.det_apply,Finset.sum_smul]
  refine sum_congr rfl fun σ _ => ?_
  have hm := eigen_list (List.ofFn (id : Fin m → Fin m))
    (fun j => W (σ j) j) (fun j => a (σ j) j) v (fun _ => he _ _)
  simp only [List.map_ofFn,Function.comp_id,Fin.prod_ofFn] at hm
  simp only [Matrix.of_apply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · simpa only [hs,one_smul] using hm
  · rw [hs,Units.neg_smul,Units.neg_smul,one_smul,one_smul,neg_mulVec,neg_smul,hm]

theorem zero_of_span (A : Matrix ι ι ℂ) (v : ι → ι → ℂ)
    (h : Submodule.span ℂ (Set.range v) = ⊤) (he : ∀ i, A *ᵥ v i = 0) : A = 0 := by
  have hker : Submodule.span ℂ (Set.range v) ≤ LinearMap.ker A.mulVecLin :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact he i)
  rw [h] at hker
  ext i j
  have ht : A *ᵥ Pi.single j 1 = 0 := hker trivial
  simpa using congrFun ht i

end XXZ.Step60.Fusion

