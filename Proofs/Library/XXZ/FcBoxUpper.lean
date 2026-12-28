import XXZ.FcFiltered
import XXZ.FcLift

/-! Upper bound on the generic rank in finite.tex. Substitution of f
preserves the degree bounds for the two weight functions. The images
of the standard basis under the injection G cost a fixed extra degree. -/

noncomputable section
open MvPolynomial Finsupp
namespace XXZ.Step37.WeightedMap

variable {σ : Type} {r : ℕ}
local notation "A" => MvPolynomial σ ℂ

private theorem piece_pow {w : σ → ℕ} {p : A} {m : ℕ}
    (hp : p ∈ piece w m) (k : ℕ) : p^k ∈ piece w (k*m) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact piece_of_homogeneous (isWeightedHomogeneous_one ℂ w)
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact piece_mul ih hp

private theorem piece_prod {w : σ → ℕ} (f : σ → A) (d : σ → ℕ)
    (hf : ∀ i, f i ∈ piece w (d i)) (s : Finset σ) :
    (∏ i ∈ s, f i) ∈ piece w (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact piece_of_homogeneous (isWeightedHomogeneous_one ℂ w)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact piece_mul (hf i) ih

/-- A monomial of output weight at most m becomes a polynomial of
input weight at most m. Extend this term by term to the whole piece. -/
theorem piece_aeval (w d : σ → ℕ) (f : σ → A)
    (hb : ∀ i k, d i < k → weightedHomogeneousComponent w k (f i) = 0)
    {m : ℕ} {p : A} (hp : p ∈ piece d m) :
    aeval f p ∈ piece w m := by
  classical
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun v hv => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  apply (piece w m).smul_mem
  apply piece_mono (mem_piece.mp hp v hv)
  rw [weight_apply]
  exact piece_prod (fun i => (f i)^(v i)) (fun i => v i * d i)
    (fun i => piece_pow (piece_of_sum (hb i)) _) v.support

variable [Fintype σ]

/-- Embedding r copies of the output ring in the input ring
bounds r times the filtered output dimension by the filtered input
dimension, with a fixed shift independent of the cutoff m. -/
theorem upper_comparison (w d : σ → ℕ) (hw : ∀ i, 0 < w i) (hd : ∀ i, 0 < d i)
    (f : σ → A) (hb : ∀ i k, d i < k → weightedHomogeneousComponent w k (f i) = 0)
    (hi : AlgebraicIndependent ℂ f)
    (G : (Fin r → ring f) →ₗ[ring f] (A)) (hG : Function.Injective G) :
    ∃ c, ∀ m, r * boxCount d m ≤ boxCount w (m+c) := by
  classical
  let u (i : Fin r) := G (Pi.single i 1)
  let c := ∑ i, weightedTotalDegree w (u i)
  have hu (i : Fin r) : u i ∈ piece w c :=
    piece_mono (Finset.single_le_sum (f := fun j => weightedTotalDegree w (u j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (in_piece w (u i))
  refine ⟨c, fun m => ?_⟩
  let e := hi.aevalEquiv
  let L : (Fin r → piece d m) →ₗ[ℂ] (Fin r → ring f) :=
    LinearMap.pi fun i => e.toLinearMap.comp ((piece d m).subtype.comp (LinearMap.proj i))
  have hL : Function.Injective L := by
    intro x y h
    exact funext fun i => Subtype.ext (e.injective (congrFun h i))
  have hmem (x : Fin r → piece d m) : G (L x) ∈ piece w (m+c) := by
    rw [← Finset.univ_sum_single (L x), map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hsingle : Pi.single i (L x i) = (L x i) • (Pi.single i 1 : Fin r → ring f) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hsingle, map_smul, Algebra.smul_def]
    change algebraMap (ring f) (A) (hi.aevalEquiv (x i).val) * u i ∈ _
    rw [hi.algebraMap_aevalEquiv]
    exact piece_mul (piece_aeval w d f hb (x i).property) (hu i)
  let g : (Fin r → piece d m) →ₗ[ℂ] (piece w (m+c)) :=
    ((G.restrictScalars ℂ).comp L).codRestrict _ hmem
  have hg : Function.Injective g := by
    intro x y he
    exact hL (hG (congrArg Subtype.val he))
  have := finite_piece d hd m
  have := finite_piece w hw (m+c)
  have h := LinearMap.finrank_le_finrank_of_injective hg
  simpa only [Module.finrank_pi_fintype, finrank_piece, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] using h

end XXZ.Step37.WeightedMap
