import XXZ.FcFiltered
import XXZ.FcLift

/-! Replacing the free-module argument for the generic rank in finite.tex.
An injection into r copies of the output ring shifts filtration by a
constant independent of the input degree. -/
noncomputable section
open MvPolynomial Finsupp
namespace XXZ.Step37.WeightedMap

variable {σ : Type} [Fintype σ] {r : ℕ}
local notation "A" => MvPolynomial σ ℂ

theorem filtered_bound (w d : σ → ℕ) (hw : ∀ i, 0 < w i) (hd : ∀ i, 0 < d i)
    (f : σ → A) (hb : ∀ i k, d i < k → weightedHomogeneousComponent w k (f i) = 0)
    (hv : ∀ x : σ → ℂ, (∀ i, eval x (weightedHomogeneousComponent w (d i) (f i)) = 0) →
      x = 0)
    (L : (A) →ₗ[ℂ] (Fin r → A)) (hL : ∀ i p j, L (f i * p) j = X i * L p j) :
    ∃ c : ℕ, ∀ m, ∀ p ∈ piece w m, ∀ j, L p j ∈ piece d (m+c) := by
  classical
  let q := fun i => weightedHomogeneousComponent w (d i) (f i)
  have hq (i) : IsWeightedHomogeneous w (q i) (d i) :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  obtain ⟨N,hN⟩ := cutoff w q hv
  let B := N + ∑ i, d i
  obtain ⟨c,hc⟩ := finite_bound w d hw L B
  refine ⟨c, ?_⟩
  have hin (k : ℕ) (p : A) (hp : IsWeightedHomogeneous w p k) (j : Fin r) :
      L p j ∈ piece d (k+c) := by
    induction k using Nat.strong_induction_on generalizing p with
    | ind k ih =>
      by_cases hk : k < B
      · exact piece_mono (Nat.le_add_left _ _)
          (hc p (piece_mono hk.le (piece_of_homogeneous hp)) j)
      have hI := hN k ((Nat.le_add_right N _).trans (le_of_not_gt hk)) p hp
      obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hI
      have he := congrArg (weightedHomogeneousComponent w k) ha
      rw [map_sum, hp.weightedHomogeneousComponent_same] at he
      rw [← he, map_sum, Finset.sum_apply]
      apply Submodule.sum_mem
      intro i _
      have hi : d i ≤ k := by
        have hdi : d i ≤ ∑ j, d j := Finset.single_le_sum (f := d)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        unfold B at hk
        omega
      rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right (hq i) hi]
      let b := weightedHomogeneousComponent w (k - d i) (a i)
      have bh : IsWeightedHomogeneous w b (k - d i) :=
        weightedHomogeneousComponent_isWeightedHomogeneous _ _
      have hbV := ih _ (Nat.sub_lt ((hd i).trans_le hi) (hd i)) b bh
      have hsV : L (b * f i) j ∈ piece d (k+c) := by
        rw [mul_comm,hL]
        have hx : (X i : A) ∈ piece d (d i) :=
          piece_of_homogeneous (isWeightedHomogeneous_X ℂ d i)
        exact piece_mono (by omega) (piece_mul hx hbV)
      have hl : L (b * (∑ l ∈ Finset.range (d i), weightedHomogeneousComponent w l (f i))) j
          ∈ piece d (k+c) := by
        rw [Finset.mul_sum,map_sum,Finset.sum_apply]
        apply Submodule.sum_mem
        intro l hl
        have hlt : k-d i+l < k := by have := Finset.mem_range.mp hl; omega
        exact piece_mono (Nat.add_le_add_right hlt.le _) (ih _ hlt _
          (bh.mul (weightedHomogeneousComponent_isWeightedHomogeneous _ _)))
      have hsum := sumThrough w (f i) (d i) (hb i)
      rw [Finset.sum_range_succ] at hsum
      have heq : b * q i = b * f i -
          b * (∑ j ∈ Finset.range (d i), weightedHomogeneousComponent w j (f i)) := by
        rw [eq_sub_iff_add_eq, ← mul_add, add_comm (q i)]
        exact congrArg (b * ·) hsum
      rw [show weightedHomogeneousComponent w (k-d i) (a i) = b from rfl, heq, map_sub,
        Pi.sub_apply]
      exact (piece d (k+c)).sub_mem hsV hl
  intro m p hp j
  rw [← piece_sum hp, map_sum, Finset.sum_apply]
  exact Submodule.sum_mem _ fun i hi =>
    piece_mono (Nat.add_le_add_right (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _)
      (hin i _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _) j)

theorem lower_comparison (w d : σ → ℕ) (hw : ∀ i, 0 < w i) (hd : ∀ i, 0 < d i)
    (f : σ → A) (hb : ∀ i k, d i < k → weightedHomogeneousComponent w k (f i) = 0)
    (hv : ∀ x : σ → ℂ, (∀ i, eval x (weightedHomogeneousComponent w (d i) (f i)) = 0) →
      x = 0) (hi : AlgebraicIndependent ℂ f)
    (G : (A) →ₗ[ring f] (Fin r → ring f)) (hG : Function.Injective G) :
    ∃ c, ∀ m, boxCount w m ≤ r * boxCount d (m+c) := by
  let e := hi.aevalEquiv.symm
  let L : (A) →ₗ[ℂ] (Fin r → A) :=
    LinearMap.pi fun i => e.toLinearMap.comp
      ((LinearMap.proj i).comp (G.restrictScalars ℂ))
  have hL : ∀ i p j, L (f i * p) j = X i * L p j := by
    intro i p j
    let s : ring f := hi.aevalEquiv (X i)
    have hs : (s : A) = f i := (hi.algebraMap_aevalEquiv (X i)).trans (aeval_X _ _)
    have hsp : f i * p = s • p := by rw [← hs]; rfl
    change e (G _ j) = X i * e (G p j)
    rw [hsp, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    simp [s,e]
  have hinj : Function.Injective L := by
    intro x y h
    exact hG (funext fun i => e.injective (congrFun h i))
  obtain ⟨c,hc⟩ := filtered_bound w d hw hd f hb hv L hL
  refine ⟨c,fun m => ?_⟩
  let g : (piece w m) →ₗ[ℂ] (Fin r → piece d (m+c)) :=
    LinearMap.pi fun i => (((LinearMap.proj i).comp L).comp
      (piece w m).subtype).codRestrict _ fun x => hc _ _ x.property _
  have hg : Function.Injective g := by
    intro x y h
    exact Subtype.ext (hinj (funext fun i => congrArg Subtype.val (congrFun h i)))
  have := finite_piece d hd (m+c)
  have h := LinearMap.finrank_le_finrank_of_injective hg
  simpa only [Module.finrank_pi_fintype,finrank_piece, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] using h

end XXZ.Step37.WeightedMap
