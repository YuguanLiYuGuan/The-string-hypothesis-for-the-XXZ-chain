import XXZ.PhaseThreeDimensionImages
import XXZ.PhaseThreeDimensionNodes

/-! Passage from the rank calculation to the trace of an arbitrary limit.
No conditions on the multiplicities of R are used. -/
noncomputable section
open Polynomial Complex Finset
namespace XXZ.Step61.Dimension
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d n k : ℕ} {R P f : ℂ[X]} {U : ℕ → ℂ} {K : Subfield ℂ}

theorem coefficients_in (hK : coefficients m d U ⊆ K) :
    ((Set.range (orbitLambda m d).coeff ⊆ K ∧ Set.range (orbitZ m).coeff ⊆ K) ∧
    Set.range (derivative (orbitZ m)).coeff ⊆ K) ∧
    ((Set.range (fun i : ℕ × Fin m => s (U i.1+(i.2.val:ℂ)*angle d m)) ⊆ K ∧
    Set.range (fun i : ℕ × Fin m => s (U i.1+(i.2.val:ℂ)*angle d m + angle d m/2)) ⊆ K) ∧
    Set.range (fun i : ℕ × Fin m => s (U i.1+(i.2.val:ℂ)*angle d m - angle d m/2)) ⊆ K) ∧
    Set.range (fun i => s (U i)) ⊆ K := by
  simp only [coefficients,Set.union_subset_iff] at hK
  exact ⟨hK.1.1.1.1,⟨⟨hK.1.1.1.2,hK.1.1.2⟩,hK.1.2⟩,hK.2⟩

theorem columns_mem (hm : 0 < m) (hK : coefficients m d U ⊆ K) (hR : R.Monic)
    (i t : ℕ) : Φ m d R (X^i) (U t) ∈ hull K (groups (orbitLambda m d) R) := by
  obtain ⟨⟨⟨hl,hz⟩,hd⟩,⟨⟨ha,hb⟩,hc⟩,hu⟩ := coefficients_in hK
  let G := hull K (groups (orbitLambda m d) R)
  have h0 : K ≤ G := base_le _ _
  have hz' (j : ℕ) := hz (Set.mem_range_self j)
  have hp : 0 < (orbitLambda m d).natDegree := by
    rw [orbitLambda,natDegree_sub_C,(orbitZ_monic hm).2]; exact hm
  have hrr {x : ℂ} (hx : x ∈ K) := reduced_eval hp (fun j => hl (Set.mem_range_self j)) hR hx
  apply G.mul_mem (h0 (K.sub_mem (eval_mem hz' (hu (Set.mem_range_self t)))
    (eval_mem hz' (K.neg_mem K.one_mem))))
  unfold avg
  refine G.sum_mem fun j _ => ?_
  simp only [eval_pow,eval_X]
  have hs : s (U t+(j.val:ℂ)*angle d m) ∈ K := ha (Set.mem_range_self (t,j))
  exact G.div_mem (G.div_mem (h0 (K.pow_mem hs i))
    (G.mul_mem (hrr (hb (Set.mem_range_self (t,j)))) (hrr (hc (Set.mem_range_self (t,j))))))
    (h0 (K.mul_mem (K.add_mem K.one_mem hs)
      (eval_mem (fun j => hd (Set.mem_range_self j)) hs)))

theorem Φ_source (m d : ℕ) (R : ℂ[X]) (y : Limit.Point n) (u : ℂ) :
    Φ m d R (Limit.monicValue 0 (2*n) y) u =
    (∑ i : Fin (2*n), y i * Φ m d R (X^i.val) u) + Φ m d R (X^(2*n)) u := by
  have h := Φ_mono m d u R (Nat.lt_succ_of_le (Limit.monic_deg 0 (2*n) y).2.le)
  rw [Fin.sum_univ_castSucc] at h
  rw [h]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp [Limit.monic_coeff,Limit.monicVar,Limit.variableAt,i.isLt]
  · simp [Limit.monic_coeff,Limit.monicVar]

theorem monic_eval_mem {A : Subfield ℂ} (hf : f.Monic) (hdeg : f.natDegree = k)
    (hc : ∀ i : Fin k, f.coeff i.val ∈ A) {z : ℂ} (hz : z ∈ A) : f.eval z ∈ A := by
  rw [eval_eq_sum_range,hdeg,sum_range_succ,←hdeg,hf.coeff_natDegree,hdeg]
  exact A.add_mem (A.sum_mem (fun i hi => A.mul_mem
    (hc ⟨i,mem_range.mp hi⟩) (A.pow_mem hz _))) (A.mul_mem A.one_mem (A.pow_mem hz _))

theorem trace_independent (hm : 0 < m) (hd : d.Coprime m) (hk : 0 < k)
    (hR : R.Monic) (hn : R.natDegree + k*m = n)
    (hf : f.Monic) (hdeg : f.natDegree = 2*k) (hK : coefficients m d U ⊆ K)
    (hu : ∀ j, Good m d 1 (U j))
    (hi : Function.Injective (fun j => (orbitEll m d).eval (s (U j))))
    {y : Limit.Point n} (hy : AlgebraicIndependent K y)
    (hs : TraceAt m d (Limit.monicValue 0 (2*n) y) R f) :
    AlgebraicIndependent K (fun i : Fin (2*k) => f.coeff i.val) := by
  let T := groups (orbitLambda m d) R
  have ht : T.Finite := groups_finite _ _
  let z := fun j => (orbitEll m d).eval (s (U j))
  let J := {j : ℕ // z j ∉ T}
  let V := fun j : J => U j.val
  have hv (j : J) : Good m d R (V j) := refine_good hm (hu j.val) hR.ne_zero j.property
  have hx : (Set.range (fun j : J => z j.val)).Infinite := by
    apply ((Set.infinite_range_of_injective hi).sdiff ht).mono
    rintro _ ⟨⟨j,rfl⟩,hj⟩
    exact ⟨⟨j,hj⟩,rfl⟩
  have hr := rank_lower hm hd hR hk hn V hv hx (fun j => j.property)
  rw [← Fintype.card_fin (2*k)] at hr
  refine independent_of_tests K T ht (col n m d R V)
    (fun i j => columns_mem hm hK hR _ j.val) hr y hy _ ?_
  intro j
  let A := hull K (T ∪ Set.range (fun i : Fin (2*k) => f.coeff i.val))
  have hz : z j.val ∈ K := by
    obtain ⟨⟨⟨_,hz⟩,_⟩,_,hu⟩ := coefficients_in hK
    change (orbitEll m d).eval (s (U j.val)) ∈ K
    simp only [orbitEll,eval_mul,eval_C,eval_sub]
    exact K.mul_mem (K.pow_mem (K.neg_mem K.one_mem) _)
      (K.sub_mem (eval_mem (fun i => hz (Set.mem_range_self i)) (hu (Set.mem_range_self j.val)))
        (eval_mem (fun i => hz (Set.mem_range_self i)) (K.neg_mem K.one_mem)))
  have h₁ : f.eval (z j.val) ∈ A := monic_eval_mem hf hdeg
    (fun i => subset_hull _ _ (Or.inr (Set.mem_range_self i))) (base_le _ _ hz)
  have h₂ : Φ m d R (X^(2*n)) (V j) ∈ A :=
    hull_mono Set.subset_union_left (columns_mem hm hK hR _ j.val)
  have e := (Φ_source m d R y (V j)).symm.trans
    (hs _ (hv j).1 (hv j).2.1 (hv j).2.2)
  exact (eq_sub_of_add_eq e).symm ▸ A.sub_mem h₁ h₂

end XXZ.Step61.Dimension

