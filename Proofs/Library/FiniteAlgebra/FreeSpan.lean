import XXZ.PhaseThreeFreeGauss

/-! Step 60, free point §5. Extend the span of the saturated order
basis to K[X]. Its trace determinant divides the trace determinant
of any D test matrices in that span. Use integral test matrices to
deduce the integral quotient for the first nonzero coefficient. -/
noncomputable section
open Matrix Finset Polynomial NumberField
namespace XXZ.Step60.Free
open Step33 Step37 Step61.Fixed Arithmetic
variable {n c : ℕ} {K : Type} [Field K] [NumberField K]

abbrev Square (n : ℕ) (R : Type) [CommRing R] := Matrix (Word n) (Word n) R[X]

def basisAt (n : ℕ) (K : Type) [Field K] [NumberField K] (i : Word n) : Square n K :=
  ((rb_basis n (fullRank_all n) i).val).map (mapRingHom (algebraMap ℚ K))

def orderSpan (n : ℕ) (K : Type) [Field K] [NumberField K] :
    Submodule K[X] (Square n K) := Submodule.span _ (Set.range (basisAt n K))

theorem map_mem_orderSpan {A : Square n ℚ} (ha : A ∈ order n) :
    A.map (mapRingHom (algebraMap ℚ K)) ∈ orderSpan n K := by
  let b := rb_basis n (fullRank_all n)
  let x : order n := ⟨A,ha⟩
  let f := mapRingHom (algebraMap ℚ K)
  apply (Submodule.mem_span_range_iff_exists_fun K[X]).mpr
  refine ⟨fun i => f (b.repr x i), ?_⟩
  have hx : ∑ i, b.repr x i • (b i).val = A := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using
      congrArg (fun y : order n => y.val) (b.sum_repr x)
  apply Matrix.ext
  intro s t
  have he := congrArg (fun U => f (U s t)) hx
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    basisAt, Matrix.map_apply, b, f] using he

theorem one_mem_orderSpan : (1 : Square n K) ∈ orderSpan n K := by
  simpa only [Matrix.map_one _ (map_zero _) (map_one _)] using
    (map_mem_orderSpan (K := K) (n := n) (one_mem_orderOf (jointAlgebra n)))

theorem mul_mem_orderSpan {A B : Square n K} (ha : A ∈ orderSpan n K) (hb : B ∈ orderSpan n K) :
    A * B ∈ orderSpan n K := by
  obtain ⟨u,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp ha
  obtain ⟨v,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp hb
  rw [Matrix.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Matrix.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [smul_mul_assoc,mul_smul_comm]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  rw [basisAt,basisAt,←Matrix.map_mul]
  exact map_mem_orderSpan (mul_mem_orderOf (jointAlgebra n)
    ((rb_basis n (fullRank_all n)) i).property ((rb_basis n (fullRank_all n)) j).property)

theorem traceGram_dvd (U : Word n → Square n K) (hu : ∀ i, U i ∈ orderSpan n K) :
    (xxzPoly n).map (algebraMap ℤ K) ∣ traceGram U := by
  choose P hp using fun i => (Submodule.mem_span_range_iff_exists_fun K[X]).mp (hu i)
  rw [grm_traceGram_transition (basisAt n K) U (Matrix.of fun i j => P j i) (fun j => (hp j).symm)]
  apply dvd_mul_of_dvd_right
  let b := rb_basis n (fullRank_all n)
  have he : traceGram (basisAt n K) = (orderGram b).map (algebraMap ℚ K) :=
    grm_traceGram_mapPoly (algebraMap ℚ K) (fun i => (b i).val)
  obtain ⟨r,_,hr⟩ := orderGram_multiple b
  rw [he,hr,Polynomial.map_mul,Polynomial.map_map,
    show (algebraMap ℚ K).comp (Int.castRingHom ℚ) = algebraMap ℤ K from Subsingleton.elim _ _]
  exact dvd_mul_left _ _

def extendTest (K : Type) [Field K] [NumberField K] :
    Square n (𝓞 K) →+* Square n K :=
  (mapRingHom (algebraMap (𝓞 K) K)).mapMatrix

theorem productAt_of_family (U : Word n → Square n (𝓞 K))
    (hu : ∀ i, extendTest K (U i) ∈ orderSpan n K)
    (hne : traceGram (fun i => extendTest K (U i)) ≠ 0)
    (hprod : ∀ σ : K →+* ℂ, Tables n c (σ (traceGram (fun i => extendTest K (U i))).trailingCoeff)) :
    ProductAt n c := by
  apply productAt_of_dvd hne _ (traceGram_dvd _ hu) hprod
  exact ⟨traceGram U, (grm_traceGram_mapPoly _ U).symm⟩

end XXZ.Step60.Free
