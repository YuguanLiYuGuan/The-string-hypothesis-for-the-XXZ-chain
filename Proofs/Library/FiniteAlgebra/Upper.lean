import XXZ.PhaseThreeUpperCoefficients
import XXZ.FcRank
import XXZ.PhaseThreeReduce

/-! The coarse upper degree bound of step14_degree.md, using products of
bounded length. The determinant of a change of family that becomes
independent at one specialization is nonzero over the polynomial ring.
The estimates at infinity of step42_degree.md are separate. -/

noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step37
open Step33

namespace Upper

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def DegreeLE (A : Matrix ι ι ℚ[X]) (d : ℕ) : Prop := ∀ i j, (A i j).natDegree ≤ d

omit [DecidableEq ι] in
theorem DegreeLE.mul {A B : Matrix ι ι ℚ[X]} {d e : ℕ}
    (hA : DegreeLE A d) (hB : DegreeLE B e) : DegreeLE (A*B) (d+e) := by
  intro i j
  rw [Matrix.mul_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_mul_le ..).trans (Nat.add_le_add (hA i k) (hB k j))

theorem det_degree {A : Matrix ι ι ℚ[X]} {d : ℕ} (h : DegreeLE A d) :
    A.det.natDegree ≤ Fintype.card ι * d := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hp : (∏ i, A (σ i) i).natDegree ≤ Fintype.card ι * d := by
    refine (natDegree_prod_le _ _).trans ?_
    simpa [nsmul_eq_mul] using sum_le_card_nsmul univ
      (fun i => (A (σ i) i).natDegree) d (fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · rwa [hs,one_smul]
  · rwa [hs,Units.neg_smul,one_smul,natDegree_neg]

omit [DecidableEq ι] in
theorem gram_degree (A : κ → Matrix ι ι ℚ[X]) {d : ℕ} (h : ∀ i, DegreeLE (A i) d) :
    (traceGram A).natDegree ≤ Fintype.card κ * (d+d) := by
  apply det_degree
  intro i j
  rw [Matrix.of_apply,trace]
  exact natDegree_sum_le_of_forall_le _ _ fun k _ => ((h i).mul (h j)) k k

omit [Fintype ι] [DecidableEq ι] in
theorem transition_ne {V : Submodule ℚ[X] (Matrix ι ι ℚ[X])}
    (b : Module.Basis κ ℚ[X] V) (B : κ → V) (φ : ℚ[X] →+* ℂ)
    (h : LinearIndependent ℂ (fun j => (B j).val.map φ)) :
    (b.toMatrix B).det ≠ 0 := by
  intro hd
  have hz : ((b.toMatrix B).map φ).det = 0 := by
    change (φ.mapMatrix (b.toMatrix B)).det = 0
    rw [← φ.map_det,hd,map_zero]
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  apply hv
  funext k
  refine Fintype.linearIndependent_iff.mp h v ?_ k
  have eq (j : κ) : (B j).val.map φ =
      ∑ i, φ ((b.toMatrix B) i j) • (b i).val.map φ := by
    have hb := congrArg V.subtype (b.sum_toMatrix_smul_self B j)
    rw [map_sum] at hb
    ext a c
    have hx := congrArg (fun m => φ (m a c)) hb
    simp only [Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul] at hx
    simp only [Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact hx.symm
  simp_rw [eq,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [← sum_smul]
  have h0 := congrFun he i
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.zero_apply] at h0
  simp_rw [mul_comm (v _)]
  rw [h0,zero_smul]

/-- The nonzero determinant of the change of family survives in the
polynomial identity for trace determinants. -/
theorem M_le_family (n d : ℕ) (B : Fin (orderBasis n).1 → order n)
    (φ : ℚ[X] →+* ℂ)
    (hi : LinearIndependent ℂ (fun j => (B j).val.map φ))
    (hb : ∀ j, DegreeLE (B j).val d) :
    M n ≤ (orderBasis n).1 * (d+d) := by
  let b := (orderBasis n).2
  have hd := transition_ne b B φ hi
  have hg : traceGram (fun j => (B j).val) ≠ 0 := by
    rw [grm_traceGram_family (jointAlgebra n) b B]
    exact mul_ne_zero (pow_ne_zero _ hd) (grm_tracePoly_ne_zero n (coeffCommute_all n))
  have h := Polynomial.natDegree_le_of_dvd
    (grm_traceGram_dvd_family (jointAlgebra n) b B) hg
  have up := gram_degree (fun j => (B j).val) hb
  rw [Fintype.card_fin] at up
  exact h.trans up


theorem product_mem (n : ℕ) (l : List ℕ) :
    (l.map (transferCoeff n)).prod ∈ order n := by
  induction l with
  | nil => exact one_mem_orderOf _
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_mem_orderOf _ (transferCoeff_mem_order n i) ih

theorem product_degree (n L : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, i ≤ L) :
    DegreeLE (l.map (transferCoeff n)).prod (l.length * L) := by
  induction l with
  | nil =>
    intro i j
    simp only [List.map_nil,List.prod_nil,Matrix.one_apply]
    split <;> simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,Nat.succ_mul l.length L,
      Nat.add_comm (l.length * L) L]
    refine DegreeLE.mul ?_ (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)))
    exact fun s t => (transferCoeff_natDegree_le n i s t).trans (hl i (by simp))

theorem product_eval (n : ℕ) (φ : ℚ[X] →+* ℂ) (l : List ℕ) :
    (l.map (transferCoeff n)).prod.map φ =
      (l.map (fun j => (transferCoeff n j).map φ)).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons,List.prod_cons,Matrix.map_mul,ih]

theorem choose_words {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℂ) (L d r : ℕ)
    (h : r ≤ Module.finrank ℂ (Reduce.shortSpan L d A)) :
    ∃ l : Fin r → List ℕ, (∀ k, (l k).length ≤ d) ∧ (∀ k i, i ∈ l k → i ≤ L) ∧
      LinearIndependent ℂ (fun k => ((l k).map A).prod) := by
  let S : Set (Matrix ι ι ℂ) := {P | ∃ l : List ℕ, l.length ≤ d ∧
    (∀ i ∈ l, i ≤ L) ∧ P = (l.map A).prod}
  obtain ⟨f,hf,-,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  let e : Fin r → Fin (Module.finrank ℂ (Submodule.span ℂ S)) := Fin.castLE h
  have hl (k : Fin r) : ∃ l : List ℕ, l.length ≤ d ∧
      (∀ i ∈ l, i ≤ L) ∧ f (e k) = (l.map A).prod := hf _
  choose l hd hb he using hl
  refine ⟨l,hd,hb,?_⟩
  simp_rw [← he]
  exact hi.comp e (Fin.castLE_injective h)

end Upper

/-- L bounds the generator indices and d bounds the number of factors.
A lower dimension bound at the specialization implies generic full rank. -/
theorem M_le_short_general (n : ℕ) (x : ℂ) (L d : ℕ)
    (hdim : (2*n).choose n ≤ Module.finrank ℂ (fcAlgebra n x))
    (hs : (fcAlgebra n x).toSubmodule ≤ Reduce.shortSpan L d
      (fun j => (transferCoeff n j).map (eval₂RingHom (algebraMap ℚ ℂ) x))) :
    M n ≤ 2 * (2*n).choose n * (d * L) := by
  let φ := eval₂RingHom (algebraMap ℚ ℂ) x
  let A := fun j => (transferCoeff n j).map φ
  have h : FullRank n := le_antisymm (joint_finrank_le n)
    (hdim.trans (fc_specialization_le n x))
  have hc : (orderBasis n).1 = (2*n).choose n := by
    simpa only [Fintype.card_fin,Word,sector_card] using rb_card n h
  obtain ⟨l,hl,hL,hi⟩ := Upper.choose_words A L d (orderBasis n).1
    (hc.le.trans (hdim.trans (Submodule.finrank_mono hs)))
  let B : Fin (orderBasis n).1 → order n :=
    fun k => ⟨_,Upper.product_mem n (l k)⟩
  have he : LinearIndependent ℂ (fun k => (B k).val.map φ) := by
    simp only [B,Upper.product_eval]
    exact hi
  have hb (k) : Upper.DegreeLE (B k).val (d*L) := fun s t =>
    (Upper.product_degree n L _ (hL k) s t).trans (Nat.mul_le_mul_right L (hl k))
  refine (Upper.M_le_family n (d*L) B φ he hb).trans_eq ?_
  rw [hc]
  ring

/-- The half-filled upper bound with both cutoffs equal to the chain length. -/
theorem M_le_short (n : ℕ) (_hn : 2 ≤ n) (_h : FullRank n) (η : ℝ) (_hη : 0 < η)
    (hdim : (2*n).choose n ≤ Module.finrank ℂ (fcAlgebra n (2*Real.cosh η)))
    (hs : (fcAlgebra n (2*Real.cosh η)).toSubmodule ≤ Reduce.shortSpan (2*n) (2*n)
      (fun j => (transferCoeff n j).map
        (eval₂RingHom (algebraMap ℚ ℂ) ((2*Real.cosh η : ℝ) : ℂ)))) :
    M n ≤ 2 * (2*n).choose n * (2*n)^2 := by
  rw [pow_two]
  apply M_le_short_general n (2*Real.cosh η) _ _ hdim
  simpa using hs

end XXZ.Step37
