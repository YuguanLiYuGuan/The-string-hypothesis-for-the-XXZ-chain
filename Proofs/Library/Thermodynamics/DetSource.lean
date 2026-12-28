import XXZ.PhaseFourDetCritical
import XXZ.PhaseFourSiteUniversal

/-! The concrete map (F) in the polynomial ring of the Q,T
coefficients. The center w is an actual homogeneous solution.
The coefficient matrix gives the Koszul map of Stacks tag 0BWC. -/
noncomputable section
namespace XXZ.Step65.Det
open Step37 Step37.FcWronskian Matrix Complex MvPolynomial
variable {n : ℕ} (z : ℂ) (w : Index n → ℂ)

abbrev Inputs (n : ℕ) := MvPolynomial (Index n) ℂ

def translated (j : Index n) : Inputs n := X j - C (w j)

def quotientMatrix : Matrix (Index n) (Index n) (Inputs n) :=
  Matrix.of fun i j => C (1/2:ℂ) * (WeightedMap.jacobian (coordinate z) i j +
    C (WeightedMap.jacobianAt (coordinate z) w i j))

theorem quotient_eval (x : Index n → ℂ) :
    (quotientMatrix z w).map (eval x) = difference z x w := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,quotientMatrix,Matrix.of_apply,map_mul,map_add,eval_C,
    difference,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,WeightedMap.jacobianAt]

theorem quotient_mul (hw : site n z w = Polynomial.X^(2*n)) :
    quotientMatrix z w *ᵥ translated w = coordinate z := by
  funext i
  apply MvPolynomial.funext
  intro x
  have hv : eval x ∘ translated w = x-w := by
    funext j
    simp [translated]
  have hz : mapCoeff n z w = 0 := by
    funext j
    have hj : (finSumFinEquiv j).val < 2*n := by
      rw [two_mul]
      exact (finSumFinEquiv j).isLt
    simp only [mapCoeff,hw,Polynomial.coeff_X_pow,Pi.zero_apply,ite_eq_right hj.ne]
  have hs : difference z x w = difference z w x := by rw [difference,difference,add_comm]
  rw [RingHom.map_mulVec,quotient_eval,hv,hs,difference_mul,hz,sub_zero,coordinate_eval]

theorem jac_entry (i j : Index n) (x : Index n → ℂ) :
    WeightedMap.jacobianAt (coordinate z) x i j =
      (mapCoeff n z (x+direction (finSumFinEquiv j)) i -
       mapCoeff n z (x-direction (finSumFinEquiv j)) i) * (1/2) := by
  have e : WeightedMap.jacobianAt (coordinate z) x i j =
      J z x (finSumFinEquiv i) (finSumFinEquiv j) := by simp [J]
  rw [e,centered_J]
  rfl

end XXZ.Step65.Det

end

/-! Compatibility of a polynomial in Q,T with the analytic action on
physical eigenlines. These relations keep the entire matrix at the
center rather than only its value on a joint eigenvector. -/
noncomputable section
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
open Matrix Complex Finset MvPolynomial

def AtInput {n : ℕ} (α : ℂ) (ρ : Inputs n →+* FcMat n) (f : Line n → ℂ) (P : Inputs n) :=
  ∃ M, AtCenter α f M ∧ M α = ρ P

namespace AtInput
variable {n : ℕ} {α : ℂ} {ρ : Inputs n →+* FcMat n} {f g : Line n → ℂ} {P Q : Inputs n}

theorem scalar (hc : ∀ c : ℂ, ρ (C c) = c • 1)
    {a : ℂ → ℂ} (h : Meromorphic a) (ha : AnalyticAt ℂ a α) :
    AtInput α ρ (fun p => a p.η) (C (a α)) := by
  refine ⟨fun z => a z • 1,⟨⟨fun i j => h.mul (Meromorphic.const _),?_⟩,
    fun i j => ha.mul analyticAt_const⟩,(hc _).symm⟩
  intro p
  rw [smul_mulVec,one_mulVec]

theorem const (hc : ∀ c : ℂ, ρ (C c) = c • 1) (c : ℂ) :
    AtInput α ρ (fun _ => c) (C c) := scalar hc (Meromorphic.const c) analyticAt_const

theorem add (ha : AtInput α ρ f P) (hb : AtInput α ρ g Q) :
    AtInput α ρ (fun p => f p + g p) (P+Q) := by
  obtain ⟨M,⟨hm,he⟩,ha⟩ := ha
  obtain ⟨N,⟨hn,hg⟩,hb⟩ := hb
  refine ⟨fun z => M z+N z,⟨⟨fun i j => (hm.1 i j).add (hn.1 i j),?_⟩,
    fun i j => (he i j).add (hg i j)⟩,?_⟩
  · intro p;rw [add_mulVec,hm.2,hn.2,add_smul]
  simp only [ha,hb,map_add]

theorem sub (ha : AtInput α ρ f P) (hb : AtInput α ρ g Q) :
    AtInput α ρ (fun p => f p - g p) (P-Q) := by
  obtain ⟨M,⟨hm,he⟩,ha⟩ := ha
  obtain ⟨N,⟨hn,hg⟩,hb⟩ := hb
  refine ⟨fun z => M z-N z,⟨⟨fun i j => (hm.1 i j).sub (hn.1 i j),?_⟩,
    fun i j => (he i j).sub (hg i j)⟩,?_⟩
  · intro p;rw [sub_mulVec,hm.2,hn.2,sub_smul]
  simp only [ha,hb,map_sub]

theorem mul (ha : AtInput α ρ f P) (hb : AtInput α ρ g Q) :
    AtInput α ρ (fun p => f p * g p) (P*Q) := by
  obtain ⟨M,hM,ha⟩ := ha
  obtain ⟨N,hN,hb⟩ := hb
  exact ⟨_,hM.mul hN,by rw [ha,hb,map_mul]⟩

theorem sum {ι : Type} (hc : ∀ c : ℂ, ρ (C c) = c • 1)
    (s : Finset ι) {F : ι → Line n → ℂ} {A : ι → Inputs n}
    (h : ∀ i ∈ s, AtInput α ρ (F i) (A i)) :
    AtInput α ρ (fun p => ∑ i ∈ s, F i p) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (α:=α) hc 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod {ι : Type} (hc : ∀ c : ℂ, ρ (C c) = c • 1)
    (s : Finset ι) {F : ι → Line n → ℂ} {A : ι → Inputs n}
    (h : ∀ i ∈ s, AtInput α ρ (F i) (A i)) :
    AtInput α ρ (fun p => ∏ i ∈ s, F i p) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (α:=α) hc 1)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem det {ι : Type} [Fintype ι] [DecidableEq ι]
    (hc : ∀ c : ℂ, ρ (C c) = c • 1)
    {L : Line n → Matrix ι ι ℂ} {K : Matrix ι ι (Inputs n)}
    (h : ∀ i j, AtInput α ρ (fun p => L p i j) (K i j)) :
    AtInput α ρ (fun p => (L p).det) K.det := by
  simp only [Matrix.det_apply']
  apply sum hc _
  intro σ _
  apply AtInput.mul
  · simpa using (const (α:=α) hc ((Equiv.Perm.sign σ : ℤ) : ℂ))
  exact prod hc _ (fun i _ => h (σ i) i)

end AtInput
end XXZ.Step65.Det

end

/-! Apply the universal polynomial formulas of PhaseFourSiteUniversal
to the central matrix action. The formal Jacobian of (F) thus
evaluates to the analytic continuation of its physical representative. -/
noncomputable section
namespace XXZ.Step65.Det.AtInput
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
open Matrix Complex Finset MvPolynomial
variable {n : ℕ} {α : ℂ} {ρ : Inputs n →+* FcMat n}
    (hc : ∀ c : ℂ, ρ (C c) = c • 1)

include hc in
theorem expression {κ : Type} {F : Line n → κ → ℂ} {Y : κ → Inputs n}
    (e : FcExpr κ) (h : ∀ i, AtInput α ρ (fun p => F p i) (Y i)) :
    ∃ R : Inputs n, AtInput α ρ (fun p => e.eval (F p)) R ∧
      ∀ x, eval x R = e.eval (fun j => eval x (Y j)) := by
  induction e with
  | const c => exact ⟨_,const hc c,fun x => eval_C _⟩
  | var i => exact ⟨_,h i,fun _ => rfl⟩
  | add p q hp hq =>
    obtain ⟨P,ha,he⟩ := hp
    obtain ⟨Q,hb,hf⟩ := hq
    exact ⟨_,ha.add hb,fun x => by rw [map_add,he,hf,FcExpr.eval]⟩
  | mul p q hp hq =>
    obtain ⟨P,ha,he⟩ := hp
    obtain ⟨Q,hb,hf⟩ := hq
    exact ⟨_,ha.mul hb,fun x => by rw [map_mul,he,hf,FcExpr.eval]⟩

theorem output_eval (z : ℂ) (i : Index n) (w : Index n → ℂ) :
    (Universal.P n i).eval (fun j => j.elim z w) = mapCoeff n z w i := by
  rw [Universal.fixed_eval]
  unfold fcValues Universal.fixed
  rw [FcExpr.eval_subst]
  congr 1
  funext j
  cases j <;> rfl

include hc in
theorem output {F : Line n → Index n → ℂ} {Y : Index n → Inputs n}
    (h : ∀ i, AtInput α ρ (fun p => F p i) (Y i)) (i : Index n) :
    ∃ R : Inputs n, AtInput α ρ (fun p => mapCoeff n (cosh p.η) (F p) i) R ∧
      ∀ x, eval x R = mapCoeff n (cosh α) (fun j => eval x (Y j)) i := by
  let f := fun (p : Line n) (j : Option (Index n)) => j.elim (cosh p.η) (F p)
  let y := fun j : Option (Index n) => j.elim (C (cosh α)) Y
  have he (j) : AtInput α ρ (fun p => f p j) (y j) := by
    cases j with
    | none => exact scalar hc (a:=cosh) (fun z => analyticAt_cosh.meromorphicAt) analyticAt_cosh
    | some j => exact h j
  obtain ⟨R,hR,hx⟩ := expression hc (F:=f) (Y:=y) (Universal.P n i) he
  refine ⟨R,?_,?_⟩
  · simp_rw [←output_eval]
    exact hR
  intro x
  rw [hx,←output_eval]
  congr 1
  funext j
  cases j with
  | none => exact eval_C _
  | some j => rfl

include hc in
theorem jacobian (h : ∀ j, AtInput α ρ (fun p => p.w j) (X j)) (i j : Index n) :
    AtInput α ρ (fun p => WeightedMap.jacobianAt (coordinate (cosh p.η)) p.w i j)
      (WeightedMap.jacobian (coordinate (cosh α)) i j) := by
  let b := direction (finSumFinEquiv j)
  obtain ⟨P,hP,he⟩ := output hc (F:=fun p => p.w + b)
    (Y:=fun k => X k + C (b k)) (fun k => (h k).add (const hc (b k))) i
  obtain ⟨Q,hQ,hf⟩ := output hc (F:=fun p => p.w - b)
    (Y:=fun k => X k - C (b k)) (fun k => (h k).sub (const hc (b k))) i
  have eq : WeightedMap.jacobian (coordinate (cosh α)) i j = (P-Q) * C (1/2:ℂ) := by
    apply MvPolynomial.funext
    intro x
    change WeightedMap.jacobianAt (coordinate (cosh α)) x i j = _
    rw [jac_entry,map_mul,map_sub,he,hf]
    simp only [map_add,map_sub,eval_X,eval_C]
    rfl
  simp_rw [eq,jac_entry]
  exact (hP.sub hQ).mul (const hc _)

include hc in
theorem fixed_det (h : ∀ j, AtInput α ρ (fun p => p.w j) (X j)) (w : Index n → ℂ) :
    AtInput α ρ (fixed α w) (quotientMatrix (cosh α) w).det := by
  apply AtInput.det hc (L:=fun p => (1/2:ℂ) •
    (WeightedMap.jacobianAt (coordinate (cosh p.η)) p.w +
      WeightedMap.jacobianAt (coordinate (cosh α)) w))
  intro i j
  exact (const hc _).mul ((jacobian hc h i j).add (const hc _))

end XXZ.Step65.Det.AtInput

end

/-! Step 60 norm §1. Construct the representation of the homogeneous
source directly from the actual transfer family. At all parameters
with nonvanishing pivots this needs no site deformation. -/
noncomputable section
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
open Complex Matrix MvPolynomial
variable {n : ℕ} {α : ℂ}
    {f g : Line n → ℂ} {M N : ℂ → FcMat n}

theorem AtCenter.add (ha : AtCenter α f M) (hb : AtCenter α g N) :
    AtCenter α (fun p => f p + g p) (fun z => M z + N z) := by
  refine ⟨⟨fun i j => (ha.1.1 i j).add (hb.1.1 i j),?_⟩,
    fun i j => (ha.2 i j).add (hb.2 i j)⟩
  intro p
  rw [add_mulVec,ha.1.2,hb.1.2,add_smul]

theorem AtCenter.const (c : ℂ) :
    AtCenter (n:=n) α (fun _ => c) (fun _ => c • 1) := by
  refine ⟨⟨fun i j => Meromorphic.const _,?_⟩,fun i j => analyticAt_const⟩
  intro p
  rw [smul_mulVec,one_mulVec]

namespace Pivots
variable (h : Pivots n α)

include h in
theorem represent (P : Inputs n) : ∃ M, AtCenter α (fun p => eval p.w P) M := by
  obtain ⟨A,hA⟩ := h.coordinates
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact ⟨_,AtCenter.const _⟩
  | add P Q hp hq =>
    obtain ⟨M,hM⟩ := hp
    obtain ⟨N,hN⟩ := hq
    simp only [map_add]
    exact ⟨_,hM.add hN⟩
  | mul_X P i hp =>
    obtain ⟨M,hM⟩ := hp
    simp only [map_mul,eval_X]
    exact ⟨_,hM.mul (hA i)⟩

def source (P : Inputs n) := (h.represent P).choose

theorem source_action (P : Inputs n) : AtCenter α (fun p => eval p.w P) (h.source P) :=
  (h.represent P).choose_spec

theorem source_const (c : ℂ) : h.source (C c) α = c • 1 := by
  have he := h.source_action (C c)
  simp only [eval_C] at he
  exact he.eq (AtCenter.const c)

def representation : Inputs n →ₐ[ℂ] FcMat n where
  toFun P := h.source P α
  map_zero' := by simpa using h.source_const 0
  map_one' := by simpa using h.source_const 1
  map_add' P Q := by
    have he := h.source_action (P+Q)
    simp only [map_add] at he
    exact he.eq ((h.source_action P).add (h.source_action Q))
  map_mul' P Q := by
    have he := h.source_action (P*Q)
    simp only [map_mul] at he
    exact he.eq ((h.source_action P).mul (h.source_action Q))
  commutes' c := by
    rw [MvPolynomial.algebraMap_eq,Algebra.algebraMap_eq_smul_one]
    exact h.source_const c

theorem scalar (c : ℂ) : h.representation (C c) = c • 1 := h.source_const c

theorem input (j : Index n) :
    AtInput α h.representation.toRingHom (fun p => p.w j) (X j) :=
  ⟨h.source (X j),by simpa using h.source_action (X j),rfl⟩

theorem equation (i : Index n) : h.representation (coordinate (cosh α) i) = 0 := by
  obtain ⟨P,⟨M,hM,hm⟩,he⟩ := AtInput.output (ρ:=h.representation.toRingHom)
    h.scalar (F:=fun p => p.w) (Y:=X) h.input i
  have hP : P = coordinate (cosh α) i := by
    apply MvPolynomial.funext
    intro x
    rw [he,coordinate_eval]
    simp
  have hz (p : Line n) : mapCoeff n (cosh p.η) p.w i = 0 := by
    have hi : (finSumFinEquiv i).val < 2*n := by
      rw [two_mul]; exact (finSumFinEquiv i).isLt
    rw [mapCoeff,p.site_eq,Polynomial.coeff_X_pow,ite_eq_right hi.ne]
  simp_rw [hz] at hM
  change h.representation.toRingHom _ = 0
  rw [←hP,←hm,hM.eq (AtCenter.const 0),zero_smul]

end Pivots
end XXZ.Step65.Det

end
