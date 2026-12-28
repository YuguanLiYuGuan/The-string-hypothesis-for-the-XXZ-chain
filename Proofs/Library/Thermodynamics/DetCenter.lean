import XXZ.PhaseFourDetReal
import XXZ.BetheJointEigenvalue

/-! Step 65 §1, at a possibly non-reduced fibre. Real-axis formulas
determine the values of every analytic matrix representative at α.
A joint eigenvector can be taken inside the kernel of any singular
member. No frame or analytic eigenbranch at α is required. -/
noncomputable section
open Polynomial Complex Filter Matrix Finset
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison Arithmetic.Axis

def AtCenter {n : ℕ} (α : ℂ) (f : Line n → ℂ) (M : ℂ → FcMat n) :=
  RealAction f M ∧ Entry M α

def EvalAt {n : ℕ} (α : ℂ) (v : Word n → ℂ) (f : Line n → ℂ) (a : ℂ) :=
  ∃ M, AtCenter α f M ∧ M α *ᵥ v = a • v

variable {n : ℕ} {α : ℂ} {v : Word n → ℂ} {f g : Line n → ℂ} {a b : ℂ}
  {M N : ℂ → FcMat n}

namespace AtCenter

theorem eq (h : AtCenter α f M) (k : AtCenter α f N) : M α = N α := by
  ext i j
  have e : (fun z => M z i j) =ᶠ[𝓝[≠] α] (fun z => N z i j) :=
    (h.1.unique k.1 α).mono fun z hz => congrArg (fun A : FcMat n => A i j) hz
  exact tendsto_nhds_unique ((h.2 i j).continuousAt.continuousWithinAt.congr' e)
    (k.2 i j).continuousAt.continuousWithinAt

theorem mul (h : AtCenter α f M) (k : AtCenter α g N) :
    AtCenter α (fun p => f p * g p) (fun z => M z * N z) := by
  refine ⟨⟨?_,?_⟩,h.2.mul k.2⟩
  · intro i j x
    simp only [Matrix.mul_apply]
    exact MeromorphicAt.fun_sum (fun l _ => ((h.1.1 i l).mul (k.1.1 l j)) x)
  intro p
  rw [←mulVec_mulVec,k.1.2,mulVec_smul,h.1.2,smul_smul,mul_comm]

theorem commute (h : AtCenter α f M) (k : AtCenter α g N) : Commute (M α) (N α) := by
  have z := k.mul h
  simp_rw [mul_comm (g _) (f _)] at z
  exact (h.mul k).eq z

theorem kernel (h : AtCenter α f M) (he : (M α).det = 0)
    {ι : Type} [Fintype ι] {A : ι → ℂ → FcMat n} {F : ι → Line n → ℂ}
    (k : ∀ i, AtCenter α (F i) (A i)) :
    ∃ (v : Word n → ℂ) (a : ι → ℂ), v ≠ 0 ∧ M α *ᵥ v = 0 ∧
      ∀ i, EvalAt α v (F i) (a i) := by
  classical
  let e := (Fintype.equivFin ι).symm
  let B (i : Fin (Fintype.card ι)) := Matrix.toLin' (A (e i) α)
  let p := LinearMap.ker (Matrix.toLin' (M α))
  have hp : p ≠ ⊥ := by
    obtain ⟨w,hw,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    have hm : w ∈ p := LinearMap.mem_ker.mpr h0
    exact fun e => hw (by simpa [e] using hm)
  have hc (i j) : Commute (B i) (B j) := by
    apply LinearMap.ext
    intro w
    change A (e i) α *ᵥ (A (e j) α *ᵥ w) = A (e j) α *ᵥ (A (e i) α *ᵥ w)
    rw [mulVec_mulVec,mulVec_mulVec,((k (e i)).commute (k (e j))).eq]
  have ht (i) : Set.MapsTo (B i) p p := by
    intro w hw
    change M α *ᵥ w = 0 at hw
    change M α *ᵥ (A (e i) α *ᵥ w) = 0
    rw [mulVec_mulVec,(h.commute (k (e i))).eq,←mulVec_mulVec,hw,mulVec_zero]
  obtain ⟨χ,v,hv,h0,hχ⟩ := Bethe.exists_joint_eigenvector_in _ B hc p hp ht
  refine ⟨v,χ ∘ e.symm,h0,hv,fun i => ⟨A i,k i,?_⟩⟩
  have hx : A (e (e.symm i)) α *ᵥ v = χ (e.symm i) • v := hχ (e.symm i)
  simpa only [e.apply_symm_apply,Function.comp_apply] using hx

end AtCenter

namespace EvalAt

theorem scalar (v : Word n → ℂ) {a : ℂ → ℂ} (h : Meromorphic a) (ha : AnalyticAt ℂ a α) :
    EvalAt α v (fun p => a p.η) (a α) := by
  refine ⟨fun z => a z • 1,⟨⟨fun i j => h.mul (Meromorphic.const _),?_⟩,
    fun i j => ha.mul analyticAt_const⟩,?_⟩
  · intro p; rw [smul_mulVec,one_mulVec]
  rw [smul_mulVec,one_mulVec]

theorem const (c : ℂ) : EvalAt α v (fun _ => c) c := scalar v (Meromorphic.const c) analyticAt_const

theorem add (ha : EvalAt α v f a) (hb : EvalAt α v g b) :
    EvalAt α v (fun p => f p + g p) (a+b) := by
  obtain ⟨M,⟨hm,he⟩,ha⟩ := ha
  obtain ⟨N,⟨hn,hg⟩,hb⟩ := hb
  refine ⟨fun z => M z+N z,⟨⟨fun i j => (hm.1 i j).add (hn.1 i j),?_⟩,
    fun i j => (he i j).add (hg i j)⟩,?_⟩
  · intro p;rw [add_mulVec,hm.2,hn.2,add_smul]
  rw [add_mulVec,ha,hb,add_smul]

theorem sub (ha : EvalAt α v f a) (hb : EvalAt α v g b) :
    EvalAt α v (fun p => f p - g p) (a-b) := by
  obtain ⟨M,⟨hm,he⟩,ha⟩ := ha
  obtain ⟨N,⟨hn,hg⟩,hb⟩ := hb
  refine ⟨fun z => M z-N z,⟨⟨fun i j => (hm.1 i j).sub (hn.1 i j),?_⟩,
    fun i j => (he i j).sub (hg i j)⟩,?_⟩
  · intro p;rw [sub_mulVec,hm.2,hn.2,sub_smul]
  rw [sub_mulVec,ha,hb,sub_smul]

theorem mul (ha : EvalAt α v f a) (hb : EvalAt α v g b) :
    EvalAt α v (fun p => f p * g p) (a*b) := by
  obtain ⟨M,hM,ha⟩ := ha
  obtain ⟨N,hN,hb⟩ := hb
  refine ⟨_,hM.mul hN,?_⟩
  rw [←mulVec_mulVec,hb,mulVec_smul,ha,smul_smul,mul_comm]

theorem sum {ι : Type} (s : Finset ι) {F : ι → Line n → ℂ} {A : ι → ℂ}
    (h : ∀ i ∈ s, EvalAt α v (F i) (A i)) :
    EvalAt α v (fun p => ∑ i ∈ s, F i p) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (v:=v) (α:=α) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod {ι : Type} (s : Finset ι) {F : ι → Line n → ℂ} {A : ι → ℂ}
    (h : ∀ i ∈ s, EvalAt α v (F i) (A i)) :
    EvalAt α v (fun p => ∏ i ∈ s, F i p) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (v:=v) (α:=α) 1)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem det {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : Line n → Matrix ι ι ℂ} {K : Matrix ι ι ℂ}
    (h : ∀ i j, EvalAt α v (fun p => L p i j) (K i j)) :
    EvalAt α v (fun p => (L p).det) K.det := by
  simp only [Matrix.det_apply']
  exact sum _ (fun σ _ => (const _).mul (prod _ (fun i _ => h (σ i) i)))

theorem eq (ha : EvalAt α v f a) (hb : EvalAt α v f b) (hv : v ≠ 0) : a = b := by
  obtain ⟨M,hm,h⟩ := ha
  obtain ⟨N,hn,k⟩ := hb
  rw [hm.eq hn,k] at h
  exact smul_left_injective ℂ hv h.symm

end EvalAt
end XXZ.Step65.Det
