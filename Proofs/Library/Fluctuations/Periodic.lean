import XXZ.PhaseFourSiteStripRows
import Mathlib.Analysis.InnerProductSpace.Trace

/-! Proposition B.2 of 117B. We keep the old local action with the scalar
included. Pass.single orders the factors from the last site to the first.
The trace arguments use Mathlib.LinearAlgebra.Trace and
Mathlib.Analysis.InnerProductSpace.Trace (mathlib4 v4.36.0, Apache 2.0). -/
noncomputable section
namespace XXZ.Paper117B.Periodic
open Complex Matrix Finset Filter
open scoped Topology ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Pass Step61.Site.Fusion.Spin.Exchange
open Step61.Site.Fusion.Spin.MetricForm
set_option maxHeartbeats 800000

variable {M N n : ℕ} {η v : ℂ}

/-- The auxiliary spin is M/2. -/
def tau (n M : ℕ) (η v : ℂ) : Matrix (Bits n) (Bits n) ℂ :=
  Matrix.of fun x y => (Pass.single M η v x y).trace

def error (n M : ℕ) (η v : ℂ) : Matrix (Bits n) (Bits n) ℂ :=
  tau n M η (v+η) * tau n M η v - (scalar M η v)^n • 1

theorem tau_preserves (M : ℕ) (η v : ℂ) (x y : Bits n)
    (h : Bethe.numberDown x ≠ Bethe.numberDown y) : tau n M η v x y = 0 := by
  rw [tau,Matrix.of_apply,Matrix.trace]
  apply sum_eq_zero
  intro i _
  change Pass.single M η v x y i i = 0
  rw [← row_up]
  exact row_count η v 1 i i x y (by omega)

theorem tau_product (M N : ℕ) (η v : ℂ) (x y : Bits n) :
    (tau n M η (v+η) * tau n N η v) x y = (combined M N η v x y).trace := by
  rw [Matrix.mul_apply,combined,Matrix.trace_sum]
  apply sum_congr rfl
  intro z _
  simp only [tau,Matrix.of_apply,Matrix.trace,Matrix.diag,Pass.pair,
    Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

def tr (M : ℕ) : EndSpace M →ₗ[ℂ] ℂ := Matrix.traceLinearMap _ ℂ ℂ
abbrev traceless (M : ℕ) := LinearMap.ker (tr M)

def project (M : ℕ) : EndSpace M →ₗ[ℂ] traceless M where
  toFun A := ⟨residue A, residue_trace A⟩
  map_add' A B := by
    apply Subtype.ext
    change residue (A+B) = residue A + residue B
    rw [residue,residue,residue,trace_add,add_div,add_smul]
    abel
  map_smul' c A := by
    apply Subtype.ext
    change residue (c • A) = c • residue A
    rw [residue,residue,trace_smul,smul_eq_mul,mul_div_assoc,smul_sub,smul_smul]

theorem project_eq (X : traceless M) : project M X.val = X := by
  apply Subtype.ext
  have h : X.val.trace = 0 := X.property
  change residue X.val = _
  simp [residue,h]

theorem project_one (M : ℕ) : project M 1 = 0 := by
  apply Subtype.ext
  change residue (1:EndSpace M) = 0
  have hn : (M:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
  simp [residue,trace_one,hn]

def site (M : ℕ) (η v : ℂ) (a b : Bool) : Module.End ℂ (EndSpace M) where
  toFun X := localAction η v X a b
  map_add' X Y := by simpa using localAction_linear η v a b 1 1 X Y
  map_smul' c X := by simpa using localAction_linear η v a b c 0 X X

theorem site_one (M : ℕ) (η v : ℂ) (a b : Bool) :
    site M η v a b 1 = (if a=b then scalar M η v else 0) • (1:EndSpace M) := by
  have h : spinLift (1:EndSpace M) = 1 := by
    ext i j
    simp [spinLift,Matrix.one_apply,Prod.ext_iff]
    split_ifs <;> simp_all
  have e := L_inverse M η (-v-M*η)
  rw [show reflected M η (-v-M*η) = v+η by unfold reflected; ring,
      show S η (-v-M*η) M = -sinh v by rw [S,sub_add_cancel,sinh_neg],
      show -v-M*η-η = -(v + ((M+1:ℕ):ℂ)*η) by push_cast;ring, sinh_neg] at e
  ext i j
  change localAction η v (1:EndSpace M) a b i j = _
  rw [localAction,Matrix.of_apply,h,Matrix.mul_one,Matrix.mul_neg,e]
  simp only [Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Prod.ext_iff,
    Spin.scalar,S]
  split_ifs <;> simp_all
  ring

def word (M : ℕ) (η v : ℂ) : {n : ℕ} → Bits n → Bits n → Module.End ℂ (EndSpace M)
  | 0, _, _ => LinearMap.id
  | n+1, x, y => word M η v (Fin.tail x : Bits n) (Fin.tail y) ∘ₗ site M η v (x 0) (y 0)

theorem word_cons (M : ℕ) (η v : ℂ) (a b : Bool) (x y : Bits n) :
    word M η v (Fin.cons a x : Bits (n+1)) (Fin.cons b y) =
      word M η v x y ∘ₗ site M η v a b := by
  simp [word]

theorem word_one (M : ℕ) (η v : ℂ) (x y : Bits n) :
    word M η v x y 1 = ((scalar M η v)^n * (1:Matrix (Bits n) (Bits n) ℂ) x y) •
      (1:EndSpace M) := by
  induction n with
  | zero => simp [word,Matrix.one_apply,Subsingleton.elim x y]
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    rw [word_cons,LinearMap.comp_apply,site_one,map_smul,ih,smul_smul]
    simp only [Matrix.one_apply,Fin.cons_inj]
    by_cases hab : a=b <;> by_cases hxy : x=y <;> simp [hab,hxy,pow_succ,mul_comm]

def induced (M : ℕ) (η v : ℂ) (x y : Bits n) : Module.End ℂ (traceless M) :=
  project M ∘ₗ word M η v x y ∘ₗ (traceless M).subtype

theorem induced_project (η v : ℂ) (x y : Bits n) (A : EndSpace M) :
    induced M η v x y (project M A) = project M (word M η v x y A) := by
  change project M (word M η v x y (residue A)) = _
  rw [residue,map_sub,map_smul,word_one,map_sub,map_smul,map_smul,project_one,
    smul_zero,smul_zero,sub_zero]

theorem split_trace (M : ℕ) (η v : ℂ) (x y : Bits n) :
    LinearMap.trace ℂ _ (word M η v x y) =
      LinearMap.trace ℂ _ (induced M η v x y) +
      (scalar M η v)^n * (1:Matrix (Bits n) (Bits n) ℂ) x y := by
  let A := word M η v x y
  let f := ((M:ℂ)+1)⁻¹ • tr M
  have he : A = ((A ∘ₗ (traceless M).subtype) ∘ₗ project M) + f.smulRight (A 1) := by
    apply LinearMap.ext
    intro X
    change A X = A (residue X) + (((M:ℂ)+1)⁻¹ * X.trace) • A 1
    rw [residue,map_sub,map_smul,div_eq_inv_mul,sub_add_cancel]
  have hn : (M:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
  change LinearMap.trace ℂ _ A = _
  rw [he,map_add,LinearMap.trace_comp_comm',LinearMap.trace_smulRight]
  apply congrArg (_ + ·)
  change ((M:ℂ)+1)⁻¹ * (word M η v x y 1).trace = _
  rw [word_one,trace_smul,trace_one,Fintype.card_fin,Nat.cast_add,Nat.cast_one,smul_eq_mul,
    mul_comm _ ((M:ℂ)+1),inv_mul_cancel_left₀ hn]



theorem combined_pack (hp : Regular M η) (v : ℂ) (x y : Bits n) (A : EndSpace M) :
    combined M M η v x y *ᵥ pack M η A = pack M η (word M η v x y A) := by
  induction n generalizing A with
  | zero => rw [combined_zero,Matrix.one_mulVec,word,LinearMap.id_apply]
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    rw [combined_step,dual_action hp,ih,word_cons]
    rfl

theorem trace_of_intertwiner {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {A : Module.End ℂ X} {B : Module.End ℂ Y}
    (f : X →ₗ[ℂ] Y) (hf : Function.Bijective f) (h : ∀ u, B (f u) = f (A u)) :
    LinearMap.trace ℂ Y B = LinearMap.trace ℂ X A := by
  let e := LinearEquiv.ofBijective f hf
  have he : B = e.conj A := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearEquiv.coe_coe,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact h x
  rw [he,LinearMap.trace_conj']

theorem error_trace (hp : Regular M η) (v : ℂ) (x y : Bits n) :
    error n M η v x y = LinearMap.trace ℂ _ (induced M η v x y) := by
  rw [error,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,tau_product,
    ← Matrix.trace_toLin'_eq]
  have ht : LinearMap.trace ℂ _ (combined M M η v x y).toLin' =
      LinearMap.trace ℂ _ (word M η v x y) :=
    trace_of_intertwiner (pack M η) (pack_bijective hp) (combined_pack hp v x y)
  rw [ht,split_trace,add_sub_cancel_right]

def quotient (M : ℕ) (η : ℂ) : traceless M →ₗ[ℂ] After M :=
  quotientMap M η ∘ₗ (traceless M).subtype

theorem quotient_bijective (hp : Regular M η) : Function.Bijective (quotient M η) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro X h
    obtain ⟨b,hb⟩ := (quotientMap_kernel hp X.val).mp h
    rw [← project_eq X,hb,map_smul,project_one,smul_zero]
  · intro u
    obtain ⟨X,rfl⟩ := quotientMap_surjective hp u
    exact ⟨project M X,residue_quotient hp X⟩

theorem combined_quotient (hp : Regular (M+1) η) (hs : S η v (M+1) ≠ 0)
    (x y : Bits n) (A : EndSpace (M+1)) :
    combined M (M+2) η v x y *ᵥ quotientMap (M+1) η A =
      quotientMap (M+1) η (word (M+1) η v x y A) := by
  induction n generalizing A with
  | zero => rw [combined_zero,Matrix.one_mulVec,word,LinearMap.id_apply]
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    have hi : coupled M (M+2) η v (quotientMap (M+1) η A) a b =
        quotientMap (M+1) η (localAction η v A a b) := by
      rw [quotientMap,LinearMap.comp_apply,LinearMap.comp_apply,←dual_action hp,
        projection_coupled M η v _ a b hs]
    rw [combined_step,hi,ih,word_cons]
    rfl

theorem fusion_regular (n : ℕ) (hp : Regular (M+1) η) (hs : S η v (M+1) ≠ 0) :
    error n (M+1) η v = tau n M η (v+η) * tau n (M+2) η v := by
  ext x y
  rw [error_trace hp,tau_product,← Matrix.trace_toLin'_eq]
  symm
  refine trace_of_intertwiner (quotient _ _) (quotient_bijective hp) ?_
  intro X
  change combined M (M+2) η v x y *ᵥ quotientMap (M+1) η X.val =
    quotientMap (M+1) η (residue (word (M+1) η v x y X.val))
  rw [residue_quotient hp,combined_quotient hp hs]

theorem single_cont (M : ℕ) {α u : ℝ → ℂ} (hα : Continuous α) (hu : Continuous u)
    (x y : Bits n) (i j : Fin (M+1)) :
    Continuous (fun t => Pass.single M (α t) (u t) x y i j) := by
  induction n generalizing i j with
  | zero => simp only [Pass.single,List.ofFn_zero,List.reverse_nil,List.prod_nil]; exact continuous_const
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    simp only [single_cons,Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ => (ih x y i k).mul (L_continuous hα hu (k,a) (j,b))

theorem tau_cont (M : ℕ) {α u : ℝ → ℂ} (hα : Continuous α) (hu : Continuous u)
    (x y : Bits n) : Continuous (fun t => tau n M (α t) (u t) x y) := by
  simp only [tau,Matrix.of_apply,Matrix.trace,Matrix.diag]
  exact continuous_finsetSum _ fun k _ => single_cont _ hα hu x y k k

theorem pair_cont (M N : ℕ) {α : ℝ → ℂ} (hα : Continuous α) (v : ℂ)
    (x y : Bits n) : Continuous
      (fun t => (tau n M (α t) (v+α t) * tau n N (α t) v) x y) := by
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ =>
    (tau_cont _ hα (continuous_const.add hα) x k).mul (tau_cont _ hα continuous_const k y)

theorem away (x r : ℝ) (hr : 0 < r) : ∀ᶠ t : ℝ in 𝓝[>] 0, x + r*t ≠ 0 := by
  by_cases h : x=0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ne_of_gt (by rw [h,zero_add]; exact mul_pos hr ht)
  have ha : Continuous (fun t : ℝ => x+r*t) := by fun_prop
  exact (ha.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).eventually
    (isOpen_ne.mem_nhds (by simpa using h))

theorem error_cont (M : ℕ) {α : ℝ → ℂ} (hα : Continuous α) (v : ℂ)
    (x y : Bits n) : Continuous (fun t => error n M (α t) v x y) := by
  simp only [error,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have hc : Continuous (fun t => Spin.scalar M (α t) v) :=
    (continuous_sinh.comp (continuous_const.add (continuous_const.mul hα))).mul continuous_const
  exact (pair_cont M M hα v x y).sub ((hc.pow n).mul continuous_const)

/-- Both expressions for the periodic error agree for all parameters.
In particular the argument also applies when [M+2] vanishes. -/
theorem fusion (n M : ℕ) (η v : ℂ) :
    error n (M+1) η v = tau n M η (v+η) * tau n (M+2) η v := by
  let α (t : ℝ) := η+(t:ℂ)
  have hα : Continuous α := by unfold α;fun_prop
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, Regular (M+1) (α t) ∧ S (α t) v (M+1) ≠ 0 := by
    filter_upwards [away η.re 1 one_pos,away (v.re+(M+1:ℝ)*η.re) ((M:ℝ)+1) (by positivity)]
      with t ha hb
    constructor
    · intro j hj _
      apply sinh_off
      simp only [α,mul_re,natCast_re,natCast_im,zero_mul,sub_zero,add_re,ofReal_re]
      exact mul_ne_zero (by positivity) (by simpa using ha)
    · apply sinh_off
      simp only [α,add_re,ofReal_re,mul_re,natCast_re,natCast_im,zero_mul,sub_zero,
        Nat.cast_add,Nat.cast_one,one_re,one_im,add_im,add_zero]
      convert hb using 1
      ring
  ext x y
  have he := error_cont (M+1) hα v x y
  have e := tendsto_nhds_unique_of_eventuallyEq
    (he.continuousWithinAt (s:=Set.Ioi 0) (x:=0))
    ((pair_cont M (M+2) hα v x y).continuousWithinAt (s:=Set.Ioi 0) (x:=0))
    (hr.mono fun t ht => congrArg (fun A => A x y) (fusion_regular n ht.1 ht.2))
  simpa [α] using e



open scoped Matrix.Norms.Operator in
theorem word_cont (M : ℕ) {α : ℝ → ℂ} (hα : Continuous α) (v : ℂ)
    (x y : Bits n) {A : ℝ → EndSpace M} (hA : Continuous A) :
    Continuous (fun t => word M (α t) v x y (A t)) := by
  induction n generalizing A with
  | zero => simpa only [word,LinearMap.id_apply] using hA
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    simp only [word_cons,LinearMap.comp_apply]
    have hs : Continuous (fun t => localAction (α t) v (A t) a b) := by
      have he := (localAction_continuous M hα (continuous_const (y:=v)) a b).comp
        (continuous_id.prodMk hA)
      exact he
    exact ih x y hs

open scoped Matrix.Norms.Operator in
theorem induced_trace_cont (M : ℕ) {α : ℝ → ℂ} (hα : Continuous α) (v : ℂ)
    (x y : Bits n) :
    Continuous (fun t => LinearMap.trace ℂ _ (induced M (α t) v x y)) := by
  let b := Module.finBasis ℂ (traceless M)
  simp only [LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace,Matrix.diag,LinearMap.toMatrix_apply]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((b.coord i ∘ₗ project M).continuous_of_finiteDimensional).comp
    (word_cont M hα v x y (continuous_const (y:=(b i).val)))

/-- The trace on traceless matrices still gives the error when the
projection onto the next pair of auxiliary spaces drops rank. -/
theorem error_entry (M : ℕ) (η v : ℂ) (x y : Bits n) :
    error n M η v x y = LinearMap.trace ℂ _ (induced M η v x y) := by
  let α (t : ℝ) := η+(t:ℂ)
  have hα : Continuous α := by unfold α;fun_prop
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, Regular M (α t) := by
    filter_upwards [away η.re 1 one_pos] with t ha j hj _
    apply sinh_off
    simp only [α,mul_re,natCast_re,natCast_im,zero_mul,sub_zero,add_re,ofReal_re]
    exact mul_ne_zero (by positivity) (by simpa using ha)
  have e := tendsto_nhds_unique_of_eventuallyEq
    ((error_cont M hα v x y).continuousWithinAt (s:=Set.Ioi 0) (x:=0))
    ((induced_trace_cont M hα v x y).continuousWithinAt (s:=Set.Ioi 0) (x:=0))
    (hr.mono fun t ht => error_trace ht v x y)
  simpa [α] using e

theorem dimension (M : ℕ) :
    (Module.finrank ℂ (traceless M):ℝ) = ((M:ℝ)+1)^2-1 := by
  have ht : tr M ≠ 0 := by
    intro h
    have hh := LinearMap.congr_fun h 1
    change (1:EndSpace M).trace = 0 at hh
    rw [trace_one,Fintype.card_fin] at hh
    exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)) hh
  have hh : Module.finrank ℂ (traceless M) + 1 = (M+1)^2 := by
    simpa [EndSpace,Module.finrank_matrix,sq] using Module.Dual.finrank_ker_add_one_of_ne_zero ht
  apply eq_sub_of_add_eq
  exact_mod_cast hh

theorem paths_sum (η v : ℂ) (Q : EndSpace M → ℝ) (n : ℕ) (X : traceless M) :
    (∑ x : Bits n, ∑ y : Bits n, Q (induced M η v x y X).val) = paths η v Q n X.val := by
  induction n generalizing X with
  | zero =>
    have he (x y : Bits 0) : induced M η v x y X = X := by
      rw [induced,LinearMap.comp_apply,LinearMap.comp_apply,word,LinearMap.id_apply]
      exact project_eq X
    simp [he,paths]
  | succ n ih =>
    rw [←Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),Fintype.sum_prod_type,
      paths,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    have he (x : Bits n) :
        (∑ y : Bits (n+1), Q (induced M η v (Fin.cons a x) y X).val) =
        ∑ b : Bool, ∑ y : Bits n,
          Q (induced M η v x y (project M (localAction η v X.val a b))).val := by
      rw [←Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply,induced_project]
      refine sum_congr rfl fun b _ => sum_congr rfl fun y _ => ?_
      rw [induced,word_cons]
      rfl
    simp only [Fin.consEquiv_apply,he]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun b _ => ih (project M (localAction η v X.val a b))

variable {ρ : ℕ → ℝ} {R : PairMatrix M M}

def H (ρ : ℕ → ℝ) (R : PairMatrix M M) (X Y : EndSpace M) :=
  pairing R (auxAdj ρ X) Y / (((M:ℝ)+1:ℝ):ℂ)

theorem H_add (ρ : ℕ → ℝ) (R : PairMatrix M M) (X Y Z : EndSpace M) :
    H ρ R (X+Y) Z = H ρ R X Z + H ρ R Y Z ∧
    H ρ R Z (X+Y) = H ρ R Z X + H ρ R Z Y := by
  have ha : auxA M (X+Y) = auxA M X + auxA M Y := by
    ext i j; by_cases h : i.2 = j.2 <;> simp [auxA,h]
  have hb : auxB M (auxAdj ρ (X+Y)) = auxB M (auxAdj ρ X) + auxB M (auxAdj ρ Y) := by
    ext i j; by_cases h : i.1 = j.1 <;> simp [auxB,auxAdj,adj,h,mul_add]
  simp only [H,pairing,ha,hb,Matrix.add_mul,Matrix.mul_add,trace_add,add_div,and_self]

theorem H_smul (ρ : ℕ → ℝ) (R : PairMatrix M M) (X Y : EndSpace M) (c : ℂ) :
    H ρ R (c • X) Y = conj c * H ρ R X Y ∧ H ρ R Y (c • X) = c * H ρ R Y X := by
  simp only [H,pairing,auxAdj,adj_smul,auxA_scalar,auxB_scalar,smul_mul_assoc,
    mul_smul_comm,trace_smul,smul_eq_mul,mul_div_assoc,and_self]

/-- The Hermitian part restricted to the trace-zero subspace. -/
def G (ρ : ℕ → ℝ) (R : PairMatrix M M) (X Y : traceless M) :=
  (H ρ R X.val Y.val + conj (H ρ R Y.val X.val)) / 2

theorem G_diag (ρ : ℕ → ℝ) (R : PairMatrix M M) (X : traceless M) :
    (G ρ R X X).re = form ρ R X.val := by
  rw [G,← Complex.ofReal_ofNat,Complex.div_ofReal_re,add_re,conj_re,add_self_div_two,H,div_ofReal_re,form]

@[instance_reducible] def core (hp : ∀ X : EndSpace M, X ≠ 0 → 0 < form ρ R X) :
    InnerProductSpace.Core ℂ (traceless M) where
  inner := G ρ R
  conj_inner_symm X Y := by simp [G,add_comm,map_ofNat]
  re_inner_nonneg X := by
    change 0 ≤ (G ρ R X X).re
    rw [G_diag]
    by_cases e : X.val=0
    · rw [e]
      have hf := form_smul ρ R 0 0
      simp at hf
      exact hf.ge
    exact (hp X.val e).le
  add_left X Y Z := by
    simp only [G,Submodule.coe_add,(H_add ρ R X.val Y.val Z.val).1,
      (H_add ρ R X.val Y.val Z.val).2,map_add]
    ring
  smul_left X Y c := by
    simp only [G,Submodule.coe_smul,(H_smul ρ R X.val Y.val c).1,
      (H_smul ρ R X.val Y.val c).2,map_mul]
    ring
  definite X h := by
    by_contra hn
    have hh := hp X.val (by intro e; exact hn (Subtype.ext e))
    rw [← G_diag ρ R X,h,zero_re] at hh
    exact lt_irrefl _ hh

section Trace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {ι : Type} [Fintype ι]

omit [FiniteDimensional ℂ V] in
theorem trace_sq (A : Module.End ℂ V) (b : OrthonormalBasis ι ℂ V) :
    ‖LinearMap.trace ℂ _ A‖^2 ≤ (Fintype.card ι:ℝ) * ∑ i, ‖A (b i)‖^2 := by
  rw [LinearMap.trace_eq_sum_inner A b]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  have hc : (∑ _ : ι, (1:ℝ)) = Fintype.card ι := by simp
  rw [← hc]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => zero_le_one)
    (fun _ _ => sq_nonneg _) ?_
  intro i _
  rw [one_mul]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa [b.norm_eq_one] using norm_inner_le_norm (𝕜:=ℂ) (b i) (A (b i))

theorem trace_sum_sq (A : ι → ι → Module.End ℂ V) (C : ℝ)
    (h : ∀ X : V, ∑ i, ∑ j, ‖A i j X‖^2 ≤ C*‖X‖^2) :
    (∑ i, ∑ j, ‖LinearMap.trace ℂ _ (A i j)‖^2) ≤ (Module.finrank ℂ V:ℝ)^2 * C := by
  let b := stdOrthonormalBasis ℂ V
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => trace_sq (A i j) b).trans ?_
  simp only [← Finset.mul_sum,Fintype.card_fin]
  have hx : (∑ i, ∑ j, ∑ k, ‖A i j (b k)‖^2) = ∑ k, ∑ i, ∑ j, ‖A i j (b k)‖^2 := by
    rw [Finset.sum_comm (f:=fun k i => ∑ j, ‖A i j (b k)‖^2)]
    exact sum_congr rfl fun i _ => Finset.sum_comm
  rw [hx,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum fun k _ => h (b k)).trans_eq ?_
  simp [b.norm_eq_one]

end Trace

/-- The factor in the path sum is 2 times the squared modulus of c.
The two powers of the dimension arise from Cauchy--Schwarz and from
summing the bound over an orthonormal basis. -/
theorem bound_of_block {r : ℝ} (hm : 0 < M)
    (h : Conservation η v (form ρ R)) (hp : ∀ X : EndSpace M, X ≠ 0 → 0 < form ρ R X)
    (hr : 0 ≤ r) (hb : ∀ X : EndSpace M, X.trace=0 → paths η v (form ρ R) (3*M) X ≤
      r * (factor M η v ^ (3*M) * form ρ R X)) (n : ℕ) :
    square (error n M η v) / 2^n ≤
      (((M:ℝ)+1)^2-1)^2 * ‖Spin.scalar M η v‖^(2*n) * r^(n/(3*M)) := by
  let : InnerProductSpace.Core ℂ (traceless M) := core hp
  let : NormedAddCommGroup (traceless M) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℂ)
  let : InnerProductSpace ℂ (traceless M) := InnerProductSpace.ofCore _
  have hn (X : traceless M) : ‖X‖^2 = form ρ R X.val := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
    exact G_diag ρ R X
  have hl : ∀ X : traceless M, (∑ x : Bits n, ∑ y : Bits n, ‖induced M η v x y X‖^2) ≤
      r^(n/(3*M)) * factor M η v ^ n * ‖X‖^2 := by
    intro X
    simp only [hn,paths_sum]
    exact h.blocks hm hr hb n X.val X.property
  have hh := trace_sum_sq (fun x y : Bits n => induced M η v x y) _ hl
  rw [dimension] at hh
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)]
  simp only [square,error_entry]
  refine hh.trans_eq ?_
  rw [factor,mul_pow,pow_mul]
  ring

open Step33 in
theorem half_filled {B : ℝ} {A : Matrix (Bits (2*n)) (Bits (2*n)) ℂ}
    (h : square A / 2^(2*n) ≤ B) :
    square (Pass.restrict n A) / dimR n ≤ (2^(2*n) / dimR n) * B := by
  have hD : 0 < dimR n := by
    unfold dimR
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 2*n)
  have hs : square (Pass.restrict n A) ≤ square A := by
    refine (sector_sum (sector_embedding n) (fun x => ∑ j : Word n, ‖A x (Bethe.sectorBits j)‖^2)
      (fun _ => sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
    exact sum_le_sum fun i _ => sector_sum (sector_embedding n) (fun j => ‖A i j‖^2)
      (fun _ => sq_nonneg _)
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hD,mul_comm _ B]
  exact hs.trans ((div_le_iff₀ (by positivity : (0:ℝ) < 2^(2*n))).mp h)

theorem error_preserves (M : ℕ) (η v : ℂ) (x y : Bits n)
    (h : Bethe.numberDown x ≠ Bethe.numberDown y) : error n M η v x y = 0 := by
  have hxy : x ≠ y := by rintro rfl;exact h rfl
  rw [error,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,ite_eq_right hxy,
    smul_zero,sub_zero,Matrix.mul_apply]
  refine sum_eq_zero fun z _ => ?_
  by_cases he : Bethe.numberDown z = Bethe.numberDown y
  · rw [tau_preserves _ _ _ _ _ (by rwa [he]),zero_mul]
  rw [tau_preserves M η v z y he,mul_zero]

open Line
variable {b : Bool} {a t x : ℝ}

/-- The older strip theorem gives a single contraction factor for all
lengths under its trigonometric assumptions and away from the axis. -/
theorem contraction (hm : 0 < M) (ha : Valid M b a t) (hx : x ≠ 0) :
    ∃ loss : ℝ, 0 < loss ∧ loss < 1 ∧ ∀ n : ℕ,
      square (error n M (anisotropy a) (point M b a x t)) / 2^n ≤
        (((M:ℝ)+1)^2-1)^2 * ‖Spin.scalar M (anisotropy a) (point M b a x t)‖^(2*n) *
          (1-loss)^(n/(3*M)) := by
  have hs := Line.strip continuous_const continuous_const continuous_const
    (fun _ : Unit => ha) (fun _ => hx)
  have hc : Conservation (anisotropy a) (point M b a x t) (Line.value M b a x t) :=
    hs.identity ()
  have hp (X : EndSpace M) (hX : X ≠ 0) : 0 < Line.value M b a x t X :=
    hc.positive (hs.regular ()) (hs.pure ()) (hs.first_ne ()) (Line.nonnegative ha hx) hX
  obtain ⟨r,hr,hr',hb⟩ := Line.contraction continuous_const continuous_const continuous_const
    (fun _ : Unit => ha) (fun _ => hx) ()
  refine ⟨(1-r)/2,by linarith,by linarith,fun n => ?_⟩
  refine bound_of_block (ρ:=Line.density M b a) (R:=Exchange.matrix M M (anisotropy a)
    (point M b a x t - point M b a x (-t))) hm hc hp (by linarith) ?_ n
  intro X hX
  refine (hb.self_of_nhds X hX).trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
  have hf := factor_pos M (hs.pure ()) (hs.first_ne ())
  exact mul_nonneg (pow_nonneg hf.le _) (Line.nonnegative ha hx X)

end XXZ.Paper117B.Periodic
end

