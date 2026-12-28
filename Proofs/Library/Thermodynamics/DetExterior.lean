import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel

/-! Stacks Project tag 0BWC, the Koszul differentials. An alternating
map is recorded by its components on lists of basis vectors. This
allows all degrees to use the same coefficient module. -/
noncomputable section
namespace XXZ.Step65.Det.Koszul
open Finset
variable {ι M : Type} [AddCommGroup M] [Module ℂ M]

abbrev Form (ι M : Type) := List ι → M

def Alt (f : Form ι M) : Prop :=
  ∀ (p : List ι) i j l, f (p ++ i::j::l) = -f (p ++ j::i::l)

def pre (i : ι) (f : Form ι M) : Form ι M := fun l => f (i::l)

theorem eq_zero {x : M} (h : x = -x) : x = 0 := by
  have ht : (2:ℂ) • x = 0 := by rw [two_smul,eq_neg_iff_add_eq_zero.mp h]
  exact (smul_eq_zero.mp ht).resolve_left two_ne_zero

variable {f g : Form ι M}

theorem Alt.repeat (h : Alt f) (i : ι) (l : List ι) : f (i::i::l) = 0 :=
  eq_zero (h [] i i l)

omit [Module ℂ M] in
theorem Alt.prepend (h : Alt f) (i : ι) : Alt (pre i f) :=
  fun p j k l => h (i::p) j k l

omit [Module ℂ M] in
theorem Alt.sub (h : Alt f) (k : Alt g) : Alt (f-g) := by
  intro p i j l
  simp only [Pi.sub_apply,h p i j l,k p i j l]
  abel

theorem Alt.map (h : Alt f) (A : Module.End ℂ M) : Alt (A ∘ f) := by
  intro p i j l
  simp only [Function.comp_apply,h p i j l,map_neg]

variable [DecidableEq ι]

def eps (i : ι) (f : Form ι M) : Form ι M
  | [] => 0
  | j::l => (if i = j then f l else 0) - eps i (pre j f) l

theorem eps_map (i : ι) (A : Module.End ℂ M) (l : List ι) :
    eps i (A ∘ f) l = A (eps i f l) := by
  induction l generalizing f with
  | nil => simp [eps]
  | cons j l ih =>
    rw [eps,eps,show pre j (A ∘ f) = A ∘ pre j f by rfl,ih,map_sub]
    split <;> simp

omit [Module ℂ M] in
theorem eps_sub (i : ι) (l : List ι) : eps i (f-g) l = eps i f l - eps i g l := by
  induction l generalizing f g with
  | nil => simp [eps]
  | cons j l ih =>
    rw [eps,eps,eps,show pre j (f-g) = pre j f - pre j g by rfl,ih]
    simp only [Pi.sub_apply]
    split <;> abel

omit [Module ℂ M] in
theorem eps_zero (i : ι) : eps i (0 : Form ι M) = 0 := by
  funext l
  simpa only [sub_self,Pi.zero_apply] using (eps_sub (f:=(0:Form ι M)) (g:=0) i l)

omit [Module ℂ M] in
theorem eps_neg (i : ι) : eps i (-f) = -eps i f := by
  funext l
  simpa only [zero_sub,eps_zero,Pi.zero_apply,Pi.neg_apply] using (eps_sub (f:=0) (g:=f) i l)

omit [Module ℂ M] in
theorem Alt.eps (h : Alt f) (a : ι) : Alt (eps a f) := by
  intro p
  induction p generalizing f with
  | nil =>
    intro i j l
    have e : pre j (pre i f) = -(pre i (pre j f)) := funext fun l => h [] i j l
    simp only [List.nil_append,Koszul.eps,e,eps_neg,Pi.neg_apply]
    simp only [pre]
    abel
  | cons k p ih =>
    intro i j l
    simp only [List.cons_append,Koszul.eps,h p i j l,ih (h.prepend k) i j l]
    split <;> abel

variable [Fintype ι] (T : ι → Module.End ℂ M)

def d (f : Form ι M) : Form ι M := fun l => ∑ i, T i (f (i::l))

omit [DecidableEq ι] in
theorem Alt.d (h : Alt f) : Alt (d T f) := by
  intro p i j l
  rw [Koszul.d,Koszul.d,←sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  have e : f (k::(p ++ i::j::l)) = -f (k::(p ++ j::i::l)) := h (k::p) i j l
  rw [e,map_neg]

omit [DecidableEq ι] in
theorem d_sub : d T (f-g) = d T f - d T g := by
  funext l
  simp [d,sum_sub_distrib]

omit [DecidableEq ι] in
theorem d_square (hc : ∀ i j, Commute (T i) (T j)) (h : Alt f) :
    d T (d T f) = 0 := by
  funext l
  apply eq_zero
  simp only [d,map_sum]
  conv_lhs => rw [sum_comm]
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  have e : f (i::j::l) = -f (j::i::l) := h [] i j l
  rw [e,map_neg,map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun (hc j i).eq _)

omit [Module ℂ M] [Fintype ι] in
theorem eps_sum (a : ι) (F : ι → Form ι M) (s : Finset ι) (l : List ι) :
    eps a (∑ i ∈ s, F i) l = ∑ i ∈ s, eps a (F i) l := by
  induction l generalizing F with
  | nil => simp [eps]
  | cons i l ih =>
    have e : pre i (∑ j ∈ s, F j) = ∑ j ∈ s, pre i (F j) := by
      funext l
      simp only [pre,Finset.sum_apply]
    rw [eps,e,ih]
    simp only [eps,sum_sub_distrib,Finset.sum_apply]
    split <;> simp

theorem d_eps (a : ι) :
    d T (eps a f) = T a ∘ f - eps a (d T f) := by
  have he : d T f = ∑ i, T i ∘ pre i f := by
    funext l
    simp only [d,Finset.sum_apply,pre,Function.comp_apply]
  funext l
  rw [Pi.sub_apply,he,eps_sum]
  simp only [d,eps,eps_map,map_sub,sum_sub_distrib,Function.comp_apply]
  simp only [sub_left_inj]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

end XXZ.Step65.Det.Koszul
