import XXZ.BetheTransferCommute
import XXZ.Step37Symmetry

/-! The folded row and spatial reflection, from BetheCrossingLocalWeights,
BetheCrossingRowEntries and PhysicalTransferReflection of the previous project.
We take zero shifts in the sector transfer already used for FC1. -/

noncomputable section
open Complex Function Finset

namespace XXZ.Bethe.Crossing

abbrev Pair := Bool × Bool

def weight (η u : ℂ) (s x r p : Bool) : ℂ :=
  (if s=r ∧ x=p then if s=x then sinh (u+η)/sinh η else sinh u/sinh η else 0) +
  (if s≠x ∧ s=p ∧ x=r then 1 else 0)

def foldedWeight (η u d : ℂ) (x y : Bool) (a b : Pair) : ℂ :=
  ∑ p : Bool, weight η (u-d) a.1 x b.1 p * weight η (u+d) b.2 p a.2 y

section Sites
variable {I : Type*} [DecidableEq I]

def cut (j : I) (p : Bool) (w : SpinAmplitudes I) : SpinAmplitudes I :=
  fun x => w (update x j p)

private def top (r : Bool) (v : SpinAmplitudes (Option I)) : SpinAmplitudes I :=
  fun x => v (addAux r x)

private theorem swap_addAux (j : I) (s : Bool) (x : I → Bool) :
    addAux s x ∘ Equiv.swap none (some j) = addAux (x j) (update x j s) := by
  funext k
  cases k with
  | none => simp [addAux]
  | some k =>
    by_cases h : k=j
    · subst k; simp [addAux]
    · simp [addAux,Equiv.swap_apply_of_ne_of_ne,h]

private theorem local_out (j : I) (η u : ℂ) (w : SpinAmplitudes (Option I)) (s : Bool)
    (x : I → Bool) :
    localR none (some j) η u w (addAux s x) =
      ∑ r : Bool, ∑ p : Bool, weight η u s (x j) r p *
          w (addAux r (update x j p)) := by
  have same : update x j (x j) = x := update_eq_self j x
  cases s <;> cases e : x j <;>
    simp [weight,localR,swapSpin,swap_addAux,show addAux false x none=false from rfl,
      show addAux true x none=true from rfl,show addAux true x (some j)=x j from rfl,
      show addAux false x (some j)=x j from rfl,e,e ▸ same, add_comm]

private theorem update_swap {α : Type*} [DecidableEq α] (y : α → Bool)
    {k a b : α} (ka : k≠a) (kb : k≠b) (p : Bool) :
    update y k p ∘ Equiv.swap a b = update (y ∘ Equiv.swap a b) k p := by
  funext t
  by_cases e : t=k
  · subst t
    change update y k p (Equiv.swap a b k) = update (y ∘ Equiv.swap a b) k p k
    rw [show (Equiv.swap a b) k=k from Equiv.swap_apply_of_ne_of_ne ka kb,
      Function.update_self,Function.update_self]
  · have sk : Equiv.swap a b k=k := Equiv.swap_apply_of_ne_of_ne ka kb
    have st : Equiv.swap a b t≠k := fun h => e ((Equiv.swap a b).injective (h.trans sk.symm))
    simp [comp_def,e,st]

private theorem cut_local {α : Type*} [DecidableEq α] {j a b : α} (ja : j≠a) (jb : j≠b)
    (p : Bool) (η u : ℂ) (w : SpinAmplitudes α) :
    cut j p (localR a b η u w) = localR a b η u (cut j p w) := by
  funext y
  simp [cut,localR,swapSpin,update_swap y ja jb p,ja.symm,jb.symm]

private theorem cut_row {α : Type*} [DecidableEq α] {j a : α} (ja : j≠a)
    (sites : List α) (js : j ∉ sites) (p : Bool) (η u : ℂ) (δ : α → ℂ)
    (w : SpinAmplitudes α) :
    cut j p (inhomogeneousSpinRow a η δ sites u w) =
    inhomogeneousSpinRow a η δ sites u (cut j p w) := by
  induction sites generalizing w with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨jb,jbs⟩ : j≠b ∧ j ∉ bs := by simpa using js
    simp only [inhomogeneousSpinRow,cut_local ja jb,ih jbs]

private theorem addAux_update (r : Bool) (x : I → Bool) (j : I) (p : Bool) :
    addAux r (update x j p)=update (addAux r x) (some j) p := by
  funext k
  cases k with
  | none => simp [addAux]
  | some k =>
    by_cases e : k=j
    · subst k; simp [addAux]
    · simp [addAux,e]

private theorem cut_entry (η : ℂ) (δ : I → ℂ) (bs : List I) {j : I} (jb : j ∉ bs)
    (p s t : Bool) (u : ℂ) (w : SpinAmplitudes I) :
    cut j p (rowEntry η δ bs u s t w) = rowEntry η δ bs u s t (cut j p w) := by
  have inner : cut (some j) p (auxKet t w) = auxKet t (cut j p w) := by
    funext y
    have e : update y (some j) p ∘ some = update (y ∘ some) j p := by
      funext z
      by_cases h : z=j
      · subst z; simp [Function.comp_def]
      · simp [Function.comp_def,h]
    simp [cut,auxKet,e]
  funext x
  simp only [cut,rowEntry_apply,addAux_update]
  have e := congrFun (cut_row (j:=some j) (a:=none) (by simp) (bs.map some) (by simpa using jb)
    p η u (Option.elim' 0 δ) (auxKet t w)) (addAux s x)
  simpa only [cut,inner] using e

private theorem row_slices (η : ℂ) (δ : I → ℂ) (bs : List I) (u : ℂ)
    (v : SpinAmplitudes (Option I)) (r : Bool) (x : I → Bool) :
    inhomogeneousSpinRow none η (Option.elim' 0 δ) (bs.map some) u v (addAux r x) =
      ∑ t : Bool, rowEntry η δ bs u r t (top t v) x := by
  have split : v = auxKet false (top false v) + auxKet true (top true v) := by
    funext z
    have zz : addAux (z none) (z ∘ some)=z := by funext i; cases i <;> rfl
    cases e : z none
    · have zz' : addAux false (z ∘ some)=z := e ▸ zz
      simp only [Pi.add_apply,auxKet,e,ite_true,Bool.false_eq_true,ite_false,add_zero,top,zz']
    · have zz' : addAux true (z ∘ some)=z := e ▸ zz
      simp only [Pi.add_apply,auxKet,e,ite_true,Bool.true_eq_false,ite_false,zero_add,top,zz']
  rw [Fintype.sum_bool]
  conv_lhs => rw [split]
  have lin (ls : List (Option I)) (y z : SpinAmplitudes (Option I)) :
      inhomogeneousSpinRow none η (Option.elim' 0 δ) ls u (y+z) =
        inhomogeneousSpinRow none η (Option.elim' 0 δ) ls u y+
        inhomogeneousSpinRow none η (Option.elim' 0 δ) ls u z := by
    have rr (i : Option I) (v : ℂ) (f g : SpinAmplitudes (Option I)) :
        localR none i η v (f+g)=localR none i η v f+localR none i η v g := by
      funext x
      by_cases e : x none=x i <;> simp [localR,swapSpin,e] <;> ring
    induction ls generalizing y z with
    | nil => rfl
    | cons i is ih => simp only [inhomogeneousSpinRow,rr,ih]
  rw [lin]
  simp only [rowEntry_apply,Pi.add_apply,add_comm]

private theorem local_in (j : I) (η u : ℂ) (w : SpinAmplitudes I) (r p t : Bool) :
    cut j p (top r (localR none (some j) η u (auxKet t w))) =
      ∑ y : Bool, (weight η u r p t y) • cut j y w := by
  funext x
  simp only [cut,top,local_out,update_self,auxKet,addAux,update_idem,
    Fintype.sum_bool,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  cases t <;> simp <;> rfl

/-- Fold the two visits to the outer spin, summing only over its intermediate
spin and the incoming spin value of the physical wavefunction. -/
theorem rowEntry_folded (η u : ℂ) (δ : I → ℂ) (j : I) (bs : List I) (hj : j ∉ bs)
    (a : Pair) (w : SpinAmplitudes I) (x : I → Bool) :
    rowEntry η δ (j::bs) u a.1 a.2 w x =
      ∑ b : Pair, ∑ y : Bool, foldedWeight η u (δ j) (x j) y a b *
        rowEntry η δ bs u b.1 b.2 (cut j y w) x := by
  let output := fun r p => weight η (u-δ j) a.1 (x j) r p
  let input := fun t p y => weight η (u+δ j) t p a.2 y
  let V := localR none (some j) η (u+δ j) (auxKet a.2 w)
  rw [rowEntry_apply]
  simp only [List.map_cons,inhomogeneousSpinRow,Option.elim'_some,local_out]
  change (∑ r : Bool, ∑ p : Bool, output r p *
    inhomogeneousSpinRow none η (Option.elim' 0 δ) (bs.map some) u V
      (addAux r (update x j p))) = _
  simp_rw [row_slices]
  have term (r t p : Bool) :
      rowEntry η δ bs u r t (top t V) (update x j p) =
      ∑ y : Bool, input t p y * rowEntry η δ bs u r t (cut j y w) x := by
    change cut j p (rowEntry η δ bs u r t (top t V)) x = _
    rw [cut_entry η δ bs hj]
    dsimp only [V]
    rw [local_in]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,input]
  simp_rw [term]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,foldedWeight,output,input]
  ring

end Sites
end XXZ.Bethe.Crossing


open Matrix Filter
open scoped Topology
namespace XXZ.Bethe.TransferReflection
open Crossing
private def gram (a b : ℂ) (i j : Pair) : ℂ :=
  if i.1=i.2 then
    if j.1=j.2 then (if i=j then b*(a^2-b^2) else -b) else 0
  else if j=(i.2,i.1) then a*(a^2-b^2-1) else 0

private def form (η u : ℂ) : Matrix Pair Pair ℂ :=
  gram (sinh (u+η)/sinh η) (sinh u/sinh η)

private def factor (η u : ℂ) : ℂ :=
  let a := sinh (u+η)/sinh η
  let b := sinh u/sinh η
  b*(a^2-b^2-1)

private def siteWeight (η u : ℂ) (xy : Bool×Bool) : Matrix Pair Pair ℂ :=
  foldedWeight η u 0 xy.1 xy.2

set_option maxHeartbeats 3600000 in
/-- Each of the four folded physical site weights is symmetric for the same bilinear form. -/
theorem folded_symmetry (η u : ℂ) (xy : Bool×Bool) :
    form η u * siteWeight η u xy = (siteWeight η u xy).transpose * form η u := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rcases xy with ⟨s,t⟩
  cases s <;> cases t <;> cases i <;> cases j <;> cases k <;> cases l <;>
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,Matrix.transpose_apply] <;>
    simp [form,siteWeight,gram,foldedWeight,weight] <;> ring

private def word (η u : ℂ) (ls : List (Bool×Bool)) : Matrix Pair Pair ℂ :=
  (ls.map (siteWeight η u)).prod

private theorem slide (η u : ℂ) (ls : List (Bool×Bool)) :
    form η u * word η u ls = (word η u ls.reverse).transpose * form η u := by
  induction ls with
  | nil => simp [word]
  | cons h t ih =>
    simp only [word,List.map_cons,List.prod_cons,List.reverse_cons,List.map_append,List.prod_append,
      List.map_cons,List.map_nil,List.prod_nil,mul_one,Matrix.transpose_mul] at ih ⊢
    rw [←mul_assoc,folded_symmetry,mul_assoc,ih,←mul_assoc]

private def mark (M : Matrix Pair Pair ℂ) : ℂ :=
  M (false,false) (false,false)+M (false,false) (true,true)+
    M (true,true) (false,false)+M (true,true) (true,true)

private theorem scaled_word_reverse (η u : ℂ) (ls : List (Bool×Bool)) :
    factor η u * mark (word η u ls) = factor η u * mark (word η u ls.reverse) := by
  have eqn := congrArg mark (slide η u ls)
  have left (M : Matrix Pair Pair ℂ) : mark (form η u*M)=factor η u*mark M := by
    simp only [mark, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [form,gram,factor]; ring
  have right (M : Matrix Pair Pair ℂ) : mark (M.transpose*form η u)=factor η u*mark M := by
    simp only [mark, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.transpose_apply]
    simp [form,gram,factor]; ring
  rwa [left,right] at eqn

private theorem word_reverse {η : ℂ} (sh : sinh η≠0) (u : ℂ) (ls : List (Bool×Bool)) :
    mark (word η u ls)=mark (word η u ls.reverse) := by
  have holo (l : List (Bool×Bool)) : Differentiable ℂ (fun z => mark (word η z l)) := by
    have entries (l : List (Bool×Bool)) (x y : Pair) :
        Differentiable ℂ (fun z => word η z l x y) := by
      induction l generalizing x y with
      | nil => simp [word]
      | cons a l ih =>
        simp only [word,List.map_cons,List.prod_cons,Matrix.mul_apply]
        apply Differentiable.fun_sum
        intro j _
        apply Differentiable.mul _ (ih j y)
        rcases a with ⟨m,n⟩
        rcases x with ⟨h,k⟩
        rcases j with ⟨p,q⟩
        cases m <;> cases n <;> cases h <;> cases k <;> cases p <;> cases q <;>
          simp [siteWeight,foldedWeight,weight] <;> fun_prop
    unfold mark
    exact (((entries l _ _).add (entries l _ _)).add (entries l _ _)).add (entries l _ _)
  have good : factor η (-η)≠0 := by simp [factor,div_eq_mul_inv,sh]
  have cont : Continuous (factor η) := by unfold factor; fun_prop
  have ev : (fun z => mark (word η z ls)) =ᶠ[𝓝 (-η)] fun z => mark (word η z ls.reverse) := by
    filter_upwards [cont.continuousAt.eventually_ne good] with z nz
    exact mul_left_cancel₀ nz (scaled_word_reverse η z ls)
  exact congrFun ((Complex.analyticOnNhd_univ_iff_differentiable.mpr (holo ls)).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (holo ls.reverse)) ev) u

section Sites
variable {I : Type*} [DecidableEq I]

private def pinned (bs : List I) (y : I → Bool) : SpinAmplitudes I :=
  by
  classical
  exact fun x => if ∀ j ∈ bs, x j = y j then 1 else 0

private theorem cut_pinned (j : I) (bs : List I) (hj : j∉bs) (y : I → Bool) (v : Bool) :
    cut j v (pinned (j::bs) y) = if v=y j then pinned bs y else 0 := by
  classical
  funext x
  have off : (∀ i∈bs, update x j v i=y i) ↔ ∀ i∈bs, x i=y i := by
    apply forall₂_congr
    intro i hi
    have ne : i≠j := by rintro rfl; contradiction
    simp [Function.update_of_ne ne]
  by_cases h : v=y j
  · subst v
    simp only [cut,pinned,List.forall_mem_cons,Function.update_self,true_and,off,ite_true]
  · simp only [cut,pinned,List.forall_mem_cons,Function.update_self,h,false_and,ite_false,Pi.zero_apply]

private def diagonalAux : Pair → ℂ := fun a => if a.1=a.2 then 1 else 0

/-- Actual auxiliary row on the pinned physical spins is the product of folded weights. -/
private theorem row_word (η u : ℂ) (bs : List I) (x y : I → Bool) (ds : bs.Nodup) :
    (fun a : Pair => rowEntry η 0 bs u a.1 a.2 (pinned bs y) x) =
      (word η u (bs.map (fun j => (x j,y j)))).mulVec diagonalAux := by
  induction bs with
  | nil =>
    funext ⟨a,b⟩
    cases a <;> cases b <;> simp [word,diagonalAux,pinned,rowEntry_apply,inhomogeneousSpinRow,
      auxKet,addAux]
  | cons j bs ih =>
    obtain ⟨hj,ds⟩ := List.nodup_cons.mp ds
    have h := ih ds
    funext a
    rw [rowEntry_folded η u 0 j bs hj a]
    simp only [cut_pinned j bs hj y, Fintype.sum_bool]
    cases v : y j <;> simp only [v,ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false,
      map_zero,Pi.zero_apply,mul_zero,zero_add,add_zero,Pi.zero_apply,List.map_cons,word,
      List.prod_cons,←Matrix.mulVec_mulVec] <;>
      exact Finset.sum_congr rfl (fun b _ => congrArg (_*·) (congrFun h b))

private theorem marked_transfer (L M : ℕ) (η u : ℂ) (s t : Sector L M) :
    inhomogeneousSectorTransfer L M η 0 u s t =
      mark (word η u (List.ofFn (fun j => (sectorBits s j,sectorBits t j)))) := by
  let bs := List.ofFn (id : Fin L → Fin L)
  have ds : bs.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have pin : pinned bs (sectorBits t)=basisAmplitude t := by
    funext x
    simp [pinned,bs,basisAmplitude,funext_iff]
  have prod := row_word η u bs (sectorBits s) (sectorBits t) ds
  rw [pin] at prod
  have h₀ := congrFun prod (false,false)
  have h₁ := congrFun prod (true,true)
  unfold inhomogeneousSectorTransfer partialTrace
  simp only [rowEntry_apply,bs,List.map_ofFn,Function.comp_def,id_eq] at h₀ h₁
  simp only [List.map_ofFn,Function.comp_def,id_eq]
  rw [h₀,h₁]
  simp [mark,diagonalAux,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  ring

end Sites

open Step33 Step37

/-- Reversing both physical spin words leaves the auxiliary trace unchanged. -/
theorem sector_entry (n : ℕ) {η : ℂ} (sh : sinh η≠0) (u : ℂ) (s t : Word n) :
    inhomogeneousSectorTransfer (2*n) n η 0 u (reflectWord s) (reflectWord t) =
      inhomogeneousSectorTransfer (2*n) n η 0 u s t := by
  let w := List.ofFn (fun j => (sectorBits s j,sectorBits t j))
  have rev : List.ofFn (fun j => (sectorBits (reflectWord s) j,
      sectorBits (reflectWord t) j)) = w.reverse := by
    apply List.ext_getElem (by simp [w])
    intro i hi hii
    simp only [List.getElem_reverse,List.getElem_ofFn,w,List.length_ofFn]
    simp only [sectorBits,sym_mem_reflectWord]
    have il : i<(2*n) := by simpa using hi
    have idx : (⟨i,il⟩ : Fin (2*n)).rev = ⟨(2*n) - 1 - i,by omega⟩ := by
      apply Fin.ext
      change (2*n)-(i+1)=(2*n)-1-i
      omega
    rw [idx]
  rw [marked_transfer,marked_transfer,rev]
  exact (word_reverse sh u w).symm

end XXZ.Bethe.TransferReflection

