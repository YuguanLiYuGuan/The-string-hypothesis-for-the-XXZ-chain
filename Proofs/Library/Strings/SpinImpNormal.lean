import StringsIX.SpinImpSite

/-! P_R^d(0)=I. A product ending in a zero-displacement ordinary
factor has range on the singlet. All other ordinary factors then
simply test the equality of their physical indices. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe
variable {R d : ℕ} {W : Q.Weights} {y : ℂ}
open Matrix
def delta {ι : Type} [DecidableEq ι] (j k : ι) : ℂ := if j=k then 1 else 0

def same (x u : Spins R) (l : List (Fin R)) :=
  (l.map fun i => delta (x i) (u i)).prod

theorem same_iff (x u : Spins R) (l : List (Fin R)) :
    same x u l = if ∀ i ∈ l, x i=u i then 1 else 0 := by
  classical
  induction l with
  | nil => simp [same]
  | cons i l ih =>
    rw [show same x u (i::l) = delta (x i) (u i) * same x u l by rfl,ih]
    by_cases h : x i=u i <;> simp [delta,h]

theorem same_all (x u : Spins R) :
    same x u (List.finRange R).reverse = delta x u := by
  rw [same_iff]
  simp [delta,funext_iff]

theorem line_cons (W : Q.Weights) (a : ℂ) (x u : Spins R) (i : Fin R) (l : List (Fin R)) :
    line W a x u (i::l) = sectionK W a (x i) (u i) * line W a x u l := rfl

theorem line_append (W : Q.Weights) (a : ℂ) (x u : Spins R) (l t : List (Fin R)) :
    line W a x u (l++t) = line W a x u l * line W a x u t := by
  simp [line]

theorem line_single (W : Q.Weights) (a : ℂ) (x u : Spins R) (i : Fin R) :
    line W a x u [i] = sectionK W a (x i) (u i) := by simp [line]

theorem same_append (x u : Spins R) (l t : List (Fin R)) :
    same x u (l++t) = same x u l * same x u t := by
  simp [same]

theorem ordinary_trace (hW : Physical W) (hw : W.s W.η ≠ 0) (j k : Bool) :
    Matrix.trace (sectionK W 0 j k) = delta j k := by
  rw [ordinary_rank,trace_vecMulVec,dotProduct_comm]
  change (sectionK W 0 j k *ᵥ sing) id = _
  rw [ordinary_sing hW hw]
  simp [sing,Singlet.sign,delta]

theorem contract {A : Block} {c : ℂ} (ha : A *ᵥ sing = c • sing)
    (W : Q.Weights) (j k : Bool) : A * sectionK W 0 j k = c • sectionK W 0 j k := by
  rw [ordinary_rank W j k,mul_vecMulVec,ha,smul_vecMulVec]

theorem line_sing (hW : Physical W) (hw : W.s W.η ≠ 0) (x u : Spins R)
    (l : List (Fin R)) :
    line W 0 x u l *ᵥ sing = same x u l • sing := by
  induction l with
  | nil => simp [line,same]
  | cons i l ih =>
    rw [line_cons,←mulVec_mulVec,ih,mulVec_smul,ordinary_sing hW hw,smul_smul,mul_comm]
    rfl

theorem final_factor (hW : Physical W) (hw : W.s W.η ≠ 0) (x u : Spins R)
    (l : List (Fin R)) (i : Fin R) :
    line W 0 x u (l++[i]) = same x u l • sectionK W 0 (x i) (u i) := by
  rw [line_append,line_single,contract (line_sing hW hw x u l)]

theorem line_trace (hW : Physical W) (hw : W.s W.η ≠ 0) (x u : Spins R)
    (l : List (Fin R)) (hl : l ≠ []) :
    Matrix.trace (line W 0 x u l) = same x u l := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l i _ =>
    rw [final_factor hW hw,Matrix.trace_smul,smul_eq_mul,ordinary_trace hW hw,same_append]
    simp [same]

theorem extra_contract (hW : Physical W) (hy : Good W d y)
    (j k : Fin d) (x u : Spins R) (i : Fin R) (l : List (Fin R)) :
    sectionB W y 0 j k * line W 0 x u (i::l) = delta j k • line W 0 x u (i::l) := by
  rw [line_cons,←Matrix.mul_assoc,contract (extra_sing hW hy j k),Matrix.smul_mul]
  rfl

theorem transfer_zero (hW : Physical W) (hw : W.s W.η ≠ 0) (hy : Good W d y)
    (hR : 0 < R) (x u : Basis R d) :
    transfer W y 0 x u = (1 : Matrix (Basis R d) (Basis R d) ℂ) x u := by
  have hn : (List.finRange R).reverse ≠ [] := by
    intro h
    have h' := congrArg List.length h
    simp at h'
    omega
  have ht := line_trace hW hw x.1 u.1 _ hn
  rw [same_all] at ht
  rw [transfer_eq]
  cases h : (List.finRange R).reverse with
  | nil => contradiction
  | cons i l =>
    rw [h] at ht
    rw [extra_contract hW hy,Matrix.trace_smul,smul_eq_mul,ht,Matrix.one_apply]
    by_cases hx : x.1=u.1 <;> by_cases hu : x.2=u.2 <;> simp [delta,Prod.ext_iff,hx,hu]

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.ordinary_trace
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.contract
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.line_sing
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.final_factor
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.line_trace
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.extra_contract
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.transfer_zero
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
end
