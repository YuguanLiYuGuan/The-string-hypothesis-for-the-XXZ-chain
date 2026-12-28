import AnnalsGibbs.TVIIIDefs
import AnnalsGibbs.OVIIIAction

noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : Ends) {v : ℂ} {i M l : ℕ}

variable {I : Type} {f g : Space I}

theorem newD_congr (h : Eqv M f g) (d : ℂ) : Eqv M (newD d f) (newD d g) := by
  intro a l hl x
  cases a <;> simp [newD,h _ _ hl]

theorem enter_congr (h : Eqv M f g) (v : ℂ) (i : ℕ) :
    Eqv M (e.enter v i M f) (e.enter v i M g) :=
  ((newD_congr h _).bridge _ _).diag _

theorem leave_congr (h : Eqv M f g) (v : ℂ) (i : ℕ) :
    Eqv M (e.leave v i M f) (e.leave v i M g) := by
  apply newD_congr
  intro a l hl x
  simp only [exit0,h _ l hl,h _ (l-1) (by omega)]
  rcases hl.eq_or_lt with eq|lt
  · simp [eq,p_zero]
  rw [h _ _ lt]

variable [DecidableEq I]

def combine (v : ℂ) (i M : ℕ) (a : List I) (f : Space I) :=
  e.leave v i M (jointPass M e.η (fun _ => e.u v i) a
    (e.enter v i M (jointPass M e.η (fun _ => e.u v i) a.reverse f)))

theorem combine_congr (h : Eqv M f g) (v : ℂ) (i : ℕ) (a : List I) :
    Eqv M (e.combine v i M a f) (e.combine v i M a g) :=
  e.leave_congr ((e.enter_congr (h.jointPass _ _ a.reverse) v i).jointPass _ _ a) v i

def twoBulks (v : ℂ) (i : ℕ) (a : List I) (k : ℕ) :=
  bulk e.η (fun _ => e.u v i) a k * bulk e.η (fun _ => e.u v i) a.reverse k

def big (v : ℂ) (i M : ℕ) (a : List I) :=
  e.bb v i (2*M) * e.bb v i (M+1) * e.twoBulks v i a M

def small (v : ℂ) (i M : ℕ) (a : List I) :=
  e.lowL v i M * e.lowR v i M * e.twoBulks v i a (M+2)

theorem combine_sym (hv : v.re ≠ 0) (i M : ℕ) (a : List I) (f : Aux I) :
    Eqv M (e.combine v i M a (inc f))
      (inc (e.big v i M a • diagAux (e.outer v i (M+1))
        (e.act v i (M+1) a f))) := by
  let w : I → ℂ := fun _ => e.u v i
  let z := bulk e.η w a.reverse M • pass (M+1) e.η w a.reverse f
  let y := e.bb v i (2*M) • diagAux (e.inner v i (M+1)) z
  have hL : Eqv M (e.enter v i M (inc z)) (inc y) := fun t _ hl x => e.enter_sym hv i hl z t x
  have hh := (e.enter_congr (joint_sym M e.η w a.reverse f) v i).trans hL
  have he := e.leave_congr ((hh.jointPass e.η w a).trans (joint_sym M e.η w a y)) v i
  apply he.trans
  intro t j hj x
  rw [e.leave_sym hv i hj]
  simp only [y,z,act,diag_smul,pass_smul,big,twoBulks,inc,Pi.smul_apply,smul_eq_mul,w]
  ring

theorem combine_quot (hv : v.re ≠ 0) (i M : ℕ) (a : List I) (f : Space I) :
    Agree M (quot (e.combine v i (M+1) a f))
      (e.small v i M a • diagAux (e.outer v i M) (e.act v i M a (quot f))) := by
  let w : I → ℂ := fun _ => e.u v i
  let z := jointPass (M+1) e.η w a.reverse f
  let y := e.enter v i (M+1) z
  let t := jointPass (M+1) e.η w a y
  have h₁ : Agree M (quot y) (e.lowL v i M • diagAux (e.inner v i M) (quot z)) :=
    fun _ hl x => e.enter_quot hv i hl z x
  have h₂ : Agree M (quot (e.combine v i (M+1) a f))
      (e.lowR v i M • diagAux (e.outer v i M) (quot t)) :=
    fun _ hl x => e.leave_quot hv i hl t x
  have h₃ := h₁.trans (((joint_quot M e.η w a.reverse f).diag _).smul _)
  have h₄ := (joint_quot M e.η w a y).trans ((h₃.pass e.η w a).smul _)
  apply (h₂.trans ((h₄.diag _).smul _)).trans
  intro j _ x
  simp only [act,diag_smul,pass_smul,small,twoBulks,Pi.smul_apply,smul_eq_mul,w]
  ring

#print axioms combine_congr
#print axioms combine_sym
#print axioms combine_quot

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
