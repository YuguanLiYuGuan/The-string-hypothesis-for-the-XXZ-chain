import AnnalsGibbs.OVIIIJoin

noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : Ends) {v : ℂ} {i M l : ℕ}

variable {I : Type} [DecidableEq I]

def actMap (v : ℂ) (i M : ℕ) (a : List I) : Module.End ℂ (Aux I) where
  toFun := e.act v i M a
  map_add' := by intro f g; rw [act,pass_add,diag_add,pass_add]; rfl
  map_smul' := by intro c f; rw [act,pass_smul,diag_smul,pass_smul]; rfl

theorem act_congr (v : ℂ) (i M : ℕ) (a : List I) (f g : Aux I) (h : Agree M f g) :
    Agree M (e.act v i M a f) (e.act v i M a g) :=
  ((h.pass _ _ a.reverse).diag _).pass _ _ a

def oldAct (v : ℂ) (i M : ℕ) (a : List I) (f : Space I) : Space I :=
  fun b => e.act v i M a (f b)

def addAct (v : ℂ) (i M : ℕ) (a : List I) (f : Space I) :=
  freshPass e.η (fun _ => e.u v (i+M)) a
    (newD (e.dl v i M) (freshPass e.η (fun _ => e.u v (i+M)) a.reverse f))

def unfolded (v : ℂ) (i M : ℕ) (a : List I) (f : Space I) :=
  e.leave v i M (e.oldAct v i M a
    (bridge M e.η (2*e.u v i+M*e.η) (e.addAct v i M a f)))

theorem newD_slide (M : ℕ) (η d : ℂ) (v : I → ℂ) (a : List I) (f : Space I) :
    newD d (oldPass M η v a f) = oldPass M η v a (newD d f) := by
  funext b
  cases b <;> simp [newD,oldPass,pass_smul]

theorem reorder_full (v : ℂ) (i M : ℕ) (a : List I) (ha : a.Nodup) (f : Space I) :
    Eqv M (e.combine v i M a f) (e.unfolded v i M a f) := by
  let r : I → ℂ := fun _ => e.u v i
  let w : I → ℂ := fun _ => e.u v (i+M)
  have hw (j : I) : w j = r j + M*e.η := by simp only [r,w,u,Nat.cast_add];ring
  have hd (j : I) : r j + w j = 2*e.u v i + M*e.η := by rw [hw j];unfold r;ring
  rw [combine,old_new M e.η r w hw _ ha,old_new M e.η r w hw a.reverse (by simpa using ha),
    enter,newD_slide,slide]
  have h := move_all M e.η (2*e.u v i+M*e.η) r w hd a ha
    (newD (e.dl v i M) (freshPass e.η w a.reverse f))
  exact e.leave_congr ((h.symm.diag (e.inner v i M)).pass e.η r a) v i

omit [DecidableEq I] in
theorem newD_add (d : ℂ) (f g : Space I) : newD d (f+g) = newD d f + newD d g := by
  funext b
  cases b <;> simp [newD,smul_add]

omit [DecidableEq I] in
theorem exit0_add (v : ℂ) (i M : ℕ) (f g : Space I) :
    e.exit0 v i M (f+g) = e.exit0 v i M f + e.exit0 v i M g := by
  funext b l x
  cases b <;> simp only [exit0,Pi.add_apply,Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem unfolded_add (v : ℂ) (i M : ℕ) (a : List I) (f g : Space I) :
    e.unfolded v i M a (f+g) = e.unfolded v i M a f + e.unfolded v i M a g := by
  have h (f g : Space I) : e.oldAct v i M a (f+g) =
      e.oldAct v i M a f + e.oldAct v i M a g := by
    funext b
    exact (e.actMap _ _ _ _).map_add (f b) (g b)
  simp only [unfolded,addAct,leave,freshPass_add,newD_add,bridge_add,h,exit0_add]

#print axioms act_congr
#print axioms reorder_full
#print axioms unfolded_add

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
