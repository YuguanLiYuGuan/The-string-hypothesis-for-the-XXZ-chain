import StringsIX.ClusterIXRestriction

/-! Record charge at a cut. E contains the balanced exterior states.
G allows arbitrary interior records. An input spin a and an output
spin b change the integer current from c to c+a-b. Only after
composing the whole inserted word do we restrict to charge zero. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {H : Product.State}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
open Bethe

def current (c : ℤ) (x y : Bits d) : ℤ := c + numberDown x - numberDown y

def stepCurrent (c : ℤ) (a b : Bool) : ℤ :=
  c + (if a then 1 else 0) - (if b then 1 else 0)

structure Flow (E : Type*) (G : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] where
  site : Bool → Bool → G →L[ℂ] G
  inc : E →L[ℂ] G
  res : G →L[ℂ] E
  sector : ℤ → G →L[ℂ] G
  retract : ∀ v, res (inc v) = v
  zero : ∀ g, sector 0 g = inc (res g)
  flow : ∀ c a b g, sector c (site a b g) =
    sector c (site a b (sector (stepCurrent c a b) g))

namespace Flow
variable (U : Flow E G)

def word (x y : Bits d) : G →L[ℂ] G :=
  (List.ofFn fun i => U.site (x i) (y i)).prod

def block (x y : Bits d) : E →L[ℂ] E := U.res.comp ((U.word x y).comp U.inc)

def transfer : E →L[ℂ] E := ∑ a : Bool, U.res.comp ((U.site a a).comp U.inc)

theorem word_nil (x y : Bits 0) : U.word x y = 1 := by simp [word]

theorem word_cons (x y : Bits (d+1)) :
    U.word x y = U.site (x 0) (y 0) * U.word (fun i => x i.succ) (fun i => y i.succ) := by
  rw [word,List.ofFn_succ,List.prod_cons]
  rfl

theorem current_cons (c : ℤ) (x y : Bits (d+1)) :
    current (stepCurrent c (x 0) (y 0)) (fun i => x i.succ) (fun i => y i.succ) =
      current c x y := by
  have hn (z : Bits (d+1)) : numberDown z = (if z 0 then 1 else 0) +
      numberDown (fun i : Fin d => z i.succ) := by
    rw [numberDown,Fin.sum_univ_succ]
    rfl
  unfold current stepCurrent
  rw [hn x,hn y]
  cases x 0 <;> cases y 0 <;> simp <;> ring

theorem along (x y : Bits d) (c : ℤ) (g : G)
    (h : current c x y = 0) :
    U.sector c (U.word x y g) = U.sector c (U.word x y (U.sector 0 g)) := by
  induction d generalizing c with
  | zero =>
    have hc : c = 0 := by simpa [current,numberDown] using h
    subst c
    simp only [word_nil,one_apply_eq_self,U.zero,U.retract]
  | succ d ih =>
    have he := ih (fun i => x i.succ) (fun i => y i.succ)
      (stepCurrent c (x 0) (y 0)) ((current_cons ..).trans h)
    rw [word_cons]
    simp only [mul_apply_eq_comp]
    rw [U.flow,he,←U.flow]

theorem balanced {x y : Bits d} (h : numberDown x = numberDown y) (g : G) :
    U.res (U.word x y g) = U.res (U.word x y (U.inc (U.res g))) := by
  have he := congrArg U.res (U.along x y 0 g (by simp [current,h]))
  simpa only [U.zero,U.retract] using he

theorem word_cut (x y : Bits (p+q)) :
    U.word x y = U.word (first false p q x) (first false p q y) *
      U.word (last false p q x) (last false p q y) := by
  rw [word,List.ofFn_add,List.prod_append]
  rfl

theorem block_cut (x y : Bits p) (u v : Bits q) (h : numberDown x = numberDown y) :
    U.block ((pieces false p q).symm (x,u)) ((pieces false p q).symm (y,v)) =
      U.block x y * U.block u v := by
  have hf (s : Bits p) (t : Bits q) :
      first false p q ((pieces false p q).symm (s,t)) = s :=
    congrArg Prod.fst ((pieces false p q).apply_symm_apply (s,t))
  have hl (s : Bits p) (t : Bits q) :
      last false p q ((pieces false p q).symm (s,t)) = t :=
    congrArg Prod.snd ((pieces false p q).apply_symm_apply (s,t))
  ext a
  simp only [block,word_cut (p:=p) (q:=q),hf,hl,ContinuousLinearMap.comp_apply,
    mul_apply_eq_comp]
  exact U.balanced h _

theorem word_norm (hd : 0 ≤ D) (hs : ∀ a b, ‖U.site a b‖ ≤ D) (x y : Bits d) :
    ‖U.word x y‖ ≤ D^d := by
  induction d with
  | zero =>
    rw [word_nil,pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ d ih =>
    rw [word_cons,pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (hs _ _) (ih _ _) (norm_nonneg _) hd)

theorem block_norm (hd : 0 ≤ D) (hs : ∀ a b, ‖U.site a b‖ ≤ D)
    (hr : ‖U.res‖ * ‖U.inc‖ ≤ D) (x y : Bits d) :
    ‖U.block x y‖ ≤ D^(d+1) := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
    (norm_nonneg _)).trans ?_
  rw [mul_left_comm,pow_succ]
  exact mul_le_mul (U.word_norm hd hs x y) hr (by positivity) (by positivity)

end Flow

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.word_nil
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.word_cons
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.current_cons
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.along
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.balanced
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.word_cut
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.block_cut
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.word_norm
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Flow.block_norm
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
