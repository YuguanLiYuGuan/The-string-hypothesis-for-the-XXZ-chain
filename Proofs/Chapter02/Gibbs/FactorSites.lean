import AnnalsGibbs.FactorLimit

/-! Recover the precise site factors and the centered rapidities of
Lemma 2.1. At η=0 all rapidity differences reduce to site differences. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
set_option maxHeartbeats 1700000
variable {L M : ℕ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {P : Chain X L}

theorem separated (h : P.Conditions x) (s : Sector L M) :
    ∀ᶠ p in 𝓝 (x,(0 : s.val → ℂ)), ∀ i j, i ≠ j →
      sinh (P.argument s p i - P.argument s p j) ≠ 0 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases he : i = j
  · exact Eventually.of_forall fun _ h => (h he).elim
  have hη : ContinuousAt (fun p : Params X s => P.η p.1) (x,0) :=
    h.analytic.continuousAt.comp continuousAt_fst
  have ht (j) : ContinuousAt (fun p : Params X s => P.θ p.1 j) (x,0) :=
    (h.shifts j).continuousAt.comp (f := fun p : Params X s => p.1) (x := (x,0)) continuousAt_fst
  have hu (i : s.val) : ContinuousAt (fun p => P.argument s p i) (x,0) :=
    ((ht i.val).add ((continuous_apply i).continuousAt.comp continuousAt_snd)).sub
      (hη.div_const 2)
  have hc : ContinuousAt (fun p => sinh (P.argument s p i - P.argument s p j)) (x,0) :=
    continuous_sinh.continuousAt.comp ((hu i).sub (hu j))
  have hn : sinh (P.argument s (x,0) i - P.argument s (x,0) j) ≠ 0 := by
    simp only [Chain.argument,h.zero,Pi.zero_apply,add_zero,zero_div,sub_zero]
    exact
      h.diff i.val j.val (fun e => he (Subtype.ext e.symm))
  filter_upwards [hc.eventually_ne hn] with p hp _
  exact hp

omit [NormedAddCommGroup X] [NormedSpace ℂ X] in
theorem creation_periodic (hs : P.reflected = false) (hk : P.k = fun _ => 1)
    (s : Sector L M) (p : Params X s) :
    P.B s p = fun i => (U P.sites (P.η p.1) (P.θ p.1) (P.argument s p i)).B := by
  have hid (η : ℂ) : Block.join (sinh η) (Block.ends L 1 1) (Block.ends L 1 1) =
      Block.ends L 1 1 := by simp [Block.join,Block.ends]
  funext i
  simp [Chain.B,Block.creation,Chain.back,hs,hk,Block.row,hid,U]

omit [NormedAddCommGroup X] [NormedSpace ℂ X] in
theorem periodic_sides (hs : P.reflected = false) (z : X → ℂ)
    (s : Sector L M) (p : Params X s)
    (hb : ∀ i, P.side s p i (fun _ => 1) 1 = P.side s p i (fun q => z q.1) (-1)) :
    let v := P.argument s p
    let η := P.η p.1
    ∀ i, (∏ j, sinh (v i + η - P.θ p.1 j)) * (∏ j ∈ Finset.univ.erase i, sinh (v i - v j - η))
      = z p.1 * (∏ j, sinh (v i - P.θ p.1 j)) * (∏ j ∈ Finset.univ.erase i, sinh (v i - v j + η)) := by
  intro v η i
  have e (j) : v j = P.v s j p - η/2 := rfl
  have h := hb i
  simp only [Chain.side,hs,Bool.false_eq_true,ite_false,one_mul,mul_one,neg_one_mul,
    neg_div,← sub_eq_add_neg,sub_neg_eq_add] at h
  unfold η at e
  simp only [e,η,show ∀ a b : ℂ, a - b/2 + b = a + b/2 by intros;ring,
    show ∀ a b c : ℂ, a - c/2 - (b - c/2) - c = a - c - b by intros;ring,
    show ∀ a b c : ℂ, a - c/2 - (b - c/2) + c = a + c - b by intros;ring]
  exact h

#print axioms separated
#print axioms creation_periodic
#print axioms periodic_sides
end XXZ.AnnalsGibbs.Q.Generic.ABA
end
