import ProofChainJac
import ProofPolynomialTestGood
import ProofSeparateOpen

/-! One full set of regular solutions at fixed L and M in the same
coordinates. The solution labels s and the root variables w are retained. -/
noncomputable section
namespace XXZ.Annals55.Coordinate
open Complex Separate AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
set_option autoImplicit false
set_option maxHeartbeats 1450000

variable {L M : ℕ} {l : List (Fin L)}

def PerFull (hl : l.Nodup) (hall : ∀ i, i ∈ l) (q : Parameters L)
    (w : Roots L M) : Prop :=
  sinh q.1 ≠ 0 ∧ PerGood L M q.1 q.2.2 ∧
    LinearIndependent ℂ (fun s => vector s ((family l).B s (q,w s))) ∧
    (∀ s t : Sector L M, ∀ i : s.val, ∀ j : t.val, i.val ≠ j.val →
      perY ((family l).argument s (q,w s) i) ≠ perY ((family l).argument t (q,w t) j)) ∧
    ∀ s : Sector L M,
      PerRegular l q.1 q.2.1 q.2.2 s ((family l).argument s (q,w s)) ∧
      ((actualData M hl hall).F s).res (q,w s) = 0 ∧
      ((fderiv ℂ ((actualData M hl hall).F s).res (q,w s)).comp
        (ContinuousLinearMap.inr ℂ _ _)).IsInvertible

theorem periodic_cut (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    Cut coords (fun x : Total L M Unit => PerFull hl hall (per L x.1) (fun s => z s x)) := by
  let y : Total L M Unit → Parameters L := fun x => per L x.1
  have he : Mode coords (fun x : Total L M Unit => (y x).1) := by
    have h : Mode coords (fun x : Total L M Unit => x.1.1 none) := input_exp none
    change Mode coords (fun x : Total L M Unit => 2 * x.1.1 none)
    simpa only [two_mul] using h.add h
  have hg := periodic_good_cut L M he (input_var ())
  have hi : Cut coords (fun x : Total L M Unit =>
      LinearIndependent ℂ (fun s : Sector L M => vector s ((family l).B s (y x,z s x)))) := by
    obtain ⟨P,hP⟩ := periodic_vector_test (M:=M) l y z (per_inputs l)
    have hp : Poly coords (fun x : Total L M Unit => MvPolynomial.eval (coords x) P) :=
      ⟨P,fun _ => rfl⟩
    exact hp.ne.iff fun x => (hP x).2
  have hc := periodic_cross_cut (M:=M) l y z (per_inputs l)
  have hf (s : Sector L M) : Cut coords (fun x : Total L M Unit =>
      PerAvoid ((family l).argument s (y x,z s x)) ∧
      ((actualData M hl hall).F s).res (y x,z s x) = 0 ∧
      ((fderiv ℂ ((actualData M hl hall).F s).res (y x,z s x)).comp
        (ContinuousLinearMap.inr ℂ _ _)).IsInvertible) := by
    apply (periodic_avoid_cut l y z (per_inputs l) s).and
    refine Cut.and ?_ (periodic_jac hl hall s)
    simp only [funext_iff,Pi.zero_apply]
    apply Cut.all
    intro i
    exact (periodic_equations hl hall (per_inputs l s) (input_var ()) i).zero
  refine (he.sinh.ne.and (hg.and (hi.and (hc.and (Cut.all hf))))).iff ?_
  intro x
  constructor
  · rintro ⟨hn,ha,hb,hd,h⟩
    refine ⟨hn,ha,hb,hd,fun s => ?_⟩
    obtain ⟨hav,hr,hj⟩ := h s
    exact ⟨(periodic_regular_iff hl hall (y x) (fun s => z s x) s hr hb).mpr hav,hr,hj⟩
  · rintro ⟨hn,ha,hb,hd,h⟩
    exact ⟨hn,ha,hb,hd,fun s => ⟨per_avoid_of_regular (h s).1,(h s).2⟩⟩

def OpFull (hl : l.Nodup) (hall : ∀ i, i ∈ l) (q : Open.Parameters L)
    (w : Roots L M) : Prop :=
  sinh q.1 ≠ 0 ∧ OpGood L M q.1 q.2.2.1 q.2.2.2 ∧
    LinearIndependent ℂ (fun s => vector s ((Open.family l).B s (q,w s))) ∧
    (∀ s t : Sector L M, ∀ i : s.val, ∀ j : t.val, i.val ≠ j.val →
      opY q.1 ((Open.family l).argument s (q,w s) i) ≠ opY q.1 ((Open.family l).argument t (q,w t) j)) ∧
    ∀ s : Sector L M,
      OpRegular l q.1 q.2.1 q.2.2.1 q.2.2.2 s ((Open.family l).argument s (q,w s)) ∧
      ((Open.actualData M hl hall).F s).res (q,w s) = 0 ∧
      ((fderiv ℂ ((Open.actualData M hl hall).F s).res (q,w s)).comp
        (ContinuousLinearMap.inr ℂ _ _)).IsInvertible

theorem open_cut (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    Cut coords (fun x : Total L M Bool => OpFull hl hall (op L x.1) (fun s => z s x)) := by
  let y : Total L M Bool → Open.Parameters L := fun x => op L x.1
  have he : Mode coords (fun x : Total L M Bool => (y x).1) := by
    have h : Mode coords (fun x : Total L M Bool => x.1.1 none) := input_exp none
    change Mode coords (fun x : Total L M Bool => 2 * x.1.1 none)
    simpa only [two_mul] using h.add h
  have hg := open_good_cut L M he (input_var false) (input_var true)
  have hi : Cut coords (fun x : Total L M Bool =>
      LinearIndependent ℂ (fun s : Sector L M => vector s ((Open.family l).B s (y x,z s x)))) := by
    obtain ⟨P,hP⟩ := open_vector_test (M:=M) l y z (op_inputs l) (input_var true)
    have hp : Poly coords (fun x : Total L M Bool => MvPolynomial.eval (coords x) P) :=
      ⟨P,fun _ => rfl⟩
    exact hp.ne.iff fun x => (hP x).2
  have hc := open_cross_cut (M:=M) l y z (op_inputs l)
  have hf (s : Sector L M) : Cut coords (fun x : Total L M Bool =>
      OpAvoid (y x).1 ((Open.family l).argument s (y x,z s x)) ∧
      ((Open.actualData M hl hall).F s).res (y x,z s x) = 0 ∧
      ((fderiv ℂ ((Open.actualData M hl hall).F s).res (y x,z s x)).comp
        (ContinuousLinearMap.inr ℂ _ _)).IsInvertible) := by
    apply (open_avoid_cut l y z (op_inputs l) s).and
    refine Cut.and ?_ (open_jac hl hall s)
    simp only [funext_iff,Pi.zero_apply]
    apply Cut.all
    intro i
    exact (open_equations hl hall (op_inputs l s) (input_var false) (input_var true) i).zero
  refine (he.sinh.ne.and (hg.and (hi.and (hc.and (Cut.all hf))))).iff ?_
  intro x
  constructor
  · rintro ⟨hn,ha,hb,hd,h⟩
    refine ⟨hn,ha,hb,hd,fun s => ?_⟩
    obtain ⟨hav,hr,hj⟩ := h s
    exact ⟨(open_regular_iff hl hall (y x) (fun s => z s x) s hr hb).mpr hav,hr,hj⟩
  · rintro ⟨hn,ha,hb,hd,h⟩
    exact ⟨hn,ha,hb,hd,fun s => ⟨op_avoid_of_regular (h s).1,(h s).2⟩⟩

#print axioms periodic_cut
#print axioms open_cut
end XXZ.Annals55.Coordinate
end
