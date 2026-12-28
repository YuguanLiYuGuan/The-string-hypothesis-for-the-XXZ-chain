import ProofCut
import ProofPolynomialVecInputs
import ProofSeparateABA

/-! Nonvanishing conditions in the same coordinates as the full Bethe
table. Keep the exclusions separate from the equations and determinant. -/
noncomputable section
namespace XXZ.Annals55.Coordinate
open Complex Separate
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA

set_option autoImplicit false
set_option maxHeartbeats 920000
variable {X σ : Type} {Z : X → σ → ℂ} {L M : ℕ} {l : List (Fin L)}

/-- Exactly the factors in the first clause of PerRegular. -/
def PerAvoid {I : Type} (v : I → ℂ) : Prop :=
  ∀ i j, i ≠ j → sinh (v i - v j) ≠ 0

/-- Include the individual t and r factors even for a singleton list. -/
def OpAvoid {I : Type} (η : ℂ) (v : I → ℂ) : Prop :=
  (∀ i j, i ≠ j → Open.Regular η (v i) (v j)) ∧
    (∀ i, Open.t η (v i) ≠ 0) ∧ (∀ i, Open.r η (v i) ≠ 0)

theorem per_avoid_of_regular {s : Sector L M} {η z : ℂ} {θ : Fin L → ℂ} {v : s.val → ℂ}
    (h : PerRegular l η θ z s v) : PerAvoid v := h.1

theorem op_avoid_of_regular {s : Sector L M} {η p q : ℂ} {θ : Fin L → ℂ} {v : s.val → ℂ}
    (h : OpRegular l η θ p q s v) : OpAvoid η v := ⟨h.1,h.2.2.1,h.2.2.2.1⟩

/-- Restoring the Bethe equations here uses no division by sinh η. -/
theorem periodic_regular_iff (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (q : Parameters L) (z : Roots L M) (s : Sector L M)
    (hr : ((actualData M hl hall).F s).res (q,z s) = 0)
    (hi : LinearIndependent ℂ (fun t => vector t ((family l).B t (q,z t)))) :
    PerRegular l q.1 q.2.1 q.2.2 s ((family l).argument s (q,z s)) ↔
      PerAvoid ((family l).argument s (q,z s)) := by
  refine ⟨per_avoid_of_regular,fun h => ⟨h,?_,?_⟩⟩
  · apply periodic_sides (P := family l) rfl (fun p => p.2.2) s (q,z s)
    exact ((family l).bethe_equations s (q,z s) (fun _ => 1) (fun p => p.1.2.2)).mp hr
  · have hw : vector s ((family l).B s (q,z s)) ≠ 0 := hi.ne_zero s
    rw [creation_periodic (P := family l) rfl rfl] at hw
    exact hw

theorem open_regular_iff (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (q : Open.Parameters L) (z : Roots L M) (s : Sector L M)
    (hr : ((Open.actualData M hl hall).F s).res (q,z s) = 0)
    (hi : LinearIndependent ℂ (fun t => vector t ((Open.family l).B t (q,z t)))) :
    OpRegular l q.1 q.2.1 q.2.2.1 q.2.2.2 s ((Open.family l).argument s (q,z s)) ↔
      OpAvoid q.1 ((Open.family l).argument s (q,z s)) := by
  refine ⟨op_avoid_of_regular,fun h => ⟨h.1,?_,h.2.1,h.2.2,?_⟩⟩
  · apply (Open.reflected_sides (P := Open.family l) rfl
      (fun p => p.2.2.1) (fun p => p.2.2.2) s (q,z s)).mp
    exact ((Open.family l).bethe_equations s (q,z s)
      (fun y => Open.ends y.1.2.2.1 y.1.2.2.2 y.2)
      (fun y => Open.ends y.1.2.2.1 y.1.2.2.2 (-y.2))).mp hr
  · have hw : vector s ((Open.family l).B s (q,z s)) ≠ 0 := hi.ne_zero s
    rw [Open.creation_open (P := Open.family l) rfl (fun p => p.2.2.2) rfl] at hw
    exact hw

theorem Inputs.argument_mode {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {F : Chain Y L} {s : Sector L M} {p : X → Params Y s} (h : Inputs Z F s p)
    (i : s.val) : Mode Z (fun x => F.argument s (p x) i) :=
  (h.shift i).sub h.half

private theorem regular_pair_cut {η u v : X → ℂ}
    (he : Mode Z η) (hu : Mode Z u) (hv : Mode Z v) :
    Cut Z (fun x => Open.Regular (η x) (u x) (v x)) := by
  have hx := (hu.sub hv).sinh.ne
  have hy := ((hu.add hv).add he).sinh.ne
  have hs := (hu.add hv).sinh.ne
  have hp := ((hu.sub hv).add he).sinh.ne
  have ht := ((hv.add hv).add he).sinh.ne
  have hr := (((hu.add hu).add he).add he).sinh.ne
  have hr' := (((hv.add hv).add he).add he).sinh.ne
  refine (hx.and (hy.and (hs.and (hp.and (ht.and (hr.and hr')))))).iff ?_
  intro x
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩
    exact ⟨a,b,c,d,e,f,g⟩
  · rintro ⟨a,b,c,d,e,f,g⟩
    exact ⟨a,b,c,d,e,f,g⟩

theorem periodic_avoid_cut (l : List (Fin L)) (q : X → Parameters L)
    (z : ∀ s : Sector L M, X → s.val → ℂ)
    (inputs : ∀ s, Inputs Z (family l) s (fun x => (q x,z s x))) (s : Sector L M) :
    Cut Z (fun x => PerAvoid ((family l).argument s (q x,z s x))) := by
  unfold PerAvoid
  apply Cut.all
  intro i
  apply Cut.all
  intro j
  exact Cut.only_if _ fun _ => (((inputs s).argument_mode i).sub
    ((inputs s).argument_mode j)).sinh.ne

theorem open_avoid_cut (l : List (Fin L)) (q : X → Open.Parameters L)
    (z : ∀ s : Sector L M, X → s.val → ℂ)
    (inputs : ∀ s, Inputs Z (Open.family l) s (fun x => (q x,z s x))) (s : Sector L M) :
    Cut Z (fun x => OpAvoid (q x).1 ((Open.family l).argument s (q x,z s x))) := by
  have hu := (inputs s).argument_mode
  have he := (inputs s).full_mode
  unfold OpAvoid
  apply Cut.and
  · apply Cut.all
    intro i
    apply Cut.all
    intro j
    exact Cut.only_if _ fun _ => regular_pair_cut he (hu i) (hu j)
  · apply Cut.and
    · apply Cut.all
      intro i
      exact (((hu i).add (hu i)).add he).sinh.ne
    · apply Cut.all
      intro i
      exact ((((hu i).add (hu i)).add he).add he).sinh.ne

theorem Poly.natPow {f : X → ℂ} (h : Poly Z f) (n : ℕ) : Poly Z (fun x => f x ^ n) := by
  obtain ⟨P,hP⟩ := h
  exact ⟨P ^ n,fun x => by rw [map_pow,hP]⟩

theorem periodic_cross_cut (l : List (Fin L)) (q : X → Parameters L)
    (z : ∀ s : Sector L M, X → s.val → ℂ)
    (inputs : ∀ s, Inputs Z (family l) s (fun x => (q x,z s x))) :
    Cut Z (fun x => ∀ s t : Sector L M, ∀ i : s.val, ∀ j : t.val, i.val ≠ j.val →
      perY ((family l).argument s (q x,z s x) i) ≠
      perY ((family l).argument t (q x,z t x) j)) := by
  apply Cut.all
  intro s
  apply Cut.all
  intro t
  apply Cut.all
  intro i
  apply Cut.all
  intro j
  exact Cut.only_if _ fun _ => (((inputs s).argument_mode i).1.natPow 2).not_equal
    (((inputs t).argument_mode j).1.natPow 2)

theorem open_cross_cut (l : List (Fin L)) (q : X → Open.Parameters L)
    (z : ∀ s : Sector L M, X → s.val → ℂ)
    (inputs : ∀ s, Inputs Z (Open.family l) s (fun x => (q x,z s x))) :
    Cut Z (fun x => ∀ s t : Sector L M, ∀ i : s.val, ∀ j : t.val, i.val ≠ j.val →
      opY (q x).1 ((Open.family l).argument s (q x,z s x) i) ≠
      opY (q x).1 ((Open.family l).argument t (q x,z t x) j)) := by
  have hp (s : Sector L M) (i : s.val) :=
    ((((inputs s).argument_mode i).add (inputs s).half).sinh.natPow 2)
  apply Cut.all
  intro s
  apply Cut.all
  intro t
  apply Cut.all
  intro i
  apply Cut.all
  intro j
  exact Cut.only_if _ fun _ => (hp s i).not_equal (hp t j)

#print axioms periodic_regular_iff
#print axioms open_regular_iff
#print axioms periodic_avoid_cut
#print axioms open_avoid_cut
#print axioms periodic_cross_cut
#print axioms open_cross_cut
end XXZ.Annals55.Coordinate
end
