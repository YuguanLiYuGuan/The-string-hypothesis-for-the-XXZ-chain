import ProofCoordinate
import AnnalsGibbs.FactorFamily
import AnnalsGibbs.OpBasisResult
noncomputable section
open XXZ.AnnalsGibbs.Q.Generic Complex
namespace XXZ.Annals55.Coordinate
variable {X σ P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {Z : X → σ → ℂ}
  {L M : ℕ} {s : Sector L M} {F : Chain P L} {p : X → Params P s}

structure Inputs (Z : X → σ → ℂ) (F : Chain P L) (s : Sector L M) (p : X → Params P s) : Prop where
  half : Mode Z (fun x => F.η (p x).1 / 2)
  site : ∀ i, Mode Z (fun x => F.θ (p x).1 i)
  root : ∀ i, Mode Z (fun x => (p x).2 i)

theorem Inputs.shift (h : Inputs Z F s p) (i : s.val) :
    Mode Z (fun x => F.v s i (p x)) := (h.site _).add (h.root _)

theorem Inputs.products (h : Inputs Z F s p) (i : s.val) {r : ℂ} (hr : r = 1 ∨ r = -1) :
    Poly Z (fun x => F.products s i r (p x)) := by
  have hh : Mode Z (fun x => r * F.η (p x).1 / 2) := by
    rcases hr with h1|h1
    · simp only [h1,one_mul]; exact h.half
    · simp only [h1,neg_one_mul,neg_div]; exact h.half.neg
  have hf : Mode Z (fun x => r * F.η (p x).1) := by simpa only [add_halves] using hh.add hh
  have hw := (h.shift i).add hh
  have hu := (h.shift i).sub hf
  unfold Chain.products
  apply Poly.mul
  · apply Poly.mul
    · apply Poly.prod
      exact fun j _ => (hw.sub (h.site j)).sinh
    · apply Poly.prod
      exact fun j _ => (hu.sub (h.shift j)).sinh
  · split_ifs
    · apply Poly.mul
      · apply Poly.prod
        exact fun j _ => (hw.add (h.site j)).sinh
      · apply Poly.prod
        exact fun j _ => (hu.add (h.shift j)).sinh
    · exact Poly.const Z 1

theorem Inputs.residual (h : Inputs Z F s p) {a d : P × ℂ → ℂ}
    (ha : ∀ v : X → ℂ, Mode Z v → Poly Z (fun x => a ((p x).1,v x)))
    (hd : ∀ v : X → ℂ, Mode Z v → Poly Z (fun x => d ((p x).1,v x))) (i : s.val) :
    Poly Z (fun x => (F.equations a d s).res (p x) i) := by
  simp only [System.res,Chain.equations,Chain.coeff,one_mul,neg_one_mul,neg_div,sub_neg_eq_add]
  exact (((ha _ ((h.shift i).sub h.half)).mul (h.products i (.inl rfl))).mul
      ((h.root i).add h.half).sinh).sub
    (((hd _ ((h.shift i).add h.half)).mul (h.products i (.inr rfl))).mul
      ((h.root i).sub h.half).sinh)

open ABA
variable {l : List (Fin L)}

theorem periodic_equations {y : X → Params (Parameters L) s}
    (hl : l.Nodup) (hall : ∀ i, i ∈ l) (h : Inputs Z (family l) s y)
    (ht : Poly Z (fun x => (y x).1.2.2)) (i : s.val) :
    Poly Z (fun x => ((actualData M hl hall).F s).res (y x) i) :=
  h.residual (a := fun _ => 1) (d := fun x => x.1.2.2)
    (fun _ _ => Poly.const Z 1) (fun _ _ => ht) i

theorem open_equations {y : X → Params (Open.Parameters L) s}
    (hl : l.Nodup) (hall : ∀ i, i ∈ l) (h : Inputs Z (Open.family l) s y)
    (hu : Poly Z (fun x => (y x).1.2.2.1)) (hv : Poly Z (fun x => (y x).1.2.2.2)) (i : s.val) :
    Poly Z (fun x => ((Open.actualData M hl hall).F s).res (y x) i) := by
  apply h.residual (a := fun z => Open.ends z.1.2.2.1 z.1.2.2.2 z.2)
    (d := fun z => Open.ends z.1.2.2.1 z.1.2.2.2 (-z.2))
  · exact fun _ w => (w.cosh.add (hu.mul w.sinh)).mul (w.cosh.add (hv.mul w.sinh))
  · exact fun _ w =>
      (w.neg.cosh.add (hu.mul w.neg.sinh)).mul (w.neg.cosh.add (hv.mul w.neg.sinh))

#print axioms Inputs.products
#print axioms periodic_equations
#print axioms open_equations
end XXZ.Annals55.Coordinate
end
