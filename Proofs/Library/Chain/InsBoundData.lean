import InteriorMomentProduct
import Kernel

/-! Local insertion between two outside triples, thermal/03_gibbs.tex:138–145.
The left boundary of the block is the right record of s. Both records
of t are integrated with t, whereas s is fixed in a row of the kernel.
Only the d−1 interior bonds carry unrestricted records. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass

abbrev Interior (d : ℕ) := Fin (d-1) → UnrestrictedRecord
abbrev Sample (d : ℕ) := (Triple × Triple) × Interior d
abbrev interiorLaw (d : ℕ) : Measure (Interior d) :=
  Measure.pi (fun _ => UnrestrictedRecord.law)

/-- Admissibility, final spins, and interaction integrals along the d+1
links. The functions can be extended arbitrarily within their ranges
off the allowed set. The rightmost link ends at t. -/
structure Data (d : ℕ) where
  allow : Bits d → Sample d → Bool
  output : Bits d → Sample d → Bits d
  interaction : Bits d → Sample d → Fin d → Set.Icc (0:ℝ) 1
  last : Bits d → Sample d → Set.Icc (0:ℝ) 1
  allow_measurable : ∀ x, Measurable (allow x)
  output_measurable : ∀ x, Measurable (output x)
  interaction_measurable : ∀ x i, Measurable (fun p => interaction x p i)
  last_measurable : ∀ x, Measurable (last x)

variable {d : ℕ}

def entry (D : Data d) (X : Physical d) (b z Δ : ℂ) (x : Bits d) (p : Sample d) : ℂ :=
  X x (D.output x p) *
    (∏ i, Complex.exp ((if x i then z else 0) - b * Δ * ((D.interaction x p i).val : ℂ))) *
    (∏ j, b ^ (p.2 j).events.length)

def term (D : Data d) (X : Physical d) (b z Δ : ℂ) (x : Bits d) (p : Sample d) : ℂ :=
  if legal p.1.1 ∧ legal p.1.2 ∧ D.allow x p then
    entry D X b z Δ x p * (Complex.exp ((if p.1.2.2.2 then z else 0) -
      b * Δ * ((D.last x p).val : ℂ)) * endWeight b p.1.2)
  else 0

def kernel (D : Data d) (X : Physical d) (b z Δ : ℂ) (p : Triple × Triple) : ℂ :=
  ∑ x, ∫ B, term D X b z Δ x (p, B) ∂interiorLaw d

end XXZ.AnnalsGibbs.Original.Insertion
