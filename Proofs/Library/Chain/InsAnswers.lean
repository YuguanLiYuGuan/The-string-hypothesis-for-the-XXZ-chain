import InsEval

/-! Evaluation of a suffix after a fixed prefix. Integrability is passed
from the whole trace to almost all the inner integrals by Fubini. -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass
abbrev Test (n : ℕ) := Bits n → (Fin n → UnrestrictedRecord) → ℂ
abbrev bal := pathMeasure.map UnrestrictedRecord.ofBalanced
abbrev Answer {n : ℕ} (μ : Law n) (F : Test n) (v : ℂ) :=
  (∀ y, Integrable (F y) (Measure.pi μ)) → evaluate μ F = v
end XXZ.AnnalsGibbs.Original.Insertion
end
