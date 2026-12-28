import StringsIX.OpSegFamily
import StringsIX.OpSegSamples
import StringsIX.OpSegEdgeRate

/-! The finite families used to read the potential difference.
For each sample the spin sector, transfer eigenvalue and Baxter
coefficients are arbitrary. The definitions produce the actual
sample functions, the period sign and the edge estimates.
The inversion and A, B rate hypotheses enter separately. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder.Fusion Complex
set_option maxHeartbeats 1350000

variable {T : Type} {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  (start : T) (w : T → Prob.Weights ι)
  (m : T → Sigma ι → ℕ) (τ : T → Sigma ι → ℂ → ℂ)
  (c : ∀ t y, Fin (m t y + 1) → ℂ)

/-- The two-field chain with scale 2L. The edge does not depend
on the coefficients or spin sector, so its measurability follows
from the degree-zero case. -/
def openFamily (e : Ends) : Family T ι where
  start := start
  w := w
  e := e
  m L := 2*L
  ge L := by omega
  h := e.edge
  q t y := e.sample
    ((Q.openEnds y.1 (m t y) sinh cosh (τ t y) e.η e.plus e.minus).eval (c t y))
  mq t y j := (open_samples e y.1 (τ t y) (c t y) j).1
  mh L j := (open_samples (N:=0) e L (fun _ => 0) (fun _ => 0) j).2
  edge t z hz b k := open_edge_rate (Prob.length (w t)) e hz b k
  translate t z hz b r D y := open_translates e hz b r D y.1 (τ t y) (c t y)
  period t y v n k hp := by
    refine ⟨1,one_pow _,fun j => ?_⟩
    rw [one_mul]
    exact e.sample_period hp v j y.1 (τ t y) (c t y)

/-- The twisted periodic chain with scale L. -/
def periodicFamily (a φ : ℝ) : Family T ι where
  start := start
  w := w
  e := Twisted.grid a
  m L := L
  ge _ := le_rfl
  h := Twisted.edge a φ
  q t y := (Twisted.grid a).sample
    ((Q.periodic y.1 (m t y) sinh cosh (τ t y) (Twisted.grid a).η (Q.twist φ)).eval (c t y))
  mq t y j := (periodic_samples a φ y.1 (τ t y) (c t y) j).1
  mh L j := (periodic_samples (N:=0) a φ L (fun _ => 0) (fun _ => 0) j).2
  edge t z hz b k := periodic_edge_rate (Prob.length (w t)) a φ hz b k
  translate t z _ b r D y := periodic_translates a φ z b r D y.1 (τ t y) (c t y)
  period t y v n k hp := by
    refine ⟨(-1:ℂ)^(k*m t y),by rw [pow_right_comm,neg_one_sq,one_pow],fun j => ?_⟩
    exact Twisted.sample_period (α:=a) hp v j φ y.1 (τ t y) (c t y)

#print axioms XXZ.StringsIX.Segment.Plane.openFamily
#print axioms XXZ.StringsIX.Segment.Plane.periodicFamily
end XXZ.StringsIX.Segment.Plane
end
