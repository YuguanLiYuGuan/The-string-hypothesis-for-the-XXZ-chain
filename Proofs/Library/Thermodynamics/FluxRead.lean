import XXZ.PhaseFourFluxBudget

/-! Discrete logarithmic potentials at selected arguments. Cost
is uniform across a whole fixed window, with up to two deletions. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
open Finset
variable {N q b p a : ℕ} {w : Window N q b p a} {c : w.Chain}
  {Z : ℕ → Finset ℝ} {R : ℕ → DetRow} {k : ℕ} {α δ ε d M : ℝ}

open Step68.Shift
variable {κ : Type*} [Fintype κ] {P j : ℕ}
namespace Layout

structure Sample (r : Layout c k R Z) (κ : Type*) [Fintype κ]
    (d M α : ℝ) (j : ℕ) (ε : ℝ) where
  label : Fin q → κ
  x : Fin q → ℝ
  θ : Fin q → ℝ
  nonneg : ∀ i, 0 ≤ x i
  spaced : Spaced univ label x (2*N/d)
  actual : ∀ i, w.root i = detX (x i) (θ i)
  error : ∀ i, ‖w.root i - detX (r.x i) (r.angle α i)‖ ≤ ε*cutoff j/2
  bound : ∀ i t ψ, ‖detX (r.x i) ψ - detX (r.x t) (r.angle α t)‖ ≤ exp M

structure Observe (r : Layout c k R Z) (P : ℕ) (α : ℝ) (j : ℕ)
    (ε : ℝ) (i : Fin q) (ψ V : ℝ) where
  I : Finset (Fin q)
  a : ℝ
  φ : ℝ
  nonneg : 0 ≤ a
  sep : ∀ h ∈ I, 1/(N:ℝ)^P ≤ ‖w.root h-detX a φ‖
  missing : (Finset.univ \ I).card ≤ 2
  near : ‖detX a φ - detX (r.x i) ψ‖ ≤ ε*cutoff j/2
  cost : |V - ∑ h ∈ I, log ‖w.root h-detX a φ‖| ≤ N*ε

variable {r : Layout c k R Z}
theorem Observe.compare {i : Fin q} {ψ V : ℝ} (o : r.Observe P α j ε i ψ V)
    (s : r.Sample κ d M α j ε) (H : CutPrice κ N P j d M ε)
    (hN : 1 ≤ N) (hd : 0 < d) (hε : 0 ≤ ε) :
    |V - r.field α j i ψ| ≤ 4*(N*ε) := by
  have hq : q ≤ N := by have := w.count;omega
  let g (t : Fin q) := ‖detX (r.x i) ψ - detX (r.x t) (r.angle α t)‖
  have hsep : ∀ t ∈ o.I, 1/(N:ℝ)^P ≤ ‖detX (s.x t) (s.θ t)-detX o.a o.φ‖ :=
    fun t ht => by rw [←s.actual];exact o.sep t ht
  have hu (t) (ht : t ∈ o.I) :
      |‖detX (s.x t) (s.θ t)-detX o.a o.φ‖ - g t| ≤ ε*cutoff j := by
    rw [←s.actual,norm_sub_rev]
    exact distance_error o.near (s.error t)
  have hh := H.estimate hN hq hd hε (s.spaced.subset (subset_univ o.I))
    (fun t _ => s.nonneg t) o.nonneg hsep o.missing (fun t => s.bound i t ψ) hu
  simp_rw [←s.actual] at hh
  refine (abs_sub_le _ (∑ t ∈ o.I, log ‖w.root t-detX o.a o.φ‖) _).trans ?_
  exact (add_le_add o.cost hh).trans_eq (by ring)

structure Readings (r : Layout c k R Z) (P : ℕ) (α : ℝ) (j : ℕ) (ε : ℝ) : Prop where
  height : ∀ i e, |log ‖y w.η (w.v i) e‖ - logAt (r.phase α i e) (r.x i)| ≤ ε
  diag : ∀ i, Nonempty (r.Observe P α j ε i (r.angle α i) (w.originLog i))
  move : ∀ i e, Nonempty (r.Observe P α j ε i
    (if e then r.angle α i + 2*(π*α) else r.angle α i - 2*(π*α))
    (w.shiftLog w.cost i e))

theorem Readings.atWindow (h : r.Readings P α j ε)
    (s : r.Sample κ d M α j ε) (H : CutPrice κ N P j d M ε)
    (hN : 1 ≤ N) (hd : 0 < d) (hε : 0 ≤ ε) :
    r.At α j (N*(12*ε)) := by
  constructor
  · intro i e
    have hh := mul_le_mul_of_nonneg_left (h.height i e) (by positivity : (0:ℝ) ≤ 2*N)
    linarith only [hh,show 0 ≤ (N:ℝ)*ε by positivity]
  · intro i
    exact ((h.diag i).some.compare s H hN hd hε).trans_eq (by ring)
  · intro i e
    exact ((h.move i e).some.compare s H hN hd hε).trans_eq (by ring)

end Layout

end XXZ.Step70.Volume.Slice
end
