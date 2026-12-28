import ProofBetheFrameNear
import Mathlib.Topology.Sequences

/-! Closure in the simultaneous vector and coefficient coordinates.
The entries of a column can only be rescaled by a common scalar.
The vectors themselves are the normalized creation vectors. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex Filter
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Frame Values Coeff normalize)
open scoped Topology ComplexConjugate
set_option maxHeartbeats 950000

variable {L M : ℕ} {l : List (Fin L)} {hl : l.Nodup} {hall : ∀ i, i ∈ l}
  {per : Bool} {z : ℂ} {t b d : ℝ} {V : Frame L M} {q : Coeff L M}

abbrev State (L M : ℕ) := ℂ × (Fin L → ℂ) × ℝ × ℝ × ℝ ×
  (Sector L M → EuclideanSpace ℂ (Sector L M)) × Coeff L M

/-- The rational regime is reached from the trigonometric weights.
Other regimes keep the scale fixed throughout. -/
def OnScale (z v : ℂ) : Prop :=
  (z ≠ 0 ∧ v = z) ∨ (z = 0 ∧ ∃ r : ℝ, 0 < r ∧ v = I * r)

def familySet (z₀ : ℂ) (per : Bool) (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) : Set (State L M) :=
  {y | ∃ z θ t b d, ∃ B : Frame L M, ∃ τ c, ∃ a : Sector L M → ℂ, Actual per hl hall z θ t b d B τ c ∧
    OnScale z₀ z ∧ (∀ i, a i ≠ 0) ∧ y = (z, θ, t, b, d, (fun i => B i), (fun i => a i • c i))}

def Attain (per : Bool) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (z : ℂ) (t b d : ℝ) (V : Frame L M) (q : Coeff L M) : Prop :=
  (z, 0, t, b, d, (fun i => V i), q) ∈ closure (familySet z per M hl hall)

theorem Attain.rescale (h : Attain per hl hall z t b d V q)
    (a : Sector L M → ℂ) (ha : ∀ i, a i ≠ 0) :
    Attain per hl hall z t b d V (fun i => a i • q i) := by
  let f : State L M → State L M := fun y =>
    (y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1,
      fun i => a i • y.2.2.2.2.2.2 i)
  have hc : Continuous f := by unfold f; fun_prop
  have hm : Set.MapsTo f (familySet z per M hl hall) (familySet z per M hl hall) := by
    rintro y ⟨Z,θ,T,B,D,U,w,c,p,hx,hh,hp,rfl⟩
    refine ⟨Z,θ,T,B,D,U,w,c,fun i => a i * p i,hx,hh,fun i => mul_ne_zero (ha i) (hp i),?_⟩
    simp [f,mul_smul]
  exact hm.closure hc h

theorem Attain.limit {T B D : ℕ → ℝ} {F : ℕ → Frame L M} {Q : ℕ → Coeff L M}
    (h : ∀ n, Attain per hl hall z (T n) (B n) (D n) (F n) (Q n))
    (ht : Tendsto T atTop (𝓝 t)) (hb : Tendsto B atTop (𝓝 b)) (hd : Tendsto D atTop (𝓝 d))
    (hv : ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (V i)))
    (hq : ∀ i, Tendsto (fun n => Q n i) atTop (𝓝 (q i))) :
    Attain per hl hall z t b d V q := by
  have e : Tendsto (fun n => (fun i => F n i)) atTop (𝓝 (fun i => V i)) :=
    tendsto_pi_nhds.mpr hv
  have c : Tendsto Q atTop (𝓝 q) := tendsto_pi_nhds.mpr hq
  exact isClosed_closure.mem_of_tendsto
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (ht.prodMk_nhds (hb.prodMk_nhds (hd.prodMk_nhds (e.prodMk_nhds c))))))
    (Eventually.of_forall h)

#print axioms Attain.rescale
#print axioms Attain.limit
end XXZ.Annals55.BetheFrame
end
