import Bridge.StepsAngleLine
import AnnalsGibbs.ClaudeTBATiePV
import Original56.TieChainPlane

/-!
Proposition 5.10(2). The logarithm defining V has a singularity at the observation
point. For the limiting string measure this point has zero mass. Absolute
integrability still needs a bound near that point, supplied by `Ang.lines_int`.
The normalizing term in the kernel leaves a bounded linear difference.

We use `integrable_map_measure` in Mathlib v4.36.0 (Apache 2.0),
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L1Space/Integrable.lean#L385.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal
set_option autoImplicit false

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang
open Axis (Cyl kerCyl)
open scoped LogQuad
open Inversion.Reorder.Fusion.Selection (Frame Coeff Prescribed)
open Gibbs.Bond (pressure)

variable {α : ℝ} {J : ℕ}

/-- At every observation point the kernel of V is absolutely integrable,
including when the observation point lies on one of the lines. -/
theorem cylT_ker_integrable (hJ : Complete α J) (b z : ℝ) (θ : Circ) (x : ℝ) :
    Integrable (kerCyl θ x) (cylT α J (rhoE J α b z) (tauE J α b z)) := by
  have hL := hJ.isLen
  have C := eqComp hL b z
  have := targetN_fin hL C
  have hlog := lines_int (th := fun (i : Sp J) r => ((angle α i.1 r : ℝ) : Circ))
    (Dn_of_competitor hL C) (fun i => spdE_cont hL b z i.1)
    (R := fun _ => bdC α) (fun i u => spdE_bd hL b z i.1 u)
    (summable_fin' hL (ENat.natCast_ne_top J) fun i => (i.1.len α : ℝ) * bdC α) θ x
  have hlin := (lin_cont (Plane.target α J (rhoE J α b z) (tauE J α b z))).1 x
  unfold cylT
  refine (integrable_map_measure (kerCyl_meas_p θ x).aestronglyMeasurable (by fun_prop)).2 ?_
  exact (hlog.add hlin).congr (Eventually.of_forall fun p => (ker_split θ x p).symm)

/-- Projection onto the real coordinate gives no mass to any singleton.
Here even the number of rows may be infinite. -/
theorem target_re_null (α : ℝ) (Λ : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (x : ℝ) :
    Plane.target α Λ ρ τ {p | p.1 = x} = 0 := by
  unfold Plane.target
  exact Raw.strT_null (r₀ := fun u : ℝ => u) (fun _ _ => by fun_prop)
    measurable_fst (fun _ _ _ => rfl) (measure_singleton x)

/-- Neither the logarithmic singularity nor either end carries an atom. -/
theorem cylT_singleton (α : ℝ) (Λ : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (p : Cyl) :
    cylT α Λ ρ τ {p} = 0 := by
  unfold cylT
  have hp : MeasurableSet ({p} : Set Cyl) := by
    rcases p with q | e
    · rw [← image_singleton]
      exact measurableSet_inl_image.2 (measurableSet_singleton q)
    · exact Axis.ends_meas e
  rw [Measure.map_apply (by fun_prop) hp]
  rcases p with ⟨θ, x⟩ | e
  · refine measure_mono_null ?_ (target_re_null α Λ ρ τ x)
    intro q hq
    exact congrArg Prod.snd (Sum.inl.inj (show (Sum.inl (q.2, q.1) : Cyl) = Sum.inl (θ, x) from hq))
  · simp [preimage]

/-- The defining integral of G converges absolutely throughout the open strip. -/
theorem terminal_kG_integrable (hJ : Complete α J) (b z x : ℝ) {y : ℝ}
    (hy : |y| < π * (row α J).c) :
    Integrable fun u => WE α J b z u * kG ((row α J).u + (row α J).v : ℕ) x y u := by
  obtain ⟨hs, hc⟩ := Original.last_s hJ
  rw [hc] at hy
  exact kG_int (strip_half hs hy) (WE_int hJ.isLen b z) x

/-- For the prescribed eigenbases at a reduced rational angle, the integrability
and singleton statements hold simultaneously at all points for each weak limit. -/
theorem potential_plane_integrable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)}
    {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
    {per : Bool} {a g b z ν : ℝ} {p s : ℕ} [∀ L, Nonempty (Sector L (m L))]
    {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
    (hps : p.Coprime s) (hα : α = p / s) (h0 : 0 < α) (h1 : α ≤ 1/2) (hJ : Complete α J)
    (hF : ∀ L, Prescribed per L (m L) p s (π*α) a g (V L) (f L) (q L))
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w,
      Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
    (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) :
    WeakLimits (gibbs per (π*α) a g V b)
      (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
      (∀ θ x, Integrable (kerCyl θ x) μ) ∧ (∀ p : Cyl, μ {p} = 0) ∧
      ∀ x y : ℝ, |y| < π * (row α J).c →
        Integrable fun u => WE α J b z u * kG ((row α J).u + (row α J).v : ℕ) x y u := by
  refine Original.weak_mono (strings_plane_rational hps hα h0 h1 hJ hF hr hm hν hν' hn hz) ?_
  intro μ _ hμ
  rw [hμ]
  exact ⟨cylT_ker_integrable hJ b z, cylT_singleton α J (rhoE J α b z) (tauE J α b z),
    fun x _ hy => terminal_kG_integrable hJ b z x hy⟩

#print axioms cylT_ker_integrable
#print axioms target_re_null
#print axioms cylT_singleton
#print axioms terminal_kG_integrable
#print axioms potential_plane_integrable

end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
