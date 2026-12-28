import StringsIX.CorePoint

/-! Uniform control of the interior pass. The constants may depend on
the spectral point, angle and compact field interval, but not on the
chain length, either orientation or the two auxiliary indices. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Filter Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Product.PassNorm
variable {b z Δ : ℝ}

def strip (c : Model) :=
  c.p.Coprime c.s ∧ |c.w.im - Real.pi| < Real.pi / (c.s:ℝ)

theorem strip.angle (h : c.strip) :
    Admissible (c.s-2+1) (Gauge.pick c.p) c.t (c.w.im-Real.pi) :=
  Gauge.admissible c.two_le h.1 c.hp h.2

theorem unit_bound (h : c.strip) :
    ∃ B : ℝ, 0 < B ∧ ∀ n (π : Equiv.Perm (Fin n)) (i j : c.Core),
      ‖c.unitRow π i j‖ ≤ B := by
  have he : (((c.s-2:ℕ):ℝ)+2)*c.t = c.p*Real.pi := by
    rw [add_mul,c.fixed_length]
  obtain ⟨B,hB,e⟩ := Terminal.row_bound (M:=c.s-2) he
    (show Continuous (fun _ : Unit => c.w.re) from continuous_const)
    (show Continuous (fun _ : Unit => c.w.im-Real.pi) from continuous_const) (fun _ => h.angle) (fun _ => c.hw)
  exact ⟨B,hB,e ()⟩

def rootAt (b z Δ : ℝ) := Gibbs.root (freeExponent b z Δ)

theorem unit_decay (h : c.strip) (b z Δ : ℝ) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ w : ℝ in 𝓝 z,
      ∀ n (r : Bool) (i j : c.Core),
        let A := c.unitRow (order r n) i j
        freeNorm (rootAt b w Δ) A + freeNorm (rootAt b w Δ) Aᴴ ≤ B*Real.exp (-γ*n) := by
  have he : (((c.s-2:ℕ):ℝ)+2)*c.t = c.p*Real.pi := by
    rw [add_mul,c.fixed_length]
  let Z := Set.Icc (z-1) (z+1)
  have hc : CompactSpace Z := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨B,g,hB,hg,e⟩ := free_decay_last (M:=c.s-2) he
    (show Continuous (fun _ : Z => b) from continuous_const)
    (show Continuous (fun w : Z => (w:ℝ)) from continuous_subtype_val)
    (show Continuous (fun _ : Z => Δ) from continuous_const)
    (show Continuous (fun _ : Unit => c.w.re) from continuous_const)
    (show Continuous (fun _ : Unit => c.w.im - Real.pi) from continuous_const)
    (fun _ => h.angle) (fun _ => c.hw)
  refine ⟨B,g,hB,hg,?_⟩
  have hz : Z ∈ 𝓝 z := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [hz] with w hw
  exact e () ⟨w,hw⟩

theorem coefficient_bound (c : Model) : ∃ D : ℝ, 0 < D ∧
    ∀ i j : c.Core, ‖c.midWeight i / c.midWeight j‖ ≤ D := by
  obtain ⟨K,hK⟩ := (Set.finite_range
    (fun p : c.Core × c.Core => ‖c.midWeight p.1 / c.midWeight p.2‖)).bddAbove
  exact ⟨|K|+1,by positivity,fun i j =>
    (hK (Set.mem_range_self (i,j))).trans ((le_abs_self K).trans (by linarith))⟩

#print axioms unit_decay
#print axioms unit_bound
end XXZ.StringsIX.Resonance.Model
end
