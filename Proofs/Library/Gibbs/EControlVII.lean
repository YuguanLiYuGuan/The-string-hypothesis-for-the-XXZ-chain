import AnnalsGibbs.EResultVII
import AnnalsGibbs.MedianResult

/-! The transfer matrices determine the Boltzmann weights in the same
sector basis used by the ordinary and terminal inversion estimates.
The hypotheses on the fused transfer matrices are unchanged. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Matrix Gibbs Gibbs.Bond Product Filter WithLp Inversion Inversion.Reorder
open scoped Matrix.Norms.L2Operator Topology
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm ScalarQuotient
set_option maxHeartbeats 1200000

variable {J : ℕ → Type} [∀ L, Fintype (J L)] {m : ℕ → ℕ}
  {eigen : ∀ L, SectorBasis (J L) L (m L)}
  {α p g : ℝ}

theorem energy_on_basis (hc : Complex.sinh (Complex.I * (α:ℂ)) ≠ 0)
    (hev : ∀ᶠ L in atTop, ∀ i, OpenEigen α p g L (liftVector (eigen L i))) :
    ∀ᶠ L in atTop, ∀ i,
      reduced (Real.cos α) p g 0 false L *ᵥ ofLp (liftVector (eigen L i)) =
        (meanEnergy α p g (liftVector (eigen L i)) : ℂ) • ofLp (liftVector (eigen L i)) := by
  filter_upwards [eventually_ge_atTop 2, hev] with L hL he i
  have hw := lift_unit (eigen L) i
  obtain ⟨E,hE⟩ := open_energy hc hL hw (he i)
  rwa [meanEnergy_eq hw hE]

private theorem control_empty (ρ : ∀ L, J L → ℝ) (F : ∀ L, J L → ℂ → ℂ) :
    Control ρ F ∅ 1 := by
  refine ⟨one_pos,⟨0,Eventually.of_forall fun _ _ hz => hz.elim⟩,?_⟩
  intro K hK _
  have : K = ∅ := Set.eq_empty_of_subset_empty hK
  simp [this,Inversion.bad]

variable {T : Type} [TopologicalSpace T]
  {M : ℕ} {coupling : ℝ} {b : Bool} {r y : T → ℝ}
  {P : ∀ L, J L → ℂ → ℂ} {U : Set ℂ} {u : U → T}

/-- The nonvanishing required to extract the energy already holds in
the family of fused transfer matrices whenever the domain is nonempty. -/
private theorem sinh_ne_of_family {N K : ℕ} {d : T → Inversion.Reorder.Data N K} (hd : Inversion.Reorder.Data.Family d)
    (hη : ∀ t, (d t).η = anisotropy α) (u : U → T) (hu : U ≠ ∅) :
    Complex.sinh (Complex.I * (α:ℂ)) ≠ 0 := by
  obtain ⟨z,hz⟩ := Set.nonempty_iff_ne_empty.mpr hu
  have hs := (hd.valid (u ⟨z,hz⟩)).1
  rwa [hη,anisotropy,mul_comm] at hs

variable [CompactSpace T] [∀ L, Nonempty (J L)]

theorem ordinary_open_interior {d : T → Inversion.Reorder.Data M (M+2)}
    (hd : Inversion.Reorder.Data.Family d)
    (hx : Continuous r) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b α (y t)) (hne : ∀ t, r t ≠ 0)
    (hη : ∀ t, (d t).η = anisotropy α)
    (hv : ∀ t, (d t).v = point (M+1) b α (r t) (y t))
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (hint : Gibbs.Bond.Interior m)
    (hev : ∀ᶠ L in atTop, ∀ i, OpenEigen α p g L (liftVector (eigen L i)))
    (ho : IsOpen U) (hu : Continuous u)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hdense : ∀ᶠ L in atTop, ∀ i,
      Dense {w : U | (d (u w)).Regular (liftVector (eigen L i)) (P L i w)}) :
    ∃ γ : ℝ, Control
      (fun L => boltzmann (fun i => -coupling * meanEnergy α p g (liftVector (eigen L i))))
      (fun L i w => P L i w - 1) U γ := by
  by_cases hU : U = ∅
  · subst U
    exact ⟨1,control_empty _ _⟩
  have he := energy_on_basis (sinh_ne_of_family hd hη u hU) hev
  exact Gibbs.Bond.ordinary_interior (a:=fun _ => α) (eigen:=eigen)
    (energy:=fun L i => meanEnergy α p g (liftVector (eigen L i)))
    (φ:=fun _ => 0) (periodic:=false) (coupling:=coupling)
    hd continuous_const hx hy h hne hη hv hg hint he ho hu hf hdense

theorem terminal_open_interior {X : ∀ L, J L → ℂ → ℂ}
    {d : T → Inversion.Reorder.Data (M+1) (M+1)} {ω : ∀ L, J L → ℂ} {f k : T → ℂ}
    {q : ℕ} {a : ℂ → Weight M} {W : ℝ} {w : ℂ → ℂ}
    (ha : (M+2:ℝ)*α = q*Real.pi)
    (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b α (y t)) (hne : ∀ t, r t ≠ 0)
    (hint : Gibbs.Bond.Interior m)
    (hev : ∀ᶠ L in atTop, ∀ i, OpenEigen α p g L (liftVector (eigen L i)))
    (ho : IsOpen U)
    (hw : ∀ s : U, w s = point (M+1) b α (r (u s)) (y (u s)))
    (hW : 0 ≤ W) (hwgt : ∀ z ∈ U, ∀ i j, ‖a z i j‖ ≤ W)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (X L i) U)
    (heig : ∀ᶠ L in atTop, ∀ s ∈ U, ∀ i,
      op (lastMatrix L (anisotropy α) (w s) (a s)) (liftVector (eigen L i)) =
        X L i s • liftVector (eigen L i))
    (hd : Inversion.Reorder.Data.Family d) (hu : Continuous u)
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (hη : ∀ t, (d t).η = anisotropy α)
    (hv : ∀ t, (d t).v = point (M+1) b α (r t) (y t))
    (hn : Continuous f) (hm : Continuous k) (hden : ∀ t, k t ≠ 0)
    (hω : ∀ L i, ω L i ^ 2 = 1)
    (hP : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hcyc : ∀ᶠ L in atTop, ∀ i, Dense {s : U |
      (d (u s)).Cycle (liftVector (eigen L i)) (P L i s) (X L i s) (ω L i) (f (u s) / k (u s))}) :
    ∃ γ : ℝ,
      Control (fun L => boltzmann
        (fun i => -coupling * meanEnergy α p g (liftVector (eigen L i)))) X U γ ∧
      Control (fun L => boltzmann
        (fun i => -coupling * meanEnergy α p g (liftVector (eigen L i))))
        (fun L i s => P L i s - 1) U γ := by
  by_cases hU : U = ∅
  · subst U
    exact ⟨1,control_empty _ _,control_empty _ _⟩
  have he := energy_on_basis (sinh_ne_of_family hd hη u hU) hev
  exact Gibbs.Bond.terminal_interior (eigen:=eigen)
    (energy:=fun L i => meanEnergy α p g (liftVector (eigen L i)))
    (φ:=fun _ => 0) (periodic:=false) (coupling:=coupling)
    ha hr hy h hne hint he ho hw hW hwgt hf heig hd hu hg hη hv hn hm hden hω hP hcyc

#print axioms energy_on_basis
#print axioms ordinary_open_interior
#print axioms terminal_open_interior
end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
