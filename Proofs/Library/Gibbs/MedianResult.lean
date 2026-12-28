import AnnalsGibbs.MedianControl
import AnnalsGibbs.MedianFieldBound

/-! Actual Hamiltonian. The auxiliary field is chosen in a compact
interval and drops out of the weights on the chosen sector. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1700000
variable {n d : ℕ}

open Filter WithLp Inversion Inversion.Reorder
open scoped Topology MatrixOrder ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm ScalarQuotient

variable {T : Type} [TopologicalSpace T] [CompactSpace T]
  {M : ℕ}
  {coupling Δ gL gR : ℝ} {b : Bool} {a r y : T → ℝ}

variable {d : T → Data M (M+2)} {φ : ℕ → ℝ} {periodic : Bool}
  {I : ℕ → Type} [∀ L, Fintype (I L)] [∀ L, Nonempty (I L)]
  {energy : ∀ L, I L → ℝ}
  {P : ∀ L, I L → ℂ → ℂ} {U : Set ℂ} {u : U → T}
  {m : ℕ → ℕ}
  {eigen : ∀ L, SectorBasis (I L) L (m L)}

theorem ordinary_interior
    (hd : Data.Family d)
    (ha : Continuous a) (hx : Continuous r) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b (a t) (y t)) (hne : ∀ t, r t ≠ 0)
    (hη : ∀ t, (d t).η = anisotropy (a t))
    (hv : ∀ t, (d t).v = point (M+1) b (a t) (r t) (y t))
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (hint : Interior m)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (eigen L i)) =
        ((energy L i:ℝ):ℂ) • ofLp (liftVector (eigen L i)))
    (ho : IsOpen U) (hu : Continuous u)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hdense : ∀ᶠ L in atTop, ∀ i, Dense {w : U | (d (u w)).Regular (liftVector (eigen L i)) (P L i w)}) :
    ∃ γ : ℝ, Control (fun L => boltzmann (fun i => -coupling*energy L i)) (fun L i w => P L i w - 1) U γ := by
  obtain ⟨Z,_,s,hpoly⟩ := bounded_field coupling Δ hint
  have hb : Continuous (fun _ : Set.Icc (-Z) Z => coupling) := continuous_const
  have hz : Continuous (fun t : Set.Icc (-Z) Z => t.val) := continuous_subtype_val
  have hΔ : Continuous (fun _ : Set.Icc (-Z) Z => Δ) := continuous_const
  obtain ⟨C,hC⟩ := compact_bound hb hz hΔ (continuous_const (y:=gL)) (continuous_const (y:=gR))
  exact regular_conditioned (H:=fun t : Set.Icc (-Z) Z => freeExponent coupling t.val Δ)
    (K:=fun L => exponent coupling (s L).val Δ
      gL gR (φ L) periodic L)
    (x:=fun L i => liftVector (eigen L i)) (m:=m) (e:=fun L i => -coupling*energy L i)
    (c:=fun L => (s L).val*((m L:ℝ)-L/2))
    (C:=C) (B:=C) (z:=s) hd ha hx hy h hne hη hv hg (free_continuous hb hz hΔ)
    (fun _ => free_self _ _ _) (fun t o n k => free_cut _ _ _ o n k
      ((le_bound _ _ _ _ _).trans (hC t))) (fun _ o k _ => xxz_decay _ _ _ o k)
    (Eventually.of_forall fun _ => exponent_self _ _ _ _ _ _ _ _)
    (Eventually.of_forall fun L => boundary_local _ _ _ _ _ _ _ _ (hC (s L)))
    hpoly (Eventually.of_forall fun L => basis_projection (eigen L))
    (he.mono fun L hL i => sector_gibbs_action _ _ _ _ _ _ _ (eigen L) i _ (hL i))
    (fun L i => lift_unit (eigen L) i) ho hu hf hdense

theorem terminal_interior {X : ∀ L, I L → ℂ → ℂ}
    {d : T → Data (M+1) (M+1)} {ω : ∀ L, I L → ℂ} {f g : T → ℂ}
    {α : ℝ} {q : ℕ} {b : Bool} {r y : T → ℝ}
    {a : ℂ → Weight M} {W : ℝ} {w : ℂ → ℂ}
    (ha : (M+2:ℝ)*α = q*Real.pi)
    (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b α (y t)) (hne : ∀ t, r t ≠ 0)
    (hint : Interior m)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (eigen L i)) =
        ((energy L i:ℝ):ℂ) • ofLp (liftVector (eigen L i)))
    (ho : IsOpen U)
    (hw : ∀ s : U, w s = point (M+1) b α (r (u s)) (y (u s)))
    (hW : 0 ≤ W) (hwgt : ∀ z ∈ U, ∀ i j, ‖a z i j‖ ≤ W)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (X L i) U)
    (heig : ∀ᶠ L in atTop, ∀ s ∈ U, ∀ i,
      op (lastMatrix L (anisotropy α) (w s) (a s)) (liftVector (eigen L i)) = X L i s • liftVector (eigen L i))
    (hd : Data.Family d) (hu : Continuous u)
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (hη : ∀ t, (d t).η = anisotropy α)
    (hv : ∀ t, (d t).v = point (M+1) b α (r t) (y t))
    (hn : Continuous f) (hm : Continuous g) (hden : ∀ t, g t ≠ 0)
    (hω : ∀ L i, ω L i ^ 2 = 1)
    (hP : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hcyc : ∀ᶠ L in atTop, ∀ i, Dense {s : U |
      (d (u s)).Cycle (liftVector (eigen L i)) (P L i s) (X L i s) (ω L i) (f (u s) / g (u s))}) :
    ∃ γ : ℝ, Control (fun L => boltzmann (fun i => -coupling*energy L i)) X U γ ∧
      Control (fun L => boltzmann (fun i => -coupling*energy L i)) (fun L i s => P L i s - 1) U γ := by
  obtain ⟨Z,_,s,hpoly⟩ := bounded_field coupling Δ hint
  have hb : Continuous (fun _ : Set.Icc (-Z) Z => coupling) := continuous_const
  have hz : Continuous (fun t : Set.Icc (-Z) Z => t.val) := continuous_subtype_val
  have hΔ : Continuous (fun _ : Set.Icc (-Z) Z => Δ) := continuous_const
  obtain ⟨C,hC⟩ := compact_bound hb hz hΔ (continuous_const (y:=gL)) (continuous_const (y:=gR))
  exact cycle_conditioned (H:=fun t : Set.Icc (-Z) Z => freeExponent coupling t.val Δ)
    (K:=fun L => exponent coupling (s L).val Δ
      gL gR (φ L) periodic L)
    (x:=fun L i => liftVector (eigen L i)) (m:=m) (e:=fun L i => -coupling*energy L i)
    (c:=fun L => (s L).val*((m L:ℝ)-L/2))
    (C:=C) (B:=C) (z:=s) ha hr hy h hne (free_continuous hb hz hΔ)
    (fun _ => free_self _ _ _) (fun t o n k => free_cut _ _ _ o n k
      ((le_bound _ _ _ _ _).trans (hC t))) (fun _ o k _ => xxz_decay _ _ _ o k)
    (Eventually.of_forall fun _ => exponent_self _ _ _ _ _ _ _ _)
    (Eventually.of_forall fun L => boundary_local _ _ _ _ _ _ _ _ (hC (s L)))
    hpoly (Eventually.of_forall fun L => basis_projection (eigen L))
    (he.mono fun L hL i => sector_gibbs_action _ _ _ _ _ _ _ (eigen L) i _ (hL i))
    (fun L i => lift_unit (eigen L) i) ho hw hW hwgt hf heig hd hu hg hη hv hn hm hden hω hP hcyc

#print axioms ordinary_interior
#print axioms terminal_interior
end XXZ.AnnalsGibbs.Gibbs.Bond
end
