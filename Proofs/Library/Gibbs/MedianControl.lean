import AnnalsGibbs.MedianMoment
import AnnalsGibbs.MedianBound

/-! Variants of ordinary_chain and terminal_cycle with a polynomial
conditioning loss. Keep both estimates on precisely the same state. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Filter WithLp Inversion Inversion.Reorder
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.MetricForm.Line
set_option maxHeartbeats 1100000

variable {T Z : Type} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace Z] [CompactSpace Z] {M : ℕ}
  {d : T → Data M (M+2)} {C B : ℝ}
  {I : ℕ → Type} [∀ L, Fintype (I L)] [∀ L, Nonempty (I L)]
  {e : ∀ L, I L → ℝ} {x : ∀ L, I L → Reorder.State L}
  {P : ∀ L, I L → ℂ → ℂ} {U : Set ℂ} {u : U → T} {z : ℕ → Z}
  {K : Product.State} {H : Z → Product.State} {m : ℕ → ℕ}

theorem regular_conditioned {c : ℕ → ℝ} {b : Bool} {α r y : T → ℝ}
    (hd : Data.Family d)
    (ha : Continuous α) (hr' : Continuous r) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b (α t) (y t)) (hne : ∀ t, r t ≠ 0)
    (hη : ∀ t, (d t).η = anisotropy (α t))
    (hv : ∀ t, (d t).v = point (M+1) b (α t) (r t) (y t))
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (hc : ∀ n, Continuous fun s => H s n)
    (hh : ∀ s n, IsSelfAdjoint (H s n))
    (hcut : ∀ s o n k, LocalCut (splitExponent o (H s n) (H s k)) (H s (n+k)) C)
    (ht : ∀ s o k, 0 < k → Clustering (H s) o k)
    (hk : ∀ᶠ L in atTop, IsSelfAdjoint (K L))
    (hb : ∀ᶠ L in atTop, LocalCut (H (z L) L) (K L) B)
    (hpoly : ∃ a : ℝ, 0 < a ∧ ∀ᶠ L in atTop,
      a ≤ mass (m L) (H (z L) L) * ((L:ℝ)+1))
    (hp : ∀ᶠ L in atTop, sector L (m L) = ∑ i, ket (x L i))
    (he : ∀ᶠ L in atTop, ∀ i, K L *ᵥ ofLp (x L i) = ((e L i + c L : ℝ):ℂ) • ofLp (x L i))
    (hx : ∀ L i, ‖x L i‖ = 1)
    (ho : IsOpen U) (hu : Continuous u)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hr : ∀ᶠ L in atTop, ∀ i, Dense {w : U | (d (u w)).Regular (x L i) (P L i w)}) :
    ∃ γ : ℝ, Control (fun L => boltzmann (e L)) (fun L i w => P L i w - 1) U γ := by
  have hρ := free_chain hc hh hcut ht
  let D := (Real.exp (uniformCost B/2)^2)^2
  have hD : 0 < D := by unfold D; positivity
  have hcomp : ∀ᶠ L in atTop, state (K L) ≤ (D:ℂ) • state (H (z L) L) ∧
      state (H (z L) L) ≤ (D:ℂ) • state (K L) := by
    filter_upwards [hk,hb] with L hK hl
    have hF := half_comparison _ _ hl.bound
    exact relative_bound (half_sq hK) (half_sq (hh _ _))
      (partition_pos hK) (partition_pos (hh _ _)) (relative_boundary _ _ hF.1 hF.2)
  obtain ⟨δ,hδ,hq⟩ := Bond.poly_lower_mass (H:=fun L => H (z L) L) hpoly hD
    (hcomp.mono fun _ hL => hL.2)
  refine linear_regular (z:=z) (x:=x) hd ha hr' hy h hne hη hv hg hρ hD.le hδ hq ?_
    ho hu (fun L => boltzmann_nonneg _) (fun L => sum_boltzmann _) hx hf hr
  filter_upwards [hk,hcomp,hp,he] with L hK hL hP hE
  rw [root_eq _ (hh _ _)]
  have hcond := conditional hK hP hE (hx L)
  rw [boltzmann_shift] at hcond
  exact Matrix.le_iff.mp (hcond.trans hL.1)

#print axioms regular_conditioned

open Product.PassNorm

theorem last_conditioned {α : ℝ} {q : ℕ} {c : ℕ → ℝ} {b : Bool} {r y : T → ℝ}
    {a : ℂ → Weight M} {W : ℝ} {w : ℂ → ℂ}
    (ha : (M+2:ℝ)*α = q*Real.pi)
    (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b α (y t)) (hne : ∀ t, r t ≠ 0)
    (hc : ∀ n, Continuous fun s => H s n)
    (hh : ∀ s n, IsSelfAdjoint (H s n))
    (hcut : ∀ s o n k, LocalCut (splitExponent o (H s n) (H s k)) (H s (n+k)) C)
    (ht : ∀ s o k, 0 < k → Clustering (H s) o k)
    (hk : ∀ᶠ L in atTop, IsSelfAdjoint (K L))
    (hb : ∀ᶠ L in atTop, LocalCut (H (z L) L) (K L) B)
    (hpoly : ∃ a : ℝ, 0 < a ∧ ∀ᶠ L in atTop,
      a ≤ mass (m L) (H (z L) L) * ((L:ℝ)+1))
    (hp : ∀ᶠ L in atTop, sector L (m L) = ∑ i, ket (x L i))
    (he : ∀ᶠ L in atTop, ∀ i, K L *ᵥ ofLp (x L i) = ((e L i + c L : ℝ):ℂ) • ofLp (x L i))
    (hx : ∀ L i, ‖x L i‖ = 1)
    (ho : IsOpen U)
    (hw : ∀ s : U, w s = point (M+1) b α (r (u s)) (y (u s)))
    (hW : 0 ≤ W) (hwgt : ∀ z ∈ U, ∀ i j, ‖a z i j‖ ≤ W)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (heig : ∀ᶠ L in atTop, ∀ s ∈ U, ∀ i,
      op (lastMatrix L (anisotropy α) (w s) (a s)) (x L i) = P L i s • x L i) :
    ∃ γ : ℝ, Control (fun L => boltzmann (e L)) P U γ := by
  obtain ⟨A,hA,hleft⟩ := Terminal.row_bound ha hr hy h hne
  obtain ⟨B',γ,hB,hγ,hright⟩ := terminal_chain ha hr hy h hne hc hh hcut ht
  let D := (Real.exp (uniformCost B/2)^2)^2
  have hD : 0 < D := by unfold D; positivity
  have hcomp : ∀ᶠ L in atTop, state (K L) ≤ (D:ℂ) • state (H (z L) L) ∧
      state (H (z L) L) ≤ (D:ℂ) • state (K L) := by
    filter_upwards [hk,hb] with L hK hl
    have hF := half_comparison _ _ hl.bound
    exact relative_bound (half_sq hK) (half_sq (hh _ _))
      (partition_pos hK) (partition_pos (hh _ _)) (relative_boundary _ _ hF.1 hF.2)
  obtain ⟨δ,hδ,hq⟩ := Bond.poly_lower_mass (H:=fun L => H (z L) L) hpoly hD
    (hcomp.mono fun _ hL => hL.2)
  refine ⟨γ/2,last_control (η:=fun _ => anisotropy α) (B:=Real.sqrt (D/δ)*B') ho
    (fun L => boltzmann_nonneg _) (fun L => sum_boltzmann _) hx hA.le
    (by positivity) hW hγ hf heig hwgt ?_ ?_⟩
  · refine Eventually.of_forall fun L s hs i j => ?_
    rw [hw ⟨s,hs⟩]
    exact hleft (u ⟨s,hs⟩) L _ i j
  filter_upwards [hk,hcomp,hq,hp,he] with L hK hL hq' hP hE
  have hcond := conditional hK hP hE (hx L)
  rw [boltzmann_shift] at hcond
  have hpos := Matrix.le_iff.mp (hcond.trans hL.1)
  rw [← root_eq _ (hh _ _)] at hpos
  intro s hs i j
  rw [hw ⟨s,hs⟩]
  exact linear_moment hD.le hδ hq'.1 hq'.2 hpos
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (hright (u ⟨s,hs⟩) (z L) L false i j))

theorem cycle_conditioned {X : ∀ L, I L → ℂ → ℂ}
    {d : T → Data (M+1) (M+1)} {ω : ∀ L, I L → ℂ} {f g : T → ℂ}
    {α : ℝ} {q : ℕ} {c : ℕ → ℝ} {b : Bool} {r y : T → ℝ}
    {a : ℂ → Weight M} {W : ℝ} {w : ℂ → ℂ}
    (ha : (M+2:ℝ)*α = q*Real.pi)
    (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b α (y t)) (hne : ∀ t, r t ≠ 0)
    (hc : ∀ n, Continuous fun s => H s n)
    (hh : ∀ s n, IsSelfAdjoint (H s n))
    (hcut : ∀ s o n k, LocalCut (splitExponent o (H s n) (H s k)) (H s (n+k)) C)
    (ht : ∀ s o k, 0 < k → Clustering (H s) o k)
    (hk : ∀ᶠ L in atTop, IsSelfAdjoint (K L))
    (hb : ∀ᶠ L in atTop, LocalCut (H (z L) L) (K L) B)
    (hpoly : ∃ a : ℝ, 0 < a ∧ ∀ᶠ L in atTop,
      a ≤ mass (m L) (H (z L) L) * ((L:ℝ)+1))
    (hp : ∀ᶠ L in atTop, sector L (m L) = ∑ i, ket (x L i))
    (he : ∀ᶠ L in atTop, ∀ i, K L *ᵥ ofLp (x L i) = ((e L i + c L : ℝ):ℂ) • ofLp (x L i))
    (hx : ∀ L i, ‖x L i‖ = 1)
    (ho : IsOpen U)
    (hw : ∀ s : U, w s = point (M+1) b α (r (u s)) (y (u s)))
    (hW : 0 ≤ W) (hwgt : ∀ z ∈ U, ∀ i j, ‖a z i j‖ ≤ W)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (X L i) U)
    (heig : ∀ᶠ L in atTop, ∀ s ∈ U, ∀ i,
      op (lastMatrix L (anisotropy α) (w s) (a s)) (x L i) = X L i s • x L i)
    (hd : Data.Family d) (hu : Continuous u)
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (hη : ∀ t, (d t).η = anisotropy α)
    (hv : ∀ t, (d t).v = point (M+1) b α (r t) (y t))
    (hn : Continuous f) (hm : Continuous g) (hz : ∀ t, g t ≠ 0)
    (hω : ∀ L i, ω L i ^ 2 = 1)
    (hP : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hcyc : ∀ᶠ L in atTop, ∀ i, Dense {s : U |
      (d (u s)).Cycle (x L i) (P L i s) (X L i s) (ω L i) (f (u s) / g (u s))}) :
    ∃ γ : ℝ, Control (fun L => boltzmann (e L)) X U γ ∧
      Control (fun L => boltzmann (e L)) (fun L i s => P L i s - 1) U γ := by
  obtain ⟨γ,hX⟩ := last_conditioned ha hr hy h hne hc hh hcut ht hk hb hpoly
    hp he hx ho hw hW hwgt hf heig
  exact ⟨γ,hX,cycle_interior hd hg (α:=fun _ => α) continuous_const hr hy h hne hη hv
    ho hu hn hm hz (fun L => boltzmann_nonneg _) hx hω hX
    (hf.mono fun L hL i => (hL i).continuousOn) hP hcyc⟩

#print axioms cycle_conditioned
#print axioms last_conditioned
end XXZ.AnnalsGibbs.Gibbs
end
