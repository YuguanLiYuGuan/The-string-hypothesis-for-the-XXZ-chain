import AnnalsGibbs.FuseVIIGibbs
import AnnalsGibbs.FuseVIINormalize

/-! The operator p_D is the product with two equal auxiliary
dimensions D. The unequal pair used at ordinary levels computes
p_D - 1 on a common eigenvector. The operator norm bound below uses
the equal pair and holds even without a spectral hypothesis. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA.Energy Filter
open Step61.Site.Fusion.Spin.MetricForm.Line Product.PassNorm
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 650000

variable (e : Ends) {M L : ℕ} {v : ℂ} {x : State L} {τ : ℂ → ℂ}

def pMatrix (L M : ℕ) (v : ℂ) :=
  (e.data (M+1) (M+1) (M+2) v).normalizedProduct L

theorem p_eigen (hv : v.re ≠ 0) (hx : e.Eigen L x τ) (hs : e.Hierarchy L (M+2) v) :
    op (e.pMatrix L M v) x = e.P L (M+2) τ v • x := by
  have h₁ := e.fused_eigen hv hx 1 (M+1) (e.initial hv L 1)
    (fun j hj => hs 1 le_rfl j (by omega))
  have h₀ := e.fused_eigen hv hx 0 (M+1) (e.initial hv L 0)
    (fun j hj => hs 0 (by omega) j (by omega))
  rw [fused,e.u_succ,e.u_zero] at h₁
  rw [fused,e.u_zero] at h₀
  rw [P,mul_comm (e.spec L τ v 0 _)]
  exact Data.eigen (e.product (M+1) (M+1) (M+1) L v) h₁ h₀

variable {T : Type} [TopologicalSpace T] [CompactSpace T] {b : Bool} {r y : T → ℝ}
  {U : Set ℂ} {w : U → T} {m : ℕ → ℕ}

theorem operator_bound (hη : Complex.sinh e.η ≠ 0) (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b e.α (y t)) (hne : ∀ t, r t ≠ 0) :
    ∃ K : ℝ, ∀ t L, ‖e.pMatrix L M (e.strip M b r y t)‖ ≤ K := by
  have hc := e.strip_continuous M b hr hy
  have hn := e.strip_ne M b y hne
  exact interior_product (a:=fun _ => e.α)
    (e.family _ hc hn hη (M+1) (M+1) (M+2)) (fun _ => rfl)
    continuous_const hr hy h hne (fun _ => e.coordinates) (fun _ => rfl)

theorem ordinary_bound (hη : Complex.sinh e.η ≠ 0) (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b e.α (y t)) (hne : ∀ t, r t ≠ 0) :
    ∃ K : ℝ, ∀ t L, ‖e.pMatrix L M (e.strip M b r y t)‖ ≤ K :=
  e.operator_bound hη hr hy (fun t => ⟨Nat.succ_pos _,(h t).positive,(h t).shifted⟩) hne

omit [CompactSpace T] [TopologicalSpace T] in
theorem hierarchy_on (hne : ∀ t, r t ≠ 0) (hv : ∀ z : U, e.strip M b r y (w z) = z)
    (hs : ∀ᶠ L in atTop, ∀ z ∈ U, e.SymmetricFusion L (M+2) z) :
    ∀ᶠ L in atTop, ∀ z ∈ U, e.Hierarchy L (M+2) z := by
  filter_upwards [hs] with L hL z hz
  have hn := e.strip_ne M b y hne (w ⟨z,hz⟩)
  rw [hv] at hn
  exact e.of_symmetric hn (hL z hz)

def Realization (U : Set ℂ) (M : ℕ) (B : Bases m) (τ : Values m) : Prop :=
  e.Lines B τ ∧ ∀ᶠ L in atTop, ∀ z ∈ U, ∀ i,
    op (e.pMatrix L M z) (liftVector (B L i)) = e.P L (M+2) (τ L i) z • liftVector (B L i)

omit [CompactSpace T] [TopologicalSpace T] in
theorem realization {B : Bases m} {τ : Values m}
    (hne : ∀ t, r t ≠ 0) (hv : ∀ z : U, e.strip M b r y (w z) = z)
    (hs : ∀ᶠ L in atTop, ∀ z ∈ U, e.Hierarchy L (M+2) z) (hB : e.Lines B τ) :
    e.Realization U M B τ := by
  refine ⟨hB,?_⟩
  filter_upwards [hs] with L hL z hz i
  have hn := e.strip_ne M b y hne (w ⟨z,hz⟩)
  rw [hv] at hn
  exact e.p_eigen hn (hB L i).1 (hL z hz)

theorem ordinary (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hη : Complex.sinh e.η ≠ 0) (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b e.α (y t)) (hne : ∀ t, r t ≠ 0)
    (ho : IsOpen U) (hw : Continuous w) (hv : ∀ z : U, e.strip M b r y (w z) = z)
    (hs : ∀ᶠ L in atTop, ∀ z ∈ U, e.SymmetricFusion L (M+2) z) :
    (∃ K : ℝ, ∀ t L, ‖e.pMatrix L M (e.strip M b r y t)‖ ≤ K) ∧
      ∃ B : Bases m, ∃ τ : Values m, e.Realization U M B τ ∧ ∃ γ : ℝ,
        Control (e.prob coupling B) (fun L i z => e.P L (M+2) (τ L i) z - 1) U γ := by
  have hs' := e.hierarchy_on hne hv hs
  obtain ⟨B,τ,hB,hC⟩ := e.ordinary_open coupling hm hint hη hr hy h hne ho hw hv hs'
  exact ⟨e.ordinary_bound hη hr hy h hne,B,τ,e.realization hne hv hs' hB,hC⟩

theorem terminal {q : ℕ} (hp : (M+2:ℝ)*e.α = q*Real.pi)
    (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hη : Complex.sinh e.η ≠ 0) (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b e.α (y t)) (hne : ∀ t, r t ≠ 0)
    (ho : IsOpen U) (hw : Continuous w) (hv : ∀ z : U, e.strip M b r y (w z) = z)
    (hs : ∀ᶠ L in atTop, ∀ z ∈ U, e.SymmetricFusion L (M+2) z) :
    (∃ K : ℝ, ∀ t L, ‖e.pMatrix L M (e.strip M b r y t)‖ ≤ K) ∧
      ∃ B : Bases m, ∃ τ : Values m, e.Realization U M B τ ∧ ∃ γ : ℝ,
        Control (e.prob coupling B) (fun L i => e.X L M (τ L i)) U γ ∧
        Control (e.prob coupling B) (fun L i z => e.P L (M+2) (τ L i) z - 1) U γ := by
  have hs' := e.hierarchy_on hne hv hs
  obtain ⟨B,τ,hB,hC⟩ := e.terminal_open hp coupling hm hint hη hr hy h hne ho hw hv hs'
  exact ⟨e.operator_bound hη hr hy h hne,B,τ,e.realization hne hv hs' hB,hC⟩

#print axioms p_eigen
#print axioms operator_bound
#print axioms ordinary_bound
#print axioms ordinary
#print axioms terminal
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
