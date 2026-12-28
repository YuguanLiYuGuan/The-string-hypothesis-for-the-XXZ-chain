import AnnalsGibbs.OVIIIFinal

/-! Fixed basis version of the estimates in FuseVIIGibbs. Derive the
matrix input at each point for the same two end fields. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy Filter WithLp
open Step61.Site.Fusion.Spin.MetricForm.Line Product.PassNorm
set_option maxHeartbeats 740000

variable (e : Ends) {m : ℕ → ℕ}
variable {T : Type} [TopologicalSpace T] [CompactSpace T] {M : ℕ}
  {b : Bool} {r y : T → ℝ} {U : Set ℂ} {w : U → T}

theorem for_basis (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hη : Complex.sinh e.η ≠ 0) (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b e.α (y t)) (hne : ∀ t, r t ≠ 0)
    (ho : IsOpen U) (hw : Continuous w) (hv : ∀ z : U, e.strip M b r y (w z) = z)
    {B : Bases m} {τ : Values m} (hB : e.Lines B τ) :
    ∃ γ : ℝ,
      Control (e.prob coupling B) (fun L i z => e.P L (M+2) (τ L i) z - 1) U γ := by
  let : ∀ L, Nonempty (Sector L (m L)) := fun L => sector_index_nonempty (hm L)
  have hc := e.strip_continuous M b hr hy
  have hn := e.strip_ne M b y hne
  have hz (v : ℂ) (hU : v ∈ U) : v.re ≠ 0 := by
    have ha := hn (w ⟨v,hU⟩)
    rwa [hv] at ha
  have hs : ∀ᶠ L in atTop, ∀ z ∈ U, e.Hierarchy L (M+2) z :=
    e.hierarchy_on hne hv (e.strip_fusion hne hv)
  refine ordinary_open_interior (coupling:=coupling) (eigen:=B)
    (P:=fun L i => e.P L (M+2) (τ L i)) (e.family _ hc hn hη M (M+2) (M+2)) hr hy h hne
    (fun _ => e.coordinates) (fun _ => rfl) (fun _ => rfl) hint (e.joint hB) ho hw
    (Eventually.of_forall fun L i => e.P_holomorphic hz (hB L i).2.1 L (M+2)) ?_
  filter_upwards [hs] with L hL i
  obtain ⟨c,hq⟩ := (hB L i).2.2
  simp only [hv]
  exact e.regular ho hz (hB L i).1 hq hL

theorem last_for_basis {q : ℕ} (hp : (M+2:ℝ)*e.α = q*Real.pi)
    (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hη : Complex.sinh e.η ≠ 0) (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b e.α (y t)) (hne : ∀ t, r t ≠ 0)
    (ho : IsOpen U) (hw : Continuous w) (hv : ∀ z : U, e.strip M b r y (w z) = z)
    {B : Bases m} {τ : Values m} (hB : e.Lines B τ) :
    ∃ γ : ℝ,
      Control (e.prob coupling B) (fun L i => e.X L M (τ L i)) U γ ∧
      Control (e.prob coupling B) (fun L i z => e.P L (M+2) (τ L i) z - 1) U γ := by
  let : ∀ L, Nonempty (Sector L (m L)) := fun L => sector_index_nonempty (hm L)
  have hc := e.strip_continuous M b hr hy
  have hn := e.strip_ne M b y hne
  have hz (v : ℂ) (hU : v ∈ U) : v.re ≠ 0 := by
    have ha := hn (w ⟨v,hU⟩)
    rwa [hv] at ha
  obtain ⟨W,hW,hWt⟩ := e.short_bound _ hc hn M
  have hs : ∀ᶠ L in atTop, ∀ z ∈ U, e.Hierarchy L (M+2) z :=
    e.hierarchy_on hne hv (e.strip_fusion hne hv)
  refine terminal_open_interior (coupling:=coupling) (eigen:=B)
    (P:=fun L i => e.P L (M+2) (τ L i)) (X:=fun L i => e.X L M (τ L i))
    (ω:=fun _ _ => 1) (w:=id) (u:=w) (a:=e.short M)
    hp hr hy h hne hint (e.joint hB) ho (fun z => (hv z).symm) hW ?_
    (Eventually.of_forall fun L i => e.X_holomorphic hz (hB L i).2.1 L M) ?_
    (e.family _ hc hn hη (M+1) (M+1) (M+2)) hw (fun _ => rfl) (fun _ => e.coordinates)
    (fun _ => rfl) (e.coeff_continuous _ hc hn 0) (e.coeff_continuous _ hc hn (M+2))
    (fun t => e.coeff_ne (hn t) _) (fun _ _ => one_pow _)
    (Eventually.of_forall fun L i => e.P_holomorphic hz (hB L i).2.1 L (M+2)) ?_
  · intro z hU i j
    have hw' := hWt (w ⟨z,hU⟩) i j
    rwa [hv] at hw'
  · filter_upwards [hs] with L hL z hU i
    rw [← e.coordinates]
    exact e.short_eigen (hz z hU) (hB L i).1 (hL z hU)
  · filter_upwards [hs] with L hL i
    obtain ⟨c,hq⟩ := (hB L i).2.2
    simp only [hv]
    exact e.cycle (M:=M) (q:=q) (by push_cast; exact hp) ho hz (hB L i).1 hq hL

#print axioms for_basis
#print axioms last_for_basis
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
