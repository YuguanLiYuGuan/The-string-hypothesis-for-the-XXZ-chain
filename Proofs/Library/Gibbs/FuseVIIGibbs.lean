import AnnalsGibbs.EControlVII
import AnnalsGibbs.FuseVIIFamily

/-! Proposition 3.2 for the open chain, in the spectral coordinate v.
The hypothesis on fusion is a matrix identity on the full spin space,
independent of the sector, the basis, the temperature and the sample. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy Filter
open Step61.Site.Fusion.Spin.MetricForm.Line Product.PassNorm
set_option maxHeartbeats 550000

abbrev Bases (m : ℕ → ℕ) := ∀ L, SectorBasis (Sector L (m L)) L (m L)
abbrev Values (m : ℕ → ℕ) := ∀ L, Sector L (m L) → ℂ → ℂ

variable (e : Ends) {m : ℕ → ℕ}

def Lines (B : Bases m) (τ : Values m) : Prop :=
  ∀ L i, e.Eigen L (liftVector (B L i)) (τ L i) ∧
    (∀ v, AnalyticAt ℂ (τ L i) v) ∧
    ∃ c, (Q.openEnds L (m L) Complex.sinh Complex.cosh (τ L i) e.η e.plus e.minus).RealSolution c

theorem lines (m : ℕ → ℕ) : ∃ B : Bases m, ∃ τ : Values m, e.Lines B τ := by
  choose B τ h using fun L => Open.open_gibbs_basis (m L) (List.nodup_finRange L)
    (fun j => List.mem_finRange j) e.α e.plus e.minus
  exact ⟨B,τ,fun L i => ((h L).2 i).2⟩

def prob (coupling : ℝ) (B : Bases m) (L : ℕ) :=
  boltzmann (fun i => -coupling * meanEnergy e.α e.plus e.minus (liftVector (B L i)))

theorem coordinates : e.η = anisotropy e.α := mul_comm _ _

theorem joint {B : Bases m} {τ : Values m} (h : e.Lines B τ) :
    ∀ᶠ L in atTop, ∀ i, OpenEigen e.α e.plus e.minus L (liftVector (B L i)) :=
  Eventually.of_forall fun L i v => ⟨τ L i v,(h L i).1 v⟩

variable {T : Type} [TopologicalSpace T] [CompactSpace T] {M : ℕ}
  {b : Bool} {r y : T → ℝ} {U : Set ℂ} {w : U → T}

def strip (M : ℕ) (b : Bool) (r y : T → ℝ) (t : T) := point (M+1) b e.α (r t) (y t)

omit [CompactSpace T] in
theorem strip_continuous (M : ℕ) (b : Bool) (hr : Continuous r) (hy : Continuous y) :
    Continuous (e.strip M b r y) := by unfold strip point; fun_prop

omit [TopologicalSpace T] [CompactSpace T] in
theorem strip_ne (M : ℕ) (b : Bool) (y : T → ℝ) (hr : ∀ t, r t ≠ 0) (t : T) :
    (e.strip M b r y t).re ≠ 0 := by
  rw [strip,point_re]
  exact div_ne_zero (hr t) two_ne_zero

theorem ordinary_open (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hη : Complex.sinh e.η ≠ 0) (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b e.α (y t)) (hne : ∀ t, r t ≠ 0)
    (ho : IsOpen U) (hw : Continuous w) (hv : ∀ z : U, e.strip M b r y (w z) = z)
    (hs : ∀ᶠ L in atTop, ∀ z ∈ U, e.Hierarchy L (M+2) z) :
    ∃ B : Bases m, ∃ τ : Values m, e.Lines B τ ∧ ∃ γ : ℝ,
      Control (e.prob coupling B) (fun L i z => e.P L (M+2) (τ L i) z - 1) U γ := by
  let : ∀ L, Nonempty (Sector L (m L)) := fun L => sector_index_nonempty (hm L)
  obtain ⟨B,τ,hB⟩ := e.lines m
  have hc := e.strip_continuous M b hr hy
  have hn := e.strip_ne M b y hne
  have hz (v : ℂ) (hU : v ∈ U) : v.re ≠ 0 := by
    have ha := hn (w ⟨v,hU⟩)
    rwa [hv] at ha
  refine ⟨B,τ,hB,ordinary_open_interior (coupling:=coupling) (eigen:=B)
    (P:=fun L i => e.P L (M+2) (τ L i)) (e.family _ hc hn hη M (M+2) (M+2)) hr hy h hne
    (fun _ => e.coordinates) (fun _ => rfl) (fun _ => rfl) hint (e.joint hB) ho hw
    (Eventually.of_forall fun L i => e.P_holomorphic hz (hB L i).2.1 L (M+2)) ?_⟩
  filter_upwards [hs] with L hL i
  obtain ⟨c,hq⟩ := (hB L i).2.2
  simp only [hv]
  exact e.regular ho hz (hB L i).1 hq hL

theorem terminal_open {q : ℕ} (hp : (M+2:ℝ)*e.α = q*Real.pi)
    (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hη : Complex.sinh e.η ≠ 0) (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b e.α (y t)) (hne : ∀ t, r t ≠ 0)
    (ho : IsOpen U) (hw : Continuous w) (hv : ∀ z : U, e.strip M b r y (w z) = z)
    (hs : ∀ᶠ L in atTop, ∀ z ∈ U, e.Hierarchy L (M+2) z) :
    ∃ B : Bases m, ∃ τ : Values m, e.Lines B τ ∧ ∃ γ : ℝ,
      Control (e.prob coupling B) (fun L i => e.X L M (τ L i)) U γ ∧
      Control (e.prob coupling B) (fun L i z => e.P L (M+2) (τ L i) z - 1) U γ := by
  let : ∀ L, Nonempty (Sector L (m L)) := fun L => sector_index_nonempty (hm L)
  obtain ⟨B,τ,hB⟩ := e.lines m
  have hc := e.strip_continuous M b hr hy
  have hn := e.strip_ne M b y hne
  have hz (v : ℂ) (hU : v ∈ U) : v.re ≠ 0 := by
    have ha := hn (w ⟨v,hU⟩)
    rwa [hv] at ha
  obtain ⟨W,hW,hWt⟩ := e.short_bound _ hc hn M
  refine ⟨B,τ,hB,terminal_open_interior (coupling:=coupling) (eigen:=B)
    (P:=fun L i => e.P L (M+2) (τ L i)) (X:=fun L i => e.X L M (τ L i))
    (ω:=fun _ _ => 1) (w:=id) (u:=w) (a:=e.short M)
    hp hr hy h hne hint (e.joint hB) ho (fun z => (hv z).symm) hW ?_
    (Eventually.of_forall fun L i => e.X_holomorphic hz (hB L i).2.1 L M) ?_
    (e.family _ hc hn hη (M+1) (M+1) (M+2)) hw (fun _ => rfl) (fun _ => e.coordinates)
    (fun _ => rfl) (e.coeff_continuous _ hc hn 0) (e.coeff_continuous _ hc hn (M+2))
    (fun t => e.coeff_ne (hn t) _) (fun _ _ => one_pow _)
    (Eventually.of_forall fun L i => e.P_holomorphic hz (hB L i).2.1 L (M+2)) ?_⟩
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

#print axioms lines
#print axioms ordinary_open
#print axioms terminal_open
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
