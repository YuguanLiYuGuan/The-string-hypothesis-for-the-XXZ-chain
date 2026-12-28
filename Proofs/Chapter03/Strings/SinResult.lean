import StringsIX.SinGibbs
import StringsIX.SinNorm
import StringsIX.OpBasis
import AnnalsGibbs.PVIIIPhysical

/-! Proposition 3.2 for the open chain with sine weights. The physical basis
does not depend on the fusion level or the compact set. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
open Matrix Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy Filter WithLp
open Ends (Bases Values)
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 690000
variable (e : SineEnds) {m : ℕ → ℕ}

def start (M : ℕ) (ζ : ℂ) := (ζ * (-Complex.I) - (M+2:ℂ)*e.t)/2
def domain := {ζ : ℂ | Real.sin ζ.re ≠ 0 ∧ |ζ.im| < e.t}
def height (M : ℕ) (v : ℂ) := 2*v.re + (M+2:ℝ)*e.t
def valid (M : ℕ) := {v : ℂ | Real.sin (2*v.im) ≠ 0 ∧ |e.height M v| < e.t}

theorem in_strip (M : ℕ) (ζ : ℂ) : e.start M ζ ∈ e.valid M ↔ ζ ∈ e.domain := by
  have hi : 2*(e.start M ζ).im = -ζ.re := by simp [start,Complex.div_ofNat_im]; ring
  have hr : e.height M (e.start M ζ) = ζ.im := by simp [height,start,Complex.div_ofNat_re]; ring
  simp only [valid,domain,Set.mem_ofPred_eq,hi,hr,Real.sin_neg,neg_ne_zero]

theorem recover (M : ℕ) (v : ℂ) : Product.Sine.pt (M+1) e.t (-(2*v.im)) (e.height M v) = v := by
  unfold Product.Sine.pt height
  push_cast
  apply Complex.ext <;> simp [Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring

theorem on_set {B : Bases m} {τ : Values m} (hB : e.AllLevels B τ)
    (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m) (ht : 0 < e.t)
    (M : ℕ) {T : Type} [TopologicalSpace T] [CompactSpace T] {r y : T → ℝ}
    (hr : Continuous r) (hy : Continuous y)
    (hd : ∀ t, |y t| < e.t) (hne : ∀ t, Real.sin (r t) ≠ 0)
    {U : Set ℂ} {w : U → T} (ho : IsOpen U) (hw : Continuous w)
    (hv : ∀ v : U, e.strip M r y (w v) = v) :
    ∃ γ : ℝ, Control (e.prob coupling B)
      (fun L i v => e.P L (M+2) (τ L i) v - 1) U γ := by
  have hz (v : ℂ) (hU : v ∈ U) : Real.sin (2*v.im) ≠ 0 := by
    have ha : Real.sin (2*(e.strip M r y (w ⟨v,hU⟩)).im) ≠ 0 :=
      e.point_ne (M+1) _ (hne (w ⟨v,hU⟩))
    rwa [hv] at ha
  have hh (s : T) : Real.sin (r s/2) ≠ 0 :=
    Reorder.Sine.sin_half (by rw [show 2*(r s /2) = r s by ring]; exact hne s)
  have hp := e.family _ (e.strip_continuous M hr hy)
    (fun s => e.point_ne (M+1) (y s) (hne s)) ht M (M+2) (M+2)
  have hD : ∀ᶠ L in atTop, ∀ i, Dense {z : U |
      (e.data M (M+2) (M+2) (e.strip M r y (w z))).Regular (liftVector (B L i))
        (e.P L (M+2) (τ L i) z)} := by
    refine Eventually.of_forall fun L i => ?_
    obtain ⟨c,hq⟩ := (hB.1 L i).2.2
    simp only [hv]
    exact e.regular ho hz (hB.1 L i).1 hq
      (fun v hV => e.hierarchy (hz v hV) _ _)
  let : ∀ L, Nonempty (Sector L (m L)) := fun L => sector_index_nonempty (hm L)
  exact Gibbs.Bond.sine_interior (coupling:=coupling) (eigen:=B)
    (φ:=fun _ => 0) (periodic:=false) (Δ:=Real.cosh e.t) (gL:=e.plus) (gR:=e.minus)
    (energy:=fun L i => e.meanEnergy (liftVector (B L i))) (M:=M) (U:=U)
    (u:=w) (α:=e.t) (r:=r) (y:=y)
    (P:=fun L i => e.P L (M+2) (τ L i)) hp ht hr hy hd hh (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hint hB.2.1 ho hw
    (Eventually.of_forall fun L i => e.P_holomorphic hz (hB.1 L i).2.1 L (M+2)) hD

theorem strip_control {B : Bases m} {τ : Values m} (hB : e.AllLevels B τ)
    (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m) (ht : 0 < e.t)
    (M : ℕ) (K : Set ℂ) (hk : IsCompact K) (hs : K ⊆ e.valid M) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ e.valid M ∧
      (∃ C : ℝ, ∀ ζ ∈ V, ∀ L, ‖e.pMatrix L M ζ‖ ≤ C) ∧
      ∃ γ : ℝ, Control (e.prob coupling B)
        (fun L i ζ => e.P L (M+2) (τ L i) ζ - 1) V γ := by
  have hV : IsOpen (e.valid M) :=
    (isOpen_ne_fun (show Continuous (fun v : ℂ => Real.sin (2*v.im)) by fun_prop)
      continuous_const).inter
      (isOpen_lt (show Continuous (fun v => |e.height M v|) by unfold height; fun_prop)
        continuous_const)
  obtain ⟨W,hw,hk',hs'⟩ := exists_compact_between hk hV hs
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let r := fun s : W => -(2*s.val.im)
  let y := fun s : W => e.height M s.val
  let w : interior W → W := Set.inclusion interior_subset
  have hw' : Continuous w := continuous_subtype_val.subtype_mk _
  have hv (v : interior W) : e.strip M r y (w v) = v := e.recover M v
  have hr : Continuous r := by unfold r; fun_prop
  have hy : Continuous y := by unfold y height; fun_prop
  have hne (s : W) : Real.sin (r s) ≠ 0 := by
    simpa [r] using (hs' s.property).1
  have hd (s : W) : |y s| < e.t := (hs' s.property).2
  obtain ⟨C,hC⟩ := e.operator_bound (M:=M) ht hr hy hd hne
  refine ⟨interior W,isOpen_interior,hk',interior_subset.trans hs',⟨C,?_⟩,?_⟩
  · intro ζ hζ L
    have H := hC (w ⟨ζ,hζ⟩) L
    rw [hv] at H
    exact H
  exact e.on_set hB coupling hm hint ht M hr hy hd hne isOpen_interior hw' hv

theorem compact_basis {B : Bases m} {τ : Values m} (hB : e.AllLevels B τ)
    (J h β : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m) (ht : 0 < e.t)
    (M : ℕ) (K : Set ℂ) (hk : IsCompact K) (hs : K ⊆ e.domain) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ e.domain ∧
      (∃ C : ℝ, ∀ ζ ∈ V, ∀ L, ‖e.pMatrix L M (e.start M ζ)‖ ≤ C) ∧
      ∃ γ : ℝ, Control (e.probabilityH J h β B)
        (fun L i ζ => e.P L (M+2) (τ L i) (e.start M ζ) - 1) V γ := by
  rw [e.probabilityH_eq J h β B]
  have hg : Continuous (e.start M) := by unfold start; fun_prop
  obtain ⟨U,ho,hku,hu,⟨C,hC⟩,γ,hγ⟩ := e.strip_control hB (-J*β/2) hm hint ht M _
    (hk.image hg) (Set.image_subset_iff.mpr fun ζ hz => (e.in_strip M ζ).mpr (hs hz))
  refine ⟨e.start M ⁻¹' U,ho.preimage hg,Set.image_subset_iff.mp hku,
    fun ζ hz => (e.in_strip M ζ).mp (hu hz),⟨C,fun _ hz => hC _ hz⟩,?_⟩
  have ha := Twisted.pullback (p:=e.prob (-J*β/2) B)
    (f:=fun L i v => e.P L (M+2) (τ L i) v - 1) hg hγ
  exact ⟨γ,ha⟩

theorem all_strips (m : ℕ → ℕ) (ht : 0 < e.t) :
    ∃ B : Bases m, ∃ f : Values m, e.SineLines B f ∧
      e.AllLevels B (fun L i => rescale L (f L i)) ∧
      ∀ J h β : ℝ, J ≠ 0 →
      (∀ᶠ L in atTop, ∀ i,
        hamiltonian J h (J*e.plus) (J*e.minus) (Real.cosh e.t) 0 false L *ᵥ
          (liftVector (B L i)).ofLp =
        (e.trueEnergy J h B L i : ℂ) • (liftVector (B L i)).ofLp) ∧
      ((∀ L, m L ≤ L) → Gibbs.Bond.Interior m →
      ∀ M : ℕ, ∀ K : Set ℂ, IsCompact K → K ⊆ e.domain →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ e.domain ∧
        (∃ C : ℝ, ∀ ζ ∈ V, ∀ L, ‖e.pMatrix L M (e.start M ζ)‖ ≤ C) ∧
        ∃ γ : ℝ, Control (e.probabilityH J h β B)
          (fun L i ζ => e.P L (M+2) (rescale L (f L i)) (e.start M ζ) - 1) V γ) := by
  obtain ⟨B,f,hf,hB⟩ := e.sine_all_levels m ht
  exact ⟨B,f,hf,hB,fun J h β hJ => ⟨e.physical_action hB hJ h,
    fun hm hint => e.compact_basis hB J h β hm hint ht⟩⟩

#print axioms compact_basis
#print axioms all_strips
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
end
