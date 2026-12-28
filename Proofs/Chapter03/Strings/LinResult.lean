import StringsIX.LinGibbs
import StringsIX.LinNorm
import StringsIX.OpRatBasis
import StringsIX.RatResult

/-! Open rational case of the compact-strip estimate, uniform over all
lengths at a fixed fusion level. Auxiliary parameters are the same as
for the periodic rational model. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
open Matrix Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy Filter WithLp
open Ends (Bases Values)
open Twisted.Linear (domain)
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 900000
variable (e : RatEnds) {m : ℕ → ℕ}

def height (M : ℕ) (v : ℂ) := 2*v.im + (M+2:ℝ)
def valid (M : ℕ) := {v : ℂ | v.re ≠ 0 ∧ |height M v| < 1}

theorem in_strip (M : ℕ) (ζ : ℂ) : Twisted.Linear.start M ζ ∈ valid M ↔ ζ ∈ domain := by
  have hi : (Twisted.Linear.start M ζ).re = ζ.re / 2 := by simp [Twisted.Linear.start,Complex.div_ofNat_re]
  have hr : height M (Twisted.Linear.start M ζ) = ζ.im := by simp [height,Twisted.Linear.start,Complex.div_ofNat_im]; ring
  simp [valid,domain,hi,hr]

theorem recover (M : ℕ) (v : ℂ) : Product.Rational.pt (M+1) (2*v.re) (height M v) = v := by
  unfold Product.Rational.pt height
  push_cast
  apply Complex.ext <;> simp [Complex.div_ofNat_re,Complex.div_ofNat_im] ; ring

theorem on_set {B : Bases m} {τ : Values m} (hB : e.AllLevels B τ)
    (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m) 
    (M : ℕ) {T : Type} [TopologicalSpace T] [CompactSpace T] {r y : T → ℝ}
    (hr : Continuous r) (hy : Continuous y)
    (hd : ∀ t, |y t| < 1) (hne : ∀ t, r t ≠ 0)
    {U : Set ℂ} {w : U → T} (ho : IsOpen U) (hw : Continuous w)
    (hv : ∀ v : U, e.strip M r y (w v) = v) :
    ∃ γ : ℝ, Control (e.prob coupling B)
      (fun L i v => e.P L (M+2) (τ L i) v - 1) U γ := by
  have hz (v : ℂ) (hU : v ∈ U) : v.re ≠ 0 := by
    have ha : (e.strip M r y (w ⟨v,hU⟩)).re ≠ 0 := by
      simp [strip, Product.Rational.pt,Complex.div_ofNat_re,hne]
    rwa [hv] at ha
  let : ∀ L, Nonempty (Sector L (m L)) := fun L => sector_index_nonempty (hm L)
  exact Gibbs.Bond.rat_open_interior (coupling:=coupling) (eigen:=B)
    (φ:=fun _ => 0) (periodic:=false) (Δ:=1) (gL:=e.plus) (gR:=e.minus)
    (energy:=fun L i => e.meanEnergy (liftVector (B L i))) (M:=M) (U:=U)
    (u:=w) (r:=r) (y:=y)
    (P:=fun L i => e.P L (M+2) (τ L i)) e hr hy hd hne hv hint hB.2.1 ho hw
    (Eventually.of_forall fun L i => e.P_holomorphic hz (hB.1 L i).2.1 L (M+2))
    (Eventually.of_forall fun L i v hv' => e.remainder_action (hz v hv') (hB.1 L i).1)

theorem strip_control {B : Bases m} {τ : Values m} (hB : e.AllLevels B τ)
    (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m) 
    (M : ℕ) (K : Set ℂ) (hk : IsCompact K) (hs : K ⊆ valid M) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ valid M ∧
      (∃ C : ℝ, ∀ ζ ∈ V, ∀ L, ‖e.pMatrix L M ζ‖ ≤ C) ∧
      ∃ γ : ℝ, Control (e.prob coupling B)
        (fun L i ζ => e.P L (M+2) (τ L i) ζ - 1) V γ := by
  have hV : IsOpen (valid M) :=
    (isOpen_ne_fun (show Continuous (fun v : ℂ => v.re) by fun_prop)
      continuous_const).inter
      (isOpen_lt (show Continuous (fun v => |height M v|) by unfold height; fun_prop)
        continuous_const)
  obtain ⟨W,hw,hk',hs'⟩ := exists_compact_between hk hV hs
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let r := fun s : W => 2*s.val.re
  let y := fun s : W => height M s.val
  let w : interior W → W := Set.inclusion interior_subset
  have hw' : Continuous w := continuous_subtype_val.subtype_mk _
  have hv (v : interior W) : e.strip M r y (w v) = v := recover M v
  have hr : Continuous r := by unfold r; fun_prop
  have hy : Continuous y := by unfold y height; fun_prop
  have hne (s : W) : r s ≠ 0 := by
    exact mul_ne_zero two_ne_zero (hs' s.property).1
  have hd (s : W) : |y s| < 1 := (hs' s.property).2
  obtain ⟨C,hC⟩ := e.operator_bound (M:=M) hr hy hd hne
  refine ⟨interior W,isOpen_interior,hk',interior_subset.trans hs',⟨C,?_⟩,?_⟩
  · intro ζ hζ L
    have H := hC (w ⟨ζ,hζ⟩) L
    rw [hv] at H
    exact H
  exact e.on_set hB coupling hm hint M hr hy hd hne isOpen_interior hw' hv

theorem compact_basis {B : Bases m} {τ : Values m} (hB : e.AllLevels B τ)
    (J h β : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m) 
    (M : ℕ) (K : Set ℂ) (hk : IsCompact K) (hs : K ⊆ domain) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ domain ∧
      (∃ C : ℝ, ∀ ζ ∈ V, ∀ L, ‖e.pMatrix L M (Twisted.Linear.start M ζ)‖ ≤ C) ∧
      ∃ γ : ℝ, Control (e.probabilityH J h β B)
        (fun L i ζ => e.P L (M+2) (τ L i) (Twisted.Linear.start M ζ) - 1) V γ := by
  rw [e.probabilityH_eq J h β B]
  have hg : Continuous (Twisted.Linear.start M) := by unfold Twisted.Linear.start; fun_prop
  obtain ⟨U,ho,hku,hu,⟨C,hC⟩,γ,hγ⟩ := e.strip_control hB (-J*β/2) hm hint M _
    (hk.image hg) (Set.image_subset_iff.mpr fun ζ hz => (in_strip M ζ).mpr (hs hz))
  refine ⟨Twisted.Linear.start M ⁻¹' U,ho.preimage hg,Set.image_subset_iff.mp hku,
    fun ζ hz => (in_strip M ζ).mp (hu hz),⟨C,fun _ hz => hC _ hz⟩,?_⟩
  have ha := Twisted.pullback (p:=e.prob (-J*β/2) B)
    (f:=fun L i v => e.P L (M+2) (τ L i) v - 1) hg hγ
  exact ⟨γ,ha⟩

theorem all_strips (m : ℕ → ℕ) :
    ∃ B : Bases m, ∃ f : Values m, e.AllLevels B f ∧
      ∀ J h β : ℝ, J ≠ 0 →
      (∀ᶠ L in atTop, ∀ i,
        hamiltonian J h (J*e.plus) (J*e.minus) 1 0 false L *ᵥ
          (liftVector (B L i)).ofLp =
        (e.trueEnergy J h B L i : ℂ) • (liftVector (B L i)).ofLp) ∧
      ((∀ L, m L ≤ L) → Gibbs.Bond.Interior m →
      ∀ M : ℕ, ∀ K : Set ℂ, IsCompact K → K ⊆ domain →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ domain ∧
        (∃ C : ℝ, ∀ ζ ∈ V, ∀ L, ‖e.pMatrix L M (Twisted.Linear.start M ζ)‖ ≤ C) ∧
        ∃ γ : ℝ, Control (e.probabilityH J h β B)
          (fun L i ζ => e.P L (M+2) (f L i) (Twisted.Linear.start M ζ) - 1) V γ) := by
  obtain ⟨B,f,hB⟩ := e.all_levels m
  exact ⟨B,f,hB,fun J h β hJ => ⟨e.physical_action hB hJ h,
    fun hm hint => e.compact_basis hB J h β hm hint⟩⟩

#print axioms compact_basis
#print axioms all_strips
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
end
