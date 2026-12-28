import AFHAction
import ProofAttainRegimes

/-! Lemma 2.2 and Proposition 2.6 on a common basis, including
the basis obtained as one simultaneous limit of regular data. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Inversion.Reorder Bridge.AxPass Q.Generic Q.Generic.ABA
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Matrix
variable {L M : ℕ}
open Complex (I)
open scoped ComplexConjugate
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff)
open Gibbs.Bond (liftVector)
open XXZ.Annals55.BetheFrame (Hom transfer_zero equation_zero)
variable {V : Frame L M} {f : Values L M} {q : Coeff L M}
  {t b g : ℝ} {z : ℂ} {per : Bool}

open XXZ.Annals55.BetheFrame (s_one hom_one noDup memOrder Attain attainable
  plane_nonzero paper_hom)
open Inversion.Reorder.Fusion.Selection (Selected)

/-- The three weights in §1, in the coordinates s_z(v) = sinh(zv)/z
continued to z = 0. -/
def regime (z : ℂ) (t : ℝ) : Prop :=
  (z = 1 ∧ 0 < t ∧ t < Real.pi) ∨ (z = I ∧ 0 < t) ∨ (z = 0 ∧ t = 1)

theorem regime.scale (h : regime z t) : conj z = z ∨ conj z = -z := by
  rcases h with ⟨rfl,-,-⟩ | ⟨rfl,-⟩ | ⟨rfl,-⟩
  · exact Or.inl (map_one _)
  · exact Or.inr Complex.conj_I
  · exact Or.inl (map_zero _)

theorem regime.nonzero (h : regime z t) : Limit.s z (I*t) ≠ 0 := by
  rcases h with ⟨rfl,h₁,h₂⟩ | ⟨rfl,h₁⟩ | ⟨rfl,rfl⟩
  · rw [s_one]
    exact plane_nonzero h₁ h₂
  · rw [Limit.s_I,mul_comm,Complex.sin_mul_I,← Complex.ofReal_sinh]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr h₁).ne') Complex.I_ne_zero
  · simp [Limit.s_zero,Complex.I_ne_zero]

theorem regime.weight (h : regime z t) : Weight (Limit.s z) (Limit.c z) := by
  rcases h with ⟨rfl,-,-⟩ | ⟨rfl,-⟩ | ⟨rfl,-⟩
  · rw [s_one,show Limit.c 1 = Complex.cosh by funext v; simp [Limit.c]]
    exact sinh_weight
  · rw [Limit.s_I,Limit.c_I]
    exact sin_weight
  · rw [Limit.s_zero,Limit.c_zero]
    exact rational_weight

/-- The determinant statements for one column. In particular each
divisor in the last clause is tested at its analytic representative. -/
structure Identities (e : Lim.Ends) (s c : ℂ → ℂ) (η : ℂ) (L : ℕ) (τ Q : ℂ → ℂ) : Prop where
  meromorphic : ∀ i j, Meromorphic (F e s c η L Q i j)
  edge_step : ∀ i p, ∀ᶠ w in 𝓝[≠] p, e.d s c η L (u η i w) * edge e s c η L (i+1) w =
    e.a s c η L (u η i w) * edge e s c η L i w
  zero : ∀ i w, F e s c η L Q i i w = 0
  one : ∀ i p, F e s c η L Q i (i+1) =ᶠ[𝓝[≠] p] edge e s c η L i
  recurrence : ∀ i j, i ≤ j → ∀ p, ∀ᶠ w in 𝓝[≠] p,
    e.d s c η L (u η j w) * F e s c η L Q i (j+2) w =
      τ (u η j w) * F e s c η L Q i (j+1) w - e.a s c η L (u η j w) * F e s c η L Q i j w
  plucker : ∀ i j, i < j → ∀ p, ∀ᶠ w in 𝓝[≠] p,
    F e s c η L Q i j w * F e s c η L Q (i+1) (j+1) w =
      edge e s c η L i w * edge e s c η L j w +
        F e s c η L Q (i+1) j w * F e s c η L Q i (j+1) w
  no_pole : ∀ (i : ℤ) (n : ℕ) (p : ℂ),
    (∃ H, AnalyticAt ℂ H p ∧ edge e s c η L i =ᶠ[𝓝[≠] p] H) →
    (∀ k : ℕ, k+2 ≤ n → ∃ A D : ℂ → ℂ, AnalyticAt ℂ A p ∧ AnalyticAt ℂ D p ∧ D p ≠ 0 ∧
      (fun w => e.a s c η L (u η (i+k) w)) =ᶠ[𝓝[≠] p] A ∧
      (fun w => e.d s c η L (u η (i+k) w)) =ᶠ[𝓝[≠] p] D) →
    ∃ G, AnalyticAt ℂ G p ∧ F e s c η L Q i (i+n) =ᶠ[𝓝[≠] p] G

theorem determinants (hr : regime z t) (h : Hom per (Energy.chain L) z t b g V f q)
    (i : Sector L M) :
    Identities (Bridge.ends per b g) (Limit.s z) (Limit.c z) (t*I) L (f i)
      (Bax.poly (Limit.s z) (Limit.c z) (q i) (Bridge.ends per b g)) := by
  have sol := solves_basis h i
  have hQ := hr.weight.poly (Bridge.ends per b g) (q i)
  exact ⟨hr.weight.meromorphic_F hQ _ _ _,hr.weight.edge_step _ _ _,F_self _ _ _ _ _ _,
    F_one hQ sol.ne _ _ _ _ _,fun _ _ hij => hr.weight.recurrence sol hij,
    fun _ _ hij => plucker hQ sol.ne _ _ _ _ _ hij,hr.weight.no_pole sol⟩

theorem fusion (hr : regime z t) (h : Hom per (Energy.chain L) z t b g V f q) :
    paperAction per (Limit.s z) (Limit.c z) t b g V q := by
  rcases hr with ⟨rfl,-,-⟩ | ⟨rfl,-⟩ | ⟨rfl,rfl⟩
  · rw [s_one,show Limit.c 1 = Complex.cosh by funext v; simp [Limit.c]]
    exact action_hyperbolic h
  · rw [Limit.s_I,Limit.c_I]
    exact action_sine h
  · rw [Limit.s_zero,Limit.c_zero]
    exact action_rational h

def conclusions (per : Bool) (z : ℂ) (t b g : ℝ) (V : Frame L M) (f : Values L M)
    (q : Coeff L M) : Prop :=
  Hom per (Energy.chain L) z t b g V f q ∧
  (∀ i, Identities (Bridge.ends per b g) (Limit.s z) (Limit.c z) (t*I) L (f i)
    (Bax.poly (Limit.s z) (Limit.c z) (q i) (Bridge.ends per b g))) ∧
  paperAction per (Limit.s z) (Limit.c z) t b g V q

theorem paperJoint.results (hr : regime z t) (h : paperJoint per z t b g V f) :
    ∃ q, conclusions per z t b g V f q := by
  obtain ⟨q,hq⟩ := h.hom hr.scale
  exact ⟨q,hq,determinants hr hq,fusion hr hq⟩

/-- Here all columns are limits of regular data in the same sequence,
with both fundamental and fused matrices in descending site order first. -/
theorem actual_basis (per : Bool) (hM : M ≤ L) (hr : regime z t) (b g : ℝ) :
    ∃ (V : Frame L M) (f : Values L M) (q : Coeff L M),
      Attain per (noDup true L) (memOrder true L) z t b g V q ∧
      conclusions per z t b g V f q := by
  obtain ⟨V,f,q,hq,ha⟩ := attainable per hM (noDup true L) (memOrder true L)
    hr.scale hr.nonzero b g
  exact ⟨V,f,q,ha,hq,determinants hr hq,fusion hr hq⟩

/-- For open ends the original selection has K⁺ at site one.
Use crossing on the fundamental family only, keeping V and q fixed. -/
theorem selected_open {k s : ℕ} (h₁ : 0 < t) (h₂ : t < Real.pi)
    (S : Selected false L M k s t g b) :
    conclusions false 1 t b g S.B (fun i v => S.τ i (-v-I*t)) S.q := by
  have h := paper_hom (hom_one.mpr S.joint)
  have hr : regime 1 t := Or.inl ⟨rfl,h₁,h₂⟩
  exact ⟨h,determinants hr h,fusion hr h⟩

theorem selected_periodic {k s : ℕ} (h₁ : 0 < t) (h₂ : t < Real.pi)
    (S : Selected true L M k s t b g) :
    conclusions true 1 t b g S.B S.τ S.q := by
  have h := hom_one.mpr S.joint
  have hr : regime 1 t := Or.inl ⟨rfl,h₁,h₂⟩
  exact ⟨h,determinants hr h,fusion hr h⟩

#print axioms determinants
#print axioms fusion
#print axioms paperJoint.results
#print axioms actual_basis
#print axioms selected_open
#print axioms selected_periodic
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end
