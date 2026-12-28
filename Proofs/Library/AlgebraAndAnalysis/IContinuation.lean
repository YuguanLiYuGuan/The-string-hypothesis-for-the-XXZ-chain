import XXZ.Paper93BIStable
/-! Continuation of a full fibre and exhaustion of every nearby fibre.
The bound on the radius as the chain length varies is separate. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1300000

open Step65.Orbits.Annulus
variable {F : ℂ[X]}

def coefficients (k : ℕ) (F : ℂ[X]) := Limit.segment k k 0 (Dimension.low k F)

def RegularFibre (k : ℕ) (F : ℂ[X]) : Prop :=
  Nonempty (Fin k.centralBinom ≃ auxiliaryFibre k F) ∧
    ∀ u : auxiliaryFibre k F, Function.Bijective (fderiv ℂ (auxiliaryMap k) u.val) ∧
      IsCoprime (first u.val) (second ordinary u.val)

theorem continued (h : RegularFibre k F) :
    ∀ᶠ y in 𝓝 (coefficients k F), ∃ p : Fin k.centralBinom → Values k 0,
      Function.Injective p ∧ ∀ i, auxiliaryMap k (p i) = y ∧
        Function.Bijective (fderiv ℂ (auxiliaryMap k) (p i)) ∧
          IsCoprime (first (p i)) (second ordinary (p i)) := by
  classical
  obtain ⟨⟨e⟩,hr⟩ := h
  let y := coefficients k F
  have hb (i) : ∃ g : Values k 0 → Values k 0,
      g y = (e i).val ∧ ContinuousAt g y ∧
      ∀ᶠ z in 𝓝 y, auxiliaryMap k (g z) = z ∧
        Function.Bijective (fderiv ℂ (auxiliaryMap k) (g z)) ∧
          IsCoprime (first (g z)) (second ordinary (g z)) := by
    have he : auxiliaryMap k (e i).val = y := funext (e i).property.2
    obtain ⟨g,he',hc,hs⟩ := local_section centre_analytic (hr (e i)).1
    rw [he] at he' hc hs
    have ht : Tendsto g (𝓝 y) (𝓝 (e i).val) := by rw [←he'];exact hc
    refine ⟨g,he',hc,?_⟩
    filter_upwards [hs,ht.eventually (near_coprime _ (hr (e i)).2)] with z hz hu
    exact ⟨hz.1,hz.2,hu⟩
  choose g he hc hs using hb
  have sep (i j) : ∀ᶠ z in 𝓝 y, i ≠ j → g i z ≠ g j z := by
    by_cases hij : i = j
    · exact .of_forall fun _ hh => (hh hij).elim
    have ht : g i y - g j y ≠ 0 := by
      rw [he,he]
      exact sub_ne_zero.mpr fun h => hij (e.injective (Subtype.ext h))
    filter_upwards [((hc i).sub (hc j)).eventually_ne ht] with z hz
    exact fun _ => sub_ne_zero.mp hz
  filter_upwards [eventually_all.mpr hs,
    eventually_all.mpr fun i => eventually_all.mpr (sep i)] with z hz hs'
  exact ⟨fun i => g i z, fun i j hij => by_contra fun h => hs' i j h hij,hz⟩

theorem neighbourhood (h : RegularFibre k F) :
    ∃ r : ℝ, 0 < r ∧ ∀ G : ℂ[X], G.IsMonicOfDegree (2*k) →
      dist (coefficients k G) (coefficients k F) < r → RegularFibre k G := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (continued h)
  refine ⟨r,hr,fun G hG hdist => ?_⟩
  obtain ⟨p,hp,hh⟩ := he (Metric.mem_ball.mpr hdist)
  have hc (i) : centerPolynomial (p i) = G :=
    fibre_equation hG ⟨p i,Nat.zero_le _,congrFun (hh i).1⟩
  obtain ⟨e,he'⟩ := CT.all_points p hp hc
  refine ⟨⟨e⟩,?_⟩
  intro u
  obtain ⟨i,rfl⟩ := e.surjective u
  rw [he']
  exact (hh i).2

end XXZ.Paper93B.Centre
