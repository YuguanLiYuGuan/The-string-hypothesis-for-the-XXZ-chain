import XXZ.Paper93BHRadius
import XXZ.Paper93BHColumn
import XXZ.Paper93BHExceptional
/-! Appendix A.3 at the nodes. First keep the coefficient fixed in the
ordered-site bound. Then take the limit on the physical column using the
unscaled linear system away from the node (PhaseFourStationNodes). -/
noncomputable section
open Polynomial Complex Matrix Filter Metric
open scoped Topology
namespace XXZ.Paper93B.H
open Step33 Step34 Step37 Step37.FcWronskian Step60.Fusion Step60.Free.Reflection
  Step61.Orbit Step61.Chart Step61.Auxiliary Step61.Fixed.Comparison Step61.Site Step65.Det
  Step65.Station Step65.Orbits
variable {n m d : ℕ} {P : Formula n} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    {c K : ℝ}
local notation "ρ" => Matrix.toEuclideanCLM (n:=Word n) (𝕜:=ℂ)
set_option maxHeartbeats 2200000

def siteDirection (m d : ℕ) (A B : ℂ → ℂ[X]) (k : Index n) (e : ℂ → Values n 0) :=
  DifferentiableAt ℂ e (angle d m) ∧
    ∀ᶠ z in 𝓝[≠] angle d m, Jac.partialMap
      (fun p : ℂ × Values n 0 => original n p.1 p.2)
      (z,unscaled n (δ m z)⁻¹ (data n A B z))
      (unscaled n (δ m z)⁻¹ (e z)) = Pi.single k 1

theorem at_exception (h : Homogeneous n m d U H A B τ)
    (hr : UnscaledRead P) (hel : Defined P) (hm : 2 ≤ m) (hn : m ≤ n)
    (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m) (i : Word n)
    (hc : CurveData P c) (hc₀ : 0 < c)
    (k j : Index n) (hK : ∀ θ : FcSite n, (∀ a, ‖θ a‖ ≤ 1/8) →
        ‖ρ (extended P m θ j (angle d m))‖ ≤ K)
    {e : ℂ → Values n 0} (hv : siteDirection m d (A i) (B i) k e) :
    ‖e (angle d m) j‖ ≤ K/(c*‖sinh (angle d m)‖/2)^(fcDirectionDegree k) := by
  let α := angle d m
  have ht : ContinuousAt (fun z => ‖e z j‖) α :=
    ((continuous_apply j).continuousAt.comp hv.1.continuousAt).norm
  let F := fun z : ℂ => (K + oscillation n * dist z α) /
    (c*‖sinh z‖/2)^(fcDirectionDegree k)
  have hc' := norm_pos_iff.mpr (Nodes.xi_sinh hm hd)
  have hF : ContinuousAt F α := by
    have hnn : (c*‖sinh α‖/2)^(fcDirectionDegree k) ≠ 0 := by unfold α; positivity
    unfold F
    have ha : ContinuousAt (fun z : ℂ => K + oscillation n * dist z α) α := by fun_prop
    have hb : ContinuousAt (fun z : ℂ => (c*‖sinh z‖/2)^(fcDirectionDegree k)) α := by fun_prop
    exact ha.div hb hnn
  have he : F α = K/(c*‖sinh α‖/2)^(fcDirectionDegree k) := by simp [F]
  rw [←he]
  have hh : ∀ᶠ z in 𝓝[≠] α, z ∈ ball α (Node.radius n) ∧ z ≠ α :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds α (Node.radius_pos (by omega : 0 < n)))) self_mem_nhdsWithin
  refine le_of_tendsto_of_tendsto_of_frequently
    (ht.tendsto.mono_left (nhdsWithin_le_nhds (s:={α}ᶜ)))
    (hF.tendsto.mono_left nhdsWithin_le_nhds) ?_
  apply ((axis_limit (angle_re d m)).and_eventually
    (hh.and ((near_regular n _).and ((Jac.delta_event hm hd).and
      ((recover_point h hr hm hd i).and hv.2))))).mono
  rintro z ⟨hi,⟨hz,hne'⟩,hp,hδ,⟨hne,hact⟩,hJ⟩
  let u := unscaled n (δ m z)⁻¹ (data n (A i) (B i) z)
  let v := unscaled n (δ m z)⁻¹ (e z)
  have hder : fderiv ℂ (mapCoeff n (cosh z)) u v = Pi.single k 1 := by
    have ht' := (Jac.partial_has (analytic_original n z u)).fderiv
    change fderiv ℂ (original n z) u = _ at ht'
    rw [Step61.Site.original_eq n hp.sinh_ne] at ht'
    rw [ht']
    exact hJ
  obtain ⟨hel',hcu⟩ := hc z hp hi
  have hb (θ : FcSite n) (hθ : ∀ a, ‖θ a‖ ≤ 1/8) :
      ‖ρ (scaled P m θ j z)‖ ≤ K + oscillation n * dist z α :=
    (across hr hel hm hn hd h0 h1 hθ j hz hne').trans (add_le_add (hK θ hθ) le_rfl)
  have hl := scaled_component hr hel' hp hi (mul_pos hc₀ (norm_pos_iff.mpr hp.sinh_ne))
    hcu hne hact hδ.2 k j hb v hder
  unfold v at hl
  rw [restored hδ.2] at hl
  exact hl

end XXZ.Paper93B.H

