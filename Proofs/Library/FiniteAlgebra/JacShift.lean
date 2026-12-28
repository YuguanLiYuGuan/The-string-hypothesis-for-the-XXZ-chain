import XXZ.PhaseThreeJacDet
import XXZ.PhaseThreeChartSmooth
import XXZ.PhaseThreeCountJacobian

/-! Step 61 §6, the two scaling exponents and the simple local parameter. -/
noncomputable section
open Polynomial Complex Module Filter
open scoped Topology
namespace XXZ.Step61.Chart.Jac
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k r : ℕ}

def scaling (n m k r : ℕ) (c : ℂ) : Param n m k r →ₗ[ℂ] Param n m k r :=
  LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id
    (c • (LinearMap.id : Coordinates n m k →ₗ[ℂ] Coordinates n m k)))

theorem scaling_apply (c : ℂ) (x : Param n m k r) :
    scaling n m k r c x = scaleParam c x := rfl

theorem det_scaling (hm : 0 < m) (hk : k*m ≤ n) (c : ℂ) (r : ℕ) :
    LinearMap.det (scaling n m k r c) = c ^ (2*n-(n-k*m)-2*k) := by
  rw [scaling,LinearMap.det_prodMap, LinearMap.det_prodMap,LinearMap.det_smul]
  have h : finrank ℂ (Coordinates n m k) = 2*n-(n-k*m)-2*k := by
    simp only [Coordinates,Index,finrank_pi,Fintype.card_coe]
    have := Limit.slots_card hm hk
    omega
  simp [h]

theorem delta_simple (hm : 2 ≤ m) (hd : d.Coprime m) :
    meromorphicOrderAt (δ m) (angle d m) = 1 := by
  let α := angle d m
  have hm' : 0 < m := by omega
  have hs : sinh α ≠ 0 := by simpa [α] using angle_regular hm' hd 1 (by omega) hm
  have hδ : AnalyticAt ℂ (δ m) α := Family.delta (η:=id) analyticAt_id hs m
  have hz : sinh (m*α) = 0 := by
    have h := delta_zero hm' d
    rw [δ,div_eq_zero_iff] at h
    exact h.resolve_right hs
  have hc : cosh (m*α) ≠ 0 := by
    intro h
    have he := cosh_sq_sub_sinh_sq (m*α)
    rw [h,hz] at he
    norm_num at he
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm'.ne'
  have hj : deriv (δ m) α ≠ 0 := by
    have hp := ((hasDerivAt_id' α).const_mul (m:ℂ)).csinh.div (hasDerivAt_sinh α) hs
    change deriv (fun t => sinh (m*t)/sinh t) α ≠ 0
    erw [hp.deriv]
    simp [hz,hs,hc,hn]
  rw [hδ.meromorphicOrderAt_eq,hδ.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (delta_zero hm' d) hj]
  rfl

theorem delta_event (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∀ᶠ η in 𝓝[≠] angle d m, sinh η ≠ 0 ∧ δ m η ≠ 0 := by
  have hs : sinh (angle d m) ≠ 0 := by simpa using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  have hc := (continuous_sinh.continuousAt (x:=angle d m)).tendsto.eventually_ne hs
  have hh : meromorphicOrderAt (δ m) (angle d m) ≠ ⊤ := by rw [delta_simple hm hd];simp
  have he := (Family.delta (η:=id) analyticAt_id hs m).meromorphicAt
  exact (hc.filter_mono nhdsWithin_le_nhds).and ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero he).mp hh)

end XXZ.Step61.Chart.Jac

