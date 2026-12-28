import StringsIX.OppScheduleCut
import StringsIX.ThermoEnsemble

/-! The path to the physical sector. At half filling change temperature
first. Only then vary the field, choosing the nearest sector below the
thermodynamic density. The prescribed sector sequence is used exactly
at the endpoint. Strict monotonicity and parity keep the path in a
compact subinterval of the allowed densities. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Filter Prob
open scoped Topology Classical
set_option maxHeartbeats 700000
variable {per : Bool} {t a g : ℝ} {T : Type}

open Model

open AnnalsGibbs.Gibbs XXZ.StringsIX.SlopeIX
namespace Route

abbrev Interval := Set.Icc (0:ℝ) 1
def first : Interval := ⟨0,le_rfl,zero_le_one⟩
def last : Interval := ⟨1,zero_le_one,le_rfl⟩

def coupling (b : ℝ) (r : Interval) := min 1 (2*r.val)*b
def field (z : ℝ) (r : Interval) := max 0 (2*r.val-1)*z
def freq (b t z : ℝ) (r : Interval) :=
  thermalDensity (coupling b r) (Real.cos t) (field z r)

theorem half (b Δ : ℝ) : thermalDensity b Δ 0 = 1/2 := by
  obtain ⟨z,⟨_,hz⟩,_⟩ := field_unique b Δ (show (0:ℝ) < 1/2 by norm_num) le_rfl
  rw [sub_self] at hz
  have h := field_zero (pressure_strict b Δ) (pressure_even b Δ)
    (subgradient_of_hasDerivAt (pressure_convex b Δ) hz)
  rw [thermalDensity,←h,hz.deriv,zero_add]

variable {b z ν : ℝ} {m : (L : ℕ) → Fin (L+1)}
theorem bounds (hz : z ≤ 0)
    (h : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z) (r : Interval) :
    ν ≤ freq b t z r ∧ freq b t z r ≤ 1/2 := by
  have he : thermalDensity b (Real.cos t) z = ν := by
    rw [thermalDensity,h.deriv,sub_add_cancel]
  have hm (B : ℝ) : Monotone (thermalDensity B (Real.cos t)) :=
    fun _ _ hxy => add_le_add_left ((physical_derivative B _).1.monotone hxy) _
  refine ⟨?_,(hm (coupling b r) (mul_nonpos_of_nonneg_of_nonpos (le_max_left ..) hz)).trans
    (half _ _).le⟩
  unfold freq
  rw [← he]
  by_cases hr : 2*r.val ≤ 1
  · rw [field,max_eq_left (sub_nonpos.mpr hr),zero_mul,half]
    exact (hm b hz).trans (half _ _).le
  rw [coupling,min_eq_left (le_of_not_ge hr),one_mul]
  have hx : max 0 (2*r.val-1) ≤ 1 := max_le zero_le_one (by linarith [r.property.2])
  exact hm b (by simpa [field] using mul_le_mul_of_nonpos_right hx hz)

def chooseSector (m : (L : ℕ) → Fin (L+1)) (v : Interval → ℝ)
    (r : Interval) (L : ℕ) : Fin (L+1) :=
  if r = last then m L else ⟨min ⌊v r * L⌋₊ L,Nat.lt_succ_of_le (min_le_right ..)⟩

theorem get {v : Interval → ℝ} {r : Interval} (hr : r ≠ last)
    (hv : v r ≤ 1/2) (L : ℕ) :
    (chooseSector m v r L).val = ⌊v r * L⌋₊ := by
  have hx : v r * L ≤ (L:ℝ) := mul_le_of_le_one_left (by positivity) (by linarith)
  simp only [chooseSector,ite_eq_right hr,min_eq_left (Nat.floor_le_of_le hx)]

theorem last_value (h : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z) :
    freq b t z last = ν := by
  norm_num [freq,coupling,field,last,thermalDensity,h.deriv]

theorem frequency (hz : z ≤ 0)
    (h : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z) (hν : 0 < ν)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν)) (r : Interval) :
    Tendsto (fun L => ((chooseSector m (freq b t z) r L).val:ℝ)/L)
      atTop (𝓝 (freq b t z r)) := by
  by_cases hr : r = last
  · subst r
    rw [last_value h]
    simpa [chooseSector] using hm
  simp only [get hr (bounds hz h r).2]
  exact (tendsto_nat_floor_mul_div_atTop (hν.le.trans (bounds hz h r).1)).comp
    tendsto_natCast_atTop_atTop

#print axioms frequency

theorem route_of_bulk (hz : z ≤ 0)
    (h : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z) (hν : 0 < ν)
    (hν' : ν ≤ 1/2)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν))
    (hc : ∀ r, uniformBulk (coupling b r) (field z r) (Real.cos t)) :
    ∃ d : Schedule Interval, d.m last = m ∧ d.coupling = coupling b ∧
      Thermal d first t (field z) (freq b t z) := by
  let k := chooseSector m (freq b t z)
  have hcpl : Continuous (coupling b) := by unfold coupling; fun_prop
  have hf : Continuous (field z) := by unfold field; fun_prop
  have hlo : ν/2 < ν := by linarith
  have hhi : ν < 1-ν/2 := by linarith
  have hint : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L in atTop, ∀ r,
      ε*L ≤ ((k r L).val:ℝ) ∧ ((k r L).val:ℝ) ≤ (1-ε)*L := by
    refine ⟨ν/2,half_pos hν,?_⟩
    filter_upwards [hm.eventually (lt_mem_nhds hlo),hm.eventually (gt_mem_nhds hhi),
      eventually_gt_atTop (0:ℕ),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2/ν))]
      with L hl hu hL hL' r
    have hp : (0:ℝ) < L := by exact_mod_cast hL
    by_cases hlast : r = last
    · rw [hlast,show k last L = m L by simp [k,chooseSector]]
      exact ⟨(lt_div_iff₀ hp).mp hl |>.le, (div_lt_iff₀ hp).mp hu |>.le⟩
    have hr := bounds hz h r
    dsimp only [k]
    rw [get hlast hr.2 L]
    constructor
    · have h₂ := (div_le_iff₀ hν).mp hL'
      have hm' := mul_le_mul_of_nonneg_right hr.1 hp.le
      linarith [Nat.lt_floor_add_one (freq b t z r * L)]
    exact (Nat.floor_le (mul_nonneg (hν.le.trans hr.1) hp.le)).trans
      (mul_le_mul_of_nonneg_right (by linarith [hr.2]) hp.le)
  let d : Schedule Interval := ⟨k,hint,coupling b,isCompact_range hcpl⟩
  refine ⟨d,by funext L; simp [d,k,chooseSector], rfl,
    hcpl,hf,?_,?_,fun r => hν.trans_le (bounds hz h r).1,
    fun r => lt_of_le_of_lt (bounds hz h r).2 (by norm_num), frequency hz h hν hm,?_,
    hc⟩
  · change coupling b first = 0
    norm_num [coupling,first]
  · norm_num [field,first]
  intro r
  rw [freq,thermalDensity,add_sub_cancel_right]
  exact ((pressure_diff _ _) _).hasDerivAt

theorem route (hz : z ≤ 0)
    (h : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z) (hν : 0 < ν)
    (hν' : ν ≤ 1/2)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν))
    (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ d : Schedule Interval, d.m last = m ∧ d.coupling = coupling b ∧
      Thermal d first t (field z) (freq b t z) :=
  route_of_bulk hz h hν hν' hm (fun _ => bulk_cited hc _ _ _)

#print axioms route_of_bulk
#print axioms route
end Route
end XXZ.StringsIX.Resonance.Opp.General
end
