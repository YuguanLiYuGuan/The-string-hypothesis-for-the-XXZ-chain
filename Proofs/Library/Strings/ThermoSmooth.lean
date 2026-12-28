import StringsIX.ThermoGap
import StringsIX.ThermoTilt
import StringsIX.ThermoField
import StringsIX.SlopeIXGap

/-! A corner of the pressure would separate one block event at fields
z and z+T/n, uniformly in n. The affinity estimate contradicts the
one-sided derivative at z. This argument needs no CLT or transfer integral. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Filter XXZ.StringsIX.Thermo XXZ.StringsIX.SlopeIX
open scoped Topology
set_option maxHeartbeats 1400000

theorem pressure_unique (b Δ : ℝ) : UniqueSlope (pressure b Δ) := by
  intro z a d had ha hd
  obtain ⟨x,hx,hy⟩ := exists_between had
  obtain ⟨C,hC⟩ := compact_size (continuous_const (y:=b))
    (show Continuous (fun y : Set.Icc (z-1) (z+1) => y.val) from continuous_subtype_val)
    (continuous_const (y:=Δ))
  have hc : 16*size b z Δ ≤ C := hC ⟨z,by constructor <;> linarith⟩
  have hfamily (K : ℝ) : ∀ᶠ n : ℕ in atTop, 16*size b (z+K/n) Δ ≤ C := by
    have h : Tendsto (fun n : ℕ => K/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [h.eventually (Icc_mem_nhds (neg_lt_zero.mpr zero_lt_one) zero_lt_one)]
      with n hn
    exact hC ⟨z+K/n,by constructor <;> linarith [hn.1,hn.2]⟩
  have hp := law_control b Δ z hc
  obtain ⟨K,T,r,hk,ht,hr,hr',he,he',he''⟩ :=
    constants hx hy (uniformCost C) _ hp.pos
  have hl := midpoint (pressure_convex b Δ) z T ht
  obtain ⟨n,hh,hk',ht',hn⟩ := ((hl.eventually (gt_mem_nhds (show 0 < r/4 by positivity))).and
    ((hfamily (-K)).and ((hfamily T).and (eventually_gt_atTop 0)))).exists
  have hu := he'.trans (low_lower ha hc hk' hn hk he)
  have hv := (mul_le_mul_of_nonneg_left (low_upper hd hc ht' hn ht x)
    (pow_pos hp.pos 3).le).trans he''
  exact (not_lt_of_ge (separated_gap hp (law_control b Δ _ ht') hn hu hv hr')) hh

theorem pressure_diff (b Δ : ℝ) : Differentiable ℝ (pressure b Δ) :=
  differentiable (pressure_convex b Δ) (pressure_unique b Δ)

#print axioms pressure_unique
#print axioms pressure_diff
end XXZ.AnnalsGibbs.Gibbs.Bond
end
