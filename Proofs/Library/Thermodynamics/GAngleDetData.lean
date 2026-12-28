import XXZ.PhaseFourGAngleCenterEnergy
import XXZ.PhaseFourGAngleTransform
import XXZ.PhaseFourGAngleLogLimit
import XXZ.PhaseFourGAngleLimit

/-! Step 70 determinant §6. The majorants depend on the denominator.
Pointwise convergence together with convergence of their sums suffices. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles

variable {ι J : Type*} {l : Filter ι} {f g : ι → J → ℝ} {F G : J → ℝ} {t : ι → ℝ} {T : ℝ}

private theorem lower_varying_sum
    (hF : Summable F) (hG : HasSum G T) (ht : Tendsto t l (𝓝 T))
    (hf : ∀ j, Tendsto (fun i => f i j) l (𝓝 (F j)))
    (hg : ∀ j, Tendsto (fun i => g i j) l (𝓝 (G j)))
    (h : ∀ᶠ i in l, HasSum (g i) (t i) ∧ ∀ j, |f i j| ≤ g i j)
    {a : ℝ} (ha : a < ∑' j, F j) : ∀ᶠ i in l, a < ∑' j, f i j := by
  have hs : Tendsto (fun S : Finset J => ∑ j ∈ S, (F j + G j)) atTop (𝓝 ((∑' j, F j)+T)) :=
    hF.hasSum.add hG
  obtain ⟨S,hS⟩ := (hs.eventually (lt_mem_nhds (show a+T < (∑' j, F j)+T by linarith))).exists
  have hc : Tendsto (fun i => ∑ j ∈ S, (f i j + g i j)) l (𝓝 (∑ j ∈ S, (F j + G j))) :=
    tendsto_finsetSum _ fun j _ => (hf j).add (hg j)
  filter_upwards [h,(ht.const_add a).eventually_lt hc hS] with i hi he
  have hfi : Summable (f i) := hi.1.summable.of_norm_bounded fun j => by
    rw [Real.norm_eq_abs]
    exact hi.2 j
  have hm (j : J) : 0 ≤ f i j + g i j := by linarith [hi.2 j,neg_le_abs (f i j)]
  have hle := (hfi.add hi.1.summable).sum_le_tsum S (fun j _ => hm j)
  rw [(hfi.hasSum.add hi.1).tsum_eq] at hle
  have he' : a+t i < (∑' j, f i j)+t i := he.trans_le hle
  linarith

theorem tendsto_varying_sum
    (hF : Summable F) (hG : HasSum G T) (ht : Tendsto t l (𝓝 T))
    (hf : ∀ j, Tendsto (fun i => f i j) l (𝓝 (F j)))
    (hg : ∀ j, Tendsto (fun i => g i j) l (𝓝 (G j)))
    (h : ∀ᶠ i in l, HasSum (g i) (t i) ∧ ∀ j, |f i j| ≤ g i j) :
    Tendsto (fun i => ∑' j, f i j) l (𝓝 (∑' j, F j)) := by
  refine tendsto_order.mpr ⟨fun _ ha => lower_varying_sum hF hG ht hf hg h ha, ?_⟩
  intro a ha
  have hneg : ∀ᶠ i in l, HasSum (g i) (t i) ∧ ∀ j, |(-f i) j| ≤ g i j := by
    simpa only [Pi.neg_apply,abs_neg] using h
  have hlt : -a < ∑' j, (-F) j := by simpa only [Pi.neg_apply,tsum_neg,neg_lt_neg_iff] using ha
  have he := lower_varying_sum hF.neg hG ht (f:=fun i => -f i)
    (fun j => (hf j).neg) hg hneg hlt
  simpa only [Pi.neg_apply,tsum_neg,neg_lt_neg_iff] using he

end XXZ.Step70.Angles
end

/-! Step 70 determinant §6, (20)–(21). The finite rational evaluation of A
is an explicit input. No uniform finite-size estimate in s is required. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles

variable {α : ℝ} {ι : Type*} {l : Filter ι} {p s : ι → ℕ}

theorem denominator_atTop (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hb : Tendsto (fun i => (p i:ℝ)/s i) l (𝓝 α))
    (hq : ∀ᶠ i in l, 0 < s i) : Tendsto s l atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [hb.eventually (Ioo_mem_nhds hα.1 hα.2),hq,
    hb.eventually (state_eventually_same hi n)] with i hx hs he
  have h := (state ((p i:ℝ)/s i) n).sum_le_den (state_active hx n) hs
    (div_mul_cancel₀ (p i:ℝ) (by positivity : (s i:ℝ) ≠ 0))
  rw [he] at h
  have := state_size hi n
  omega

def rationalRate (p s : ℕ) := ∫ z in Set.Ioi (0:ℝ), sinhIntegrand s (bCoeff p s) z

theorem rationalRate_tendsto (hα : α ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun i => (p i:ℝ)/s i) l (𝓝 α))
    (hq : ∀ᶠ i in l, 0 < p i ∧ p i < s i) :
    Tendsto (fun i => rationalRate (p i) (s i)) l (𝓝 (G α)) := by
  have hc := continuousOn_G.continuousAt (Ioo_mem_nhds hα.1 hα.2)
  refine (hc.tendsto.comp hb).congr' ?_
  filter_upwards [hq] with i hi
  exact (G_rational_integral hi.1 hi.2).2.symm

theorem rationalRate_sub_center_tendsto (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hb : Tendsto (fun i => (p i:ℝ)/s i) l (𝓝 α))
    (hq : ∀ᶠ i in l, 0 < p i ∧ p i < s i) :
    Tendsto (fun i => rationalRate (p i) (s i) - (s i:ℝ)/4 * centerEnergy (p i) (s i))
      l (𝓝 (G α)) := by
  have hs := denominator_atTop hα hi hb (hq.mono fun i h => h.1.trans h.2)
  simpa only [sub_zero] using (rationalRate_tendsto hα hb hq).sub (centerCorrection_tendsto p hs)

theorem determinant_integral_tendsto (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hb : Tendsto (fun i => (p i:ℝ)/s i) l (𝓝 α))
    (hq : ∀ᶠ i in l, 0 < p i ∧ p i < s i) {A : ι → ℝ}
    (h21 : ∀ᶠ i in l, rationalRate (p i) (s i) =
      -2*log (sin (π*((p i:ℝ)/s i))) + A i + (s i:ℝ)/4 * centerEnergy (p i) (s i)) :
    Tendsto A l (𝓝 (G α + 2*log (sin (π*α)))) := by
  have hp := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hα.1) (mul_lt_of_lt_one_right pi_pos hα.2)
  have hs := ((continuous_sin.continuousAt.tendsto.comp (hb.const_mul π)).log hp.ne').const_mul 2
  refine ((rationalRate_sub_center_tendsto hα hi hb hq).add hs).congr' ?_
  filter_upwards [h21] with i he
  simp only [Function.comp_apply]
  rw [he]
  ring

theorem identify_determinant_integral [l.NeBot] (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hb : Tendsto (fun i => (p i:ℝ)/s i) l (𝓝 α))
    (hq : ∀ᶠ i in l, 0 < p i ∧ p i < s i) {A : ι → ℝ}
    (h21 : ∀ᶠ i in l, rationalRate (p i) (s i) =
      -2*log (sin (π*((p i:ℝ)/s i))) + A i + (s i:ℝ)/4 * centerEnergy (p i) (s i))
    {a : ℝ} (ha : Tendsto A l (𝓝 a)) : -2*log (sin (π*α)) + a = G α := by
  rw [tendsto_nhds_unique ha (determinant_integral_tendsto hα hi hb hq h21)]
  ring

end XXZ.Step70.Angles
end

/-! Step 70 determinant (4), (5), (14)–(15), (21).
For each ordinary or terminal row retain the length, phase and full-axis density.
All subsequent integrals use the restriction to the positive half-axis. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles

structure DetRow where
  len : ℕ
  phase : ℝ
  density : ℝ → ℝ

namespace DetRow

def mass (r : DetRow) := ∫ x, r.density x
def weight (r : DetRow) := r.len * r.mass
def endpoint (r : DetRow) (α : ℝ) := r.phase - r.len * (π*α)
def member (r : DetRow) (α : ℝ) (i : ℕ) := r.phase + (2*(i:ℝ)+1-r.len)*(π*α)

structure Bounded (r : DetRow) (C : ℝ) : Prop where
  integrable : Integrable r.density
  measurable : Measurable r.density
  nonnegative : ∀ x, 0 ≤ r.density x
  estimate : ∀ x, |r.density x| ≤ C*r.mass * exp (-|x|)

theorem Bounded.mass_nonneg {r : DetRow} {C : ℝ} (h : r.Bounded C) : 0 ≤ r.mass :=
  integral_nonneg h.nonnegative

theorem Bounded.weight_nonneg {r : DetRow} {C : ℝ} (h : r.Bounded C) : 0 ≤ r.weight :=
  mul_nonneg (Nat.cast_nonneg _) h.mass_nonneg

def empty : DetRow := ⟨0,0,0⟩

theorem empty_bounded (C : ℝ) : empty.Bounded C := by
  constructor <;> simp [empty,mass]
  exact measurable_const

def terminal (u v s : ℕ) (φ : ℝ) : DetRow := ⟨u,φ,terminalDensity u v s⟩

theorem terminal_bounded {R : ℝ} (hR : R ∈ Ico (0:ℝ) 1) (hr : 1/2 ≤ R)
    {u v s : ℕ} (hu : 0 < u) (hv : 0 < v) (hs : 1 < s) (φ : ℝ) :
    (terminal u v s φ).Bounded (densityBound R) := by
  obtain ⟨hi,hp,_⟩ := terminalDensity_data hu hv hs
  refine ⟨hi,measurable_const.mul (densityKernel_measurable _),fun x => (hp x).le,?_⟩
  intro x
  have hs2 : 2 ≤ (s:ℝ) := by exact_mod_cast hs
  have ha : |1/(s:ℝ)| ≤ R := by
    rw [abs_of_pos (by positivity)]
    exact (one_div_le_one_div_of_le (by norm_num) hs2).trans hr
  have h := densityKernel_bound hR ha x
  rw [abs_of_pos (by positivity : 0 < 1/(s:ℝ))] at h
  simp only [terminal,mass,terminalDensity,integral_const_mul,
    densityKernel_integral (ha.trans_lt hR.2)]
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*(v:ℝ)/((s:ℝ)*u))]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(v:ℝ)/((s:ℝ)*u))).trans_eq (by ring)

end DetRow

def ordinaryRow (α : ℝ) (n : ℕ) : DetRow :=
  ⟨(state α n).rowLength α,(state α n).phase α,(state α n).rowDensity α⟩

def rationalRow (α : ℝ) (s n : ℕ) : DetRow :=
  let p := state α s
  if n < s then ordinaryRow α n
  else if n = s then DetRow.terminal p.u p.v s (π*(1-p.m))
  else if n = s+1 then DetRow.terminal p.v p.u s (π*(1-p.n))
  else DetRow.empty

variable {α R : ℝ} {p s : ℕ}

theorem ordinaryRow_bounded (hα : α ∈ Ioo (0:ℝ) 1) (hR : R ∈ Ico (0:ℝ) 1)
    (ha : 1-α ≤ R) (hb : α ≤ R) (n : ℕ) : (ordinaryRow α n).Bounded (densityBound R) := by
  obtain ⟨hi,hp,_⟩ := (state α n).row_data (state_active hα n)
  refine ⟨hi, (state α n).rowDensity_measurable α,hp,?_⟩
  intro x
  simp only [ordinaryRow,DetRow.mass]
  rw [abs_of_nonneg (hp x),mul_comm (densityBound R),mul_assoc]
  exact rowDensity_bound hα hR ha hb n x

theorem rationalRow_bounded (hα : α ∈ Ioo (0:ℝ) 1) (hR : R ∈ Ico (0:ℝ) 1)
    (ha : 1-α ≤ R) (hb : α ≤ R) (hs : 1 < s) (n : ℕ) :
    (rationalRow α s n).Bounded (densityBound R) := by
  have hr : 1/2 ≤ R := by linarith
  simp only [rationalRow]
  split
  · exact ordinaryRow_bounded hα hR ha hb n
  split
  · exact DetRow.terminal_bounded hR hr (state α s).hu (state α s).hv hs _
  split
  · exact DetRow.terminal_bounded hR hr (state α s).hv (state α s).hu hs _
  exact DetRow.empty_bounded _

theorem ordinaryRow_weight (α : ℝ) (n : ℕ) : (ordinaryRow α n).weight = rowMass α n := rfl

theorem rationalRow_weight_sum (hα : α ∈ Ioo (0:ℝ) 1)
    (hs : 0 < s) (he : α*s = p) (hr : Nat.Coprime p s) :
    HasSum (fun n => (rationalRow α s n).weight) (2 - 2/(s:ℝ)) := by
  have hz (n : ℕ) (hn : n ∉ Finset.range (s+2)) : (rationalRow α s n).weight = 0 := by
    rw [Finset.mem_range] at hn
    simp [rationalRow,show ¬ n < s by omega,show n ≠ s by omega,show n ≠ s+1 by omega,
      DetRow.empty,DetRow.weight]
  have hsum : HasSum (fun n => (rationalRow α s n).weight)
      (∑ n ∈ Finset.range (s+2), (rationalRow α s n).weight) := hasSum_sum_of_ne_finset_zero hz
  have hprefix : (∑ i ∈ Finset.range s, (rationalRow α s i).weight) =
      ∑ i ∈ Finset.range s, rowMass α i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [rationalRow,ite_eq_left (Finset.mem_range.mp hi),ordinaryRow_weight]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,hprefix,add_assoc] at hsum
  rw [← rational_mass_total hα hs he hr]
  simpa only [rationalRow,lt_self_iff_false,Nat.not_succ_lt_self,ite_false,ite_true,
    Nat.succ_ne_self,DetRow.weight,DetRow.mass,DetRow.terminal,terminalMass] using hsum

end XXZ.Step70.Angles
end
