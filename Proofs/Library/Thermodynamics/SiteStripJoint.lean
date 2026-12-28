import XXZ.PhaseFourSiteStripScalar
import XXZ.PhaseFourSiteStripExponential
import XXZ.PhaseFourSiteLightJoint
import XXZ.PhaseFourSiteLightInterior

/-! Both estimates hold for the same columns, for every fixed
order and every interior point. -/
noncomputable section
open Real Metric Filter Finset
open scoped Topology
namespace XXZ.Step70.Fusion.Band
open Step33 Angles Angles.Potential Step61.Site.Fusion.Spin.Pass
attribute [local instance] period
variable {u : ℕ → ℝ} {a : ℝ}

def inside (a : ℝ) (M : ℕ) (i : ℤ) (z : ℂ) := z.re≠0 ∧ ∃ b j, InStrip M b i j a z.im

def singleTerm (d : ∀ n, Step65.Physical.Data n (u n)) (n M : ℕ) (z : ℂ) (r : Word n) :=
  probe (d n) r M z

def Both (d : ∀ n, Step65.Physical.Data n (u n)) (r : ∀ n, Word n) (a : ℝ) :=
  Retained (inside a) (fun n => error (d n)) r ∧
    SingleRetained (Single.Admissible (π*a)) (singleTerm d) r

theorem Both.small {d : ∀ n, Step65.Physical.Data n (u n)} {r : ∀ n, Word n} (h : Both d r a)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) : Small d r a :=
  fun z i M hx hz => h.1 z i M ⟨hx,representative ha hi hz⟩

theorem complete (d : ∀ n, Step65.Physical.Data n (u n))
    (hu : Tendsto u atTop (𝓝 a)) (hm : ∀ n, u n ∈ Set.Ioo (0:ℝ) 1) (hi' : ∀ n, Irrational (u n)) :
    ∃ E : ∀ n, Finset (Word n), (∀ n, ((E n).card:ℝ) ≤ budget n) ∧
      ∀ r : ∀ n, Word n, (∀ᶠ n in atTop, r n ∉ E n) → Both d r a := by
  have hg : LocalEstimate (inside a) (fun n => error (d n)) := by
    intro z i M h
    obtain ⟨C,r,hC,hr,hr',he⟩ := local_product h.1 h.2
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp he
    obtain ⟨R,hR,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem hV (Complex.continuous_re.continuousAt.eventually_ne h.1))
    refine ⟨C,r,R,hC,hr,hr',hR,?_⟩
    filter_upwards [hu.eventually hU] with n hn
    constructor
    · intro l w hw
      exact (error_analytic (d n) M i l (hK hw).2).differentiableAt.differentiableWithinAt
    intro w hw
    exact hUV (a:=(u n,w)) ⟨hn,(hK (sphere_subset_closedBall hw)).1⟩ (hm n) (hi' n) n (d n)
  have hf : SingleEstimate (Single.Admissible (π*a)) (singleTerm d) := by
    intro z q M h
    obtain ⟨C,r,hC,hr,hr',he⟩ := local_single h
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp he
    obtain ⟨R,hR,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
    refine ⟨C,r,R,hC,hr,hr',hR,?_⟩
    filter_upwards [hu.eventually hU] with n hn
    constructor
    · intro l w hw
      exact (analytic_probe (d n) l M
        (hUV (a:=(u n,w)) ⟨hn,hK hw⟩).1).differentiableAt.differentiableWithinAt
    intro w hw
    exact (hUV (a:=(u n,w)) ⟨hn,hK (sphere_subset_closedBall hw)⟩).2 n (d n)
  exact joint hg hf (fun n => sector_card (2*n) n)

end XXZ.Step70.Fusion.Band
end

/-! At the horizontal midline, apply the strict rational tests
to the moving arguments. Their contribution to the normal
derivative is determined by the first variation of the positive
tridiagonal bound. -/
noncomputable section
open Real Filter Metric
open scoped Topology
namespace XXZ.Step70.Fusion.Band
open Step33 Angles Step61.Site.Fusion.Spin.Pass
variable {u : ℕ → ℝ} {a x t : ℝ} {b : Bool} {M : ℕ}
  {d : ∀ n, Step65.Physical.Data n (u n)} {r : ∀ n, Word n}

def centered (M : ℕ) (b : Bool) (d : ∀ n, Step65.Physical.Data n (u n))
    (r : ∀ n, Word n) (n : ℕ) (z : ℂ) :=
  probe (d n) (r n) M (Single.left M b (π*u n) z.re z.im)

theorem Both.upper (h : Both d r a) (hu : Tendsto u atTop (𝓝 a)) {B : ℝ}
    (hn : ∀ᶠ n in atTop, centered M b d r n (x+t*Complex.I) ≠ 0)
    (ht : Single.Ready M b B (π*a) (Single.left M b (π*a) x t)) :
    Single.UpperLimit (fun n => Single.values (centered M b d r) n (x+t*Complex.I))
      (Single.major M b B (π*a) x t) := by
  have hp := ht.pos
  rw [Single.left_rate] at hp
  apply Single.upper_log (half_pos hp) hn
  intro q hq
  have he : Single.Admissible (π*a) M q (Single.left M b (π*a) x t) :=
    ⟨b,B,ht,by rwa [Single.left_rate]⟩
  obtain ⟨R,hR,hf⟩ := h.2 _ _ _ he
  have hc : Continuous (fun a => Single.left M b (π*a) x t) := by unfold Single.left;fun_prop
  filter_upwards [hf,((hc.tendsto a).comp hu).eventually (closedBall_mem_nhds _ hR)] with n hn hw
  simpa [centered,singleTerm] using hn _ hw

theorem Both.tangent (h : Both d r a) (hu : Tendsto u atTop (𝓝 a))
    (hp : Single.Positive M b (π*a)) (hx : x ≠ 0) {S : Set ℂ} (hs : IsOpen S)
    (hc : (x:ℂ) ∈ S) (hr : Single.Regular (centered M b d r) S) :
    Single.Tangent (Single.values (centered M b d r)) (Single.predicted M b (π*a))
      (Single.gradient M b (π*a)) x Complex.I := by
  obtain ⟨B,hB⟩ := Single.ready_center hp hx
  have hv : Tendsto (fun t : ℝ => (x:ℂ)+t*Complex.I) (𝓝 0) (𝓝 (x:ℂ)) := by
    simpa using (show Continuous (fun t : ℝ => (x:ℂ)+t*Complex.I) by fun_prop).tendsto 0
  refine ⟨Single.major M b B (π*a) x,?_,?_,?_⟩
  · rw [Single.major_zero,Single.predicted_real,Single.expected_zero]
  · rw [Single.predicted_normal _ _ _ hx]
    exact Single.major_deriv _ _ _ _ hx
  filter_upwards [hB,hv.eventually (hs.mem_nhds hc)] with t ht ht'
  obtain ⟨K,R,hR,hh⟩ := hr _ ht'
  exact h.upper hu (hh.mono fun _ he => (he _ (mem_ball_self hR)).ne) ht

end XXZ.Step70.Fusion.Band
end

/-! Fixed order. Use the entire connected part of the strip
on the same side of the imaginary axis as the requested point. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Fusion.Band
variable {M : ℕ} {b : Bool} {a t x : ℝ}

theorem Region.shorter (h : Region M b a t) {y : ℝ} (hy : |y| ≤ |t|) : Region M b a y := by
  have ht := h.angle
  have hb : |sin y| ≤ |sin t| := by
    rw [abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos]),
      abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos])]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg y,pi_pos]) ht.le hy
  have he := pow_le_pow_left₀ (abs_nonneg (sin y)) hb 2
  rw [sq_abs,sq_abs] at he
  exact ⟨hy.trans_lt ht,h.regular,h.link,fun k hk hd => he.trans_lt (h.side k hk hd)⟩

theorem Region.positive (h : Region M b a t) : Single.Positive (M+1) b (π*a) := by
  intro k hk hd
  rw [Single.link,Nat.cast_add,Nat.cast_one,show (M:ℝ)+1+1-k=((M+2-k:ℕ):ℝ) by
    push_cast [Nat.cast_sub (show k≤M+2 by omega)];ring]
  exact h.link k hk hd

def part (M : ℕ) (b : Bool) (a x : ℝ) := {w : ℂ | 0<x*w.re ∧ Region M b a w.im}

theorem open_part (M : ℕ) (b : Bool) (a x : ℝ) : IsOpen (part M b a x) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro z hz
  have h₀ : Continuous (fun z : ℂ => x*z.re) := continuous_const.mul Complex.continuous_re
  have h₁ : Continuous (fun z : ℂ => (a,z.im)) := continuous_const.prodMk Complex.continuous_im
  exact ((h₀.tendsto z).eventually (lt_mem_nhds hz.1)).and ((h₁.tendsto z).eventually hz.2.near)

theorem connected_part (M : ℕ) (b : Bool) (a x : ℝ) : IsPreconnected (part M b a x) := by
  refine Convex.isPreconnected ?_
  intro z hz w hw u v hu hv he
  have hl : |(u • z + v • w).im| ≤ max |z.im| |w.im| := by
    rw [Complex.add_im,Complex.smul_im,Complex.smul_im,smul_eq_mul,smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
    have h := add_le_add (mul_le_mul_of_nonneg_left (le_max_left |z.im| |w.im|) hu)
      (mul_le_mul_of_nonneg_left (le_max_right |z.im| |w.im|) hv)
    rwa [←add_mul,he,one_mul] at h
  constructor
  · rw [Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
    rcases hu.eq_or_lt with hu|hu
    · rw [←hu,zero_add] at he
      rw [←hu,he,zero_mul,one_mul,zero_add]
      exact hw.1
    linarith [mul_pos hu hz.1,mul_nonneg hv hw.1.le]
  rcases le_max_iff.mp hl with h|h
  · exact hz.2.shorter h
  exact hw.2.shorter h

theorem center_part (h : Region M b a t) (hx : x ≠ 0) : (x:ℂ) ∈ part M b a x :=
  ⟨by simpa [sq] using sq_pos_of_ne_zero hx,h.shorter (by simp)⟩

theorem segment_part (h : Region M b a t) (hx : x ≠ 0)
    (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    (x:ℂ)+y*(t*Complex.I) ∈ part M b a x := by
  constructor
  · simpa [sq] using sq_pos_of_ne_zero hx
  apply h.shorter
  simp [abs_mul,abs_of_nonneg hy.1,mul_le_of_le_one_left (abs_nonneg t) hy.2]

end XXZ.Step70.Fusion.Band
end

