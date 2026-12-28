import StringsIX.OppIXMidSamples

/-! The same multiplier acts on every factor at every level when v
is translated by nπi. For real open fields it is one. For a Hermitian
twist it is (-1)^(|n|L). The sign of the Baxter polynomial cancels
between the two vertices and the two denominators in every summand. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Matrix Finset Complex Filter
open scoped Topology
set_option maxHeartbeats 600000
open AnnalsGibbs.Q.Generic AnnalsGibbs.Gibbs.Bond Selection WithLp

variable {per : Bool} {L N : ℕ} {t b g : ℝ} {u : ℂ}
  {V : Frame L N} {f : Values L N} {a : Coeff L N}
open scoped ComplexConjugate
open XXZ.StringsIX.Segment (HalfPeriod)
variable {δ σ : ℂ} {D : ℕ}

theorem integer_shift (n : ℤ) :
    HalfPeriod (n*(Real.pi:ℂ)*I) ((-1:ℂ)^n.natAbs) := by
  have aux (k : ℕ) : HalfPeriod (k*(Real.pi:ℂ)*I) ((-1:ℂ)^k) :=
    ⟨by rw [pow_right_comm,neg_one_sq,one_pow],Ends.sinh_period k,Twisted.cosh_period k⟩
  rcases Int.eq_nat_or_neg n with ⟨k,rfl|rfl⟩
  · simpa only [Int.cast_natCast,Int.natAbs_natCast] using aux k
  simpa only [Int.cast_neg,Int.cast_natCast,neg_mul,Int.natAbs_neg,Int.natAbs_natCast] using (aux k).neg

private theorem open_edge_translate (h : HalfPeriod δ σ) (e : Ends) (L : ℕ) (v : ℂ) (j : ℕ) :
    e.edge L (v+δ) j = e.edge L v j := by
  have hu (l : ℕ) : e.u (v+δ) l = e.u v l + δ := by unfold Ends.u; ring
  have h₂ : sinh (2*(e.u v j+δ)) = sinh (2*e.u v j) := by
    rw [show 2*(e.u v j+δ) = 2*e.u v j+δ+δ by ring,h.sh,h.sh,←mul_assoc,←pow_two,h.sq,one_mul]
  have hr : e.r (v+δ) j = e.r v j := by
    simp only [Ends.r,hu,h.boundary,neg_add,h.neg.boundary]
  rw [Ends.edge,Ends.edge,Ends.coeff,Ends.coeff,hr,hu,h₂,neg_add,h.neg.boundary,h.sh,
    mul_pow,pow_mul σ,h.sq,one_pow,one_mul]

theorem edge_translate (h : HalfPeriod δ σ) (per : Bool) (L : ℕ) (t b g : ℝ) (v : ℂ) (j : ℕ) :
    edgeAt per L t b g (v+δ) j = signAt per L σ * edgeAt per L t b g v j := by
  cases per
  · simp only [edgeAt,signAt,Bool.false_eq_true,ite_false,one_mul,open_edge_translate h]
  have hu : (Twisted.grid t).u (v+δ) j = (Twisted.grid t).u v j + δ := by unfold Ends.u; ring
  simp only [edgeAt,signAt,ite_true,Twisted.edge,hu,h.sh,mul_pow]
  ring

private theorem scale_sum {q q' h h' : ℕ → ℂ} {r c : ℂ} (hr : r ≠ 0)
    (hq : ∀ j, q' j = r * q j) (hh : ∀ j, h' j = c * h j) (i k : ℕ) :
    Inversion.F q' h' i k = c * Inversion.F q h i k := by
  rw [Inversion.F,Inversion.F,hq,hq,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hh,hq,hq,mul_mul_mul_comm r (q i),mul_mul_mul_comm r (q j),←mul_div_assoc,
    mul_assoc (r*r),mul_div_mul_left _ _ (mul_ne_zero hr hr)]
  ring

theorem factor_translate (hf : Fixed per L N t b g V f a) (i : Sector L N)
    (hu : u.re ≠ 0) (h : HalfPeriod δ σ) (hw : (u+δ).re ≠ 0) (M k : ℕ) :
    factor per M L t b g (f i) k (u+δ) =
      signAt per L σ * factor per M L t b g (f i) k u := by
  have ht : Tendsto (fun v => v+δ) (𝓝[≠] u) (𝓝[≠] (u+δ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((show Continuous (fun v : ℂ => v+δ) by fun_prop).tendsto u).mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    change v ≠ u at hv
    change v+δ ≠ u+δ
    exact fun he => hv (add_right_cancel he)
  let D := k+(M+1)
  have hA := (spec_analytic hu (hf.analytic i) per M L t b g k).continuousAt
  have hB := (spec_analytic hw (hf.analytic i) per M L t b g k).continuousAt
  have h₁ : Tendsto (fun v => factor per M L t b g (f i) k (v+δ)) (𝓝[≠] u)
      (𝓝 (factor per M L t b g (f i) k (u+δ))) :=
    hB.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
  have h₂ : Tendsto (fun v => signAt per L σ * factor per M L t b g (f i) k v) (𝓝[≠] u)
      (𝓝 (signAt per L σ * factor per M L t b g (f i) k u)) :=
    (hA.tendsto.mono_left nhdsWithin_le_nhds).const_mul _
  refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ ?_
  filter_upwards [vertex_regular hf i (D+1) u,ht.eventually (vertex_regular hf i (D+1) (u+δ)),
    (Complex.continuous_re.continuousAt.eventually_ne hu).filter_mono nhdsWithin_le_nhds,
    ht.eventually ((Complex.continuous_re.continuousAt.eventually_ne hw).filter_mono nhdsWithin_le_nhds)]
    with v hq hq' hv hv'
  rw [factor_sum hf i hv' hq' M k (Nat.le_succ D),factor_sum hf i hv hq M k (Nat.le_succ D)]
  exact scale_sum (signAt_nonzero h per N) (vertex_translate h per t b g f a i v)
    (edge_translate h per L t b g v) _ _

def multiplier (per : Bool) (L : ℕ) (n : ℤ) := signAt per L ((-1:ℂ)^n.natAbs)

theorem multiplier_norm (per : Bool) (L : ℕ) (n : ℤ) : ‖multiplier per L n‖ = 1 :=
  signAt_norm (integer_shift n) per L

theorem factor_period (hf : Fixed per L N t b g V f a) (i : Sector L N)
    (hu : u.re ≠ 0) (n : ℤ) (M k : ℕ) :
    factor per M L t b g (f i) k (u+n*(Real.pi:ℂ)*I) =
      multiplier per L n * factor per M L t b g (f i) k u :=
  factor_translate hf i hu (integer_shift n) (by simpa using hu) M k

#print axioms XXZ.StringsIX.Resonance.Opp.General.integer_shift
#print axioms XXZ.StringsIX.Resonance.Opp.General.edge_translate
#print axioms XXZ.StringsIX.Resonance.Opp.General.factor_translate
#print axioms XXZ.StringsIX.Resonance.Opp.General.multiplier_norm
#print axioms XXZ.StringsIX.Resonance.Opp.General.factor_period
end XXZ.StringsIX.Resonance.Opp.General
end
