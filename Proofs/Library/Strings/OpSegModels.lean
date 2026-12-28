import StringsIX.OpSegFinite
import StringsIX.OpRemainder
import StringsIX.OpRatAnalytic
import StringsIX.PerScalar
import StringsIX.RatScalar

/-! Translate the initial edge of a finite segment. A common multiple
of all h cancels from the normalized product, which allows the segment
to start at i on the original grid. These identities apply to both
choices of boundary condition in each of the three regimes. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open Finset Complex
set_option maxHeartbeats 1100000

theorem F_shift (q h q' h' : ℕ → ℂ) (i : ℕ) (c : ℂ)
    (hq : ∀ j, q (i+j) = q' j) (hh : ∀ j, h (i+j) = c*h' j) (k l : ℕ) :
    F q h (i+k) (i+l) = c * F q' h' k l := by
  rw [F,F,hq,hq,show Ico (i+k) (i+l) = Ico (k+i) (l+i) by rw [Nat.add_comm i k,Nat.add_comm i l],
    ← sum_Ico_add (fun j => h j / (q j * q (j+1))) k l i]
  simp only [hh,hq,Nat.add_assoc,mul_div_assoc,← Finset.mul_sum]
  ring

theorem p_shift {q h q' h' : ℕ → ℂ} {i : ℕ} {c : ℂ}
    (hc : c ≠ 0) (hq : ∀ j, q (i+j) = q' j) (hh : ∀ j, h (i+j) = c*h' j)
    (D : ℕ) : p q h i (i+D) = normalized q' h' D := by
  have he := F_shift q h q' h' i c hq hh
  have h0 := he 0 D
  have ht := hh 0
  rw [Nat.add_zero] at ht h0
  rw [p,A,B,normalized,h0,Nat.add_assoc i D 1,he 1 (D+1),ht,hh,
    mul_mul_mul_comm,mul_mul_mul_comm c (h' 0),mul_div_mul_left _ _ (mul_ne_zero hc hc)]

theorem p_shift_spec {q h q' h' : ℕ → ℂ} {i D : ℕ} {c : ℂ}
    (hc : c ≠ 0) (hq : ∀ j, q (i+j) = q' j) (hh : ∀ j, h (i+j) = c*h' j)
    {s : ℕ → ℕ → ℂ} (he : ∀ k m, k+m ≤ D+1 → s k m = F q' h' k (k+m)) :
    p q h i (i+D) = s 0 D * s 1 D / (h' 0 * h' D) := by
  rw [p_shift hc hq hh,normalized,he 0 D (by omega),he 1 D (by omega),Nat.zero_add,Nat.one_add]

variable {L N D i : ℕ} {τ f : ℂ → ℂ} {v : ℂ} {α φ : ℝ}

theorem open_hyperbolic (e : Ends) (hv : v.re ≠ 0)
    (hf : (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).TQ f)
    (hq : ∀ j ≤ D+1, e.sample f v (i+j) ≠ 0) :
    p (e.sample f v) (e.edge L v) i (i+D) = e.P L D τ (e.u v i) := by
  have hu (j : ℕ) : e.u v (i+j) = e.u (e.u v i) j := by simp [Ends.u,add_mul,add_assoc]
  have hn : (e.u v i).re ≠ 0 := by rwa [e.u_re]
  have hs (j : ℕ) : e.sample f v (i+j) = e.sample f (e.u v i) j := by
    rw [Ends.sample,Ends.sample,hu]
  have ht : ∀ j ≤ D+1, e.sample f (e.u v i) j ≠ 0 := fun j hj => by rw [← hs]; exact hq j hj
  have hr : e.r v i ≠ 0 := by
    intro hz
    have h := e.coeff_ne hv i
    simp only [Ends.coeff,hz,zero_mul,zero_div] at h
    exact h rfl
  refine p_shift_spec hr hs ?_ (e.spec_eq hn hf ht)
  intro j
  simp only [Ends.edge,Ends.coeff,Ends.r,prod_range_add,hu]
  ring

theorem open_sine (e : SineEnds) (hv : Real.sin (2*v.im) ≠ 0)
    (hf : (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).TQ f)
    (hq : ∀ j ≤ D+1, e.sample f v (i+j) ≠ 0) :
    p (e.sample f v) (e.edge L v) i (i+D) = e.P L D τ (e.u v i) := by
  have hu (j : ℕ) : e.u v (i+j) = e.u (e.u v i) j := by simp [SineEnds.u,add_mul,add_assoc]
  have hn : Real.sin (2*(e.u v i).im) ≠ 0 := by rwa [e.u_im]
  have hs (j : ℕ) : e.sample f v (i+j) = e.sample f (e.u v i) j := by
    rw [SineEnds.sample,SineEnds.sample,hu]
  have ht : ∀ j ≤ D+1, e.sample f (e.u v i) j ≠ 0 := fun j hj => by rw [← hs]; exact hq j hj
  have hr : e.r v i ≠ 0 := by
    intro hz
    have h := e.coeff_ne hv i
    simp only [SineEnds.coeff,hz,zero_mul,zero_div] at h
    exact h rfl
  refine p_shift_spec hr hs ?_ (e.spec_eq hn hf ht)
  intro j
  simp only [SineEnds.edge,SineEnds.coeff,SineEnds.r,prod_range_add,hu]
  ring

theorem open_rational (e : RatEnds) (hv : v.re ≠ 0)
    (hf : (Q.openEnds L N id (fun _ => 1) τ I e.plus e.minus).TQ f)
    (hq : ∀ j ≤ D+1, e.sample f v (i+j) ≠ 0) :
    p (e.sample f v) (e.edge L v) i (i+D) = e.P L D τ (e.u v i) := by
  have hu (j : ℕ) : e.u v (i+j) = e.u (e.u v i) j := by simp [RatEnds.u,add_mul,add_assoc]
  have hn : (e.u v i).re ≠ 0 := by rwa [e.u_re]
  have hs (j : ℕ) : e.sample f v (i+j) = e.sample f (e.u v i) j := by
    rw [RatEnds.sample,RatEnds.sample,hu]
  have ht : ∀ j ≤ D+1, e.sample f (e.u v i) j ≠ 0 := fun j hj => by rw [← hs]; exact hq j hj
  have hr : e.rZ 0 v i ≠ 0 := by
    intro hz
    have h := e.coeff_ne hv i
    simp only [RatEnds.coeff,RatEnds.coeffZ,hz,zero_mul,zero_div] at h
    exact h rfl
  refine p_shift_spec hr hs ?_ (e.spec_eq hn hf ht)
  intro j
  simp only [RatEnds.edge,RatEnds.edgeZ,RatEnds.coeffZ,RatEnds.rZ,prod_range_add,hu]
  ring

theorem periodic_hyperbolic (hv : v.re ≠ 0)
    (hf : (Q.periodic L N sinh cosh τ (Twisted.grid α).η (Q.twist φ)).TQ f)
    (hq : ∀ j ≤ D+1, (Twisted.grid α).sample f v (i+j) ≠ 0) :
    p ((Twisted.grid α).sample f v) (Twisted.edge α φ L v) i (i+D) =
      Twisted.P α φ L D τ ((Twisted.grid α).u v i) := by
  let e := Twisted.grid α
  have hu (j : ℕ) : e.u v (i+j) = e.u (e.u v i) j := by simp [Ends.u,add_mul,add_assoc]
  have hn : (e.u v i).re ≠ 0 := by rwa [e.u_re]
  have hs (j : ℕ) : e.sample f v (i+j) = e.sample f (e.u v i) j := by
    rw [Ends.sample,Ends.sample,hu]
  have ht : ∀ j ≤ D+1, e.sample f (e.u v i) j ≠ 0 := fun j hj => by rw [← hs]; exact hq j hj
  refine p_shift_spec (inv_ne_zero (pow_ne_zero i (Twisted.twist_ne φ))) hs ?_
    (Twisted.spec_eq hn hf ht)
  intro j
  unfold e at hu
  rw [Twisted.edge,Twisted.edge,pow_add,mul_inv,hu,mul_assoc]

theorem periodic_sine (hv : Real.sin v.re ≠ 0)
    (hf : (Q.periodic L N sin cos τ (Twisted.grid α).η (Q.twist φ)).TQ f)
    (hq : ∀ j ≤ D+1, (Twisted.grid α).sample f v (i+j) ≠ 0) :
    p ((Twisted.grid α).sample f v) (Twisted.Trig.edge α φ L v) i (i+D) =
      Twisted.Trig.P α φ L D τ ((Twisted.grid α).u v i) := by
  let e := Twisted.grid α
  have hu (j : ℕ) : e.u v (i+j) = e.u (e.u v i) j := by simp [Ends.u,add_mul,add_assoc]
  have hn : Real.sin (e.u v i).re ≠ 0 := by rwa [e.u_re]
  have hs (j : ℕ) : e.sample f v (i+j) = e.sample f (e.u v i) j := by
    rw [Ends.sample,Ends.sample,hu]
  have ht : ∀ j ≤ D+1, e.sample f (e.u v i) j ≠ 0 := fun j hj => by rw [← hs]; exact hq j hj
  refine p_shift_spec (inv_ne_zero (pow_ne_zero i (Twisted.twist_ne φ))) hs ?_
    (Twisted.Trig.spec_eq hn hf ht)
  intro j
  unfold e at hu
  rw [Twisted.Trig.edge,Twisted.Trig.edge,pow_add,mul_inv,hu,mul_assoc]

theorem periodic_rational (hv : v.re ≠ 0)
    (hf : (Q.periodic L N id (fun _ => 1) τ I (Q.twist φ)).TQ f)
    (hq : ∀ j ≤ D+1, (Twisted.grid 1).sample f v (i+j) ≠ 0) :
    p ((Twisted.grid 1).sample f v) (Twisted.Linear.edge φ L v) i (i+D) =
      Twisted.Linear.P φ L D τ ((Twisted.grid 1).u v i) := by
  let e := Twisted.grid 1
  have hu (j : ℕ) : e.u v (i+j) = e.u (e.u v i) j := by simp [Ends.u,add_mul,add_assoc]
  have hn : (e.u v i).re ≠ 0 := by rwa [e.u_re]
  have hs (j : ℕ) : e.sample f v (i+j) = e.sample f (e.u v i) j := by
    rw [Ends.sample,Ends.sample,hu]
  have ht : ∀ j ≤ D+1, e.sample f (e.u v i) j ≠ 0 := fun j hj => by rw [← hs]; exact hq j hj
  refine p_shift_spec (inv_ne_zero (pow_ne_zero i (Twisted.twist_ne φ))) hs ?_
    (Twisted.Linear.spec_eq hn hf ht)
  intro j
  unfold e at hu
  rw [Twisted.Linear.edge,Twisted.Linear.edge,pow_add,mul_inv,hu,mul_assoc]

#print axioms XXZ.StringsIX.Segment.p_shift
#print axioms XXZ.StringsIX.Segment.open_hyperbolic
#print axioms XXZ.StringsIX.Segment.open_sine
#print axioms XXZ.StringsIX.Segment.open_rational
#print axioms XXZ.StringsIX.Segment.periodic_hyperbolic
#print axioms XXZ.StringsIX.Segment.periodic_sine
#print axioms XXZ.StringsIX.Segment.periodic_rational
end XXZ.StringsIX.Segment
end
