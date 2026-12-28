import StringsIX.OpSegTranslate
import AnnalsGibbs.PVIIICycle

/-! Changing the representative of the initial angle changes the
periodic Baxter polynomial by a common sign and leaves the open
Baxter polynomial unchanged. The corresponding edge factors are
common on the translated segment, so both ratios are preserved. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder.Fusion Complex Finset
set_option maxHeartbeats 1300000

variable {δ σ : ℂ}
structure HalfPeriod (δ σ : ℂ) : Prop where
  sq : σ ^ 2 = 1
  sh : ∀ z : ℂ, sinh (z+δ) = σ * sinh z
  ch : ∀ z : ℂ, cosh (z+δ) = σ * cosh z

theorem HalfPeriod.nonzero (h : HalfPeriod δ σ) : σ ≠ 0 :=
  fun he => by have := h.sq; simp [he] at this

theorem HalfPeriod.neg (h : HalfPeriod δ σ) : HalfPeriod (-δ) σ := by
  refine ⟨h.sq,?_,?_⟩
  · intro z
    have he := h.sh (-z)
    rw [sinh_neg,show -z+δ = -(z+ -δ) by ring,sinh_neg,mul_neg] at he
    exact neg_injective he
  intro z
  have he := h.ch (-z)
  rw [cosh_neg,show -z+δ = -(z+ -δ) by ring,cosh_neg] at he
  exact he

theorem int_shift (k : ℤ) : ∃ σ, HalfPeriod (k*(Real.pi:ℂ)*I) σ := by
  have aux (r : ℕ) : HalfPeriod (r*(Real.pi:ℂ)*I) ((-1:ℂ)^r) :=
    ⟨by rw [pow_right_comm,neg_one_sq,one_pow],Ends.sinh_period r,Twisted.cosh_period r⟩
  rcases Int.eq_nat_or_neg k with ⟨r,rfl|rfl⟩
  · rw [Int.cast_natCast]; exact ⟨_,aux r⟩
  rw [Int.cast_neg,Int.cast_natCast,neg_mul,neg_mul]
  exact ⟨_,(aux r).neg⟩

theorem HalfPeriod.boundary (h : HalfPeriod δ σ) (e : Ends) (z : ℂ) :
    e.B (z+δ) = e.B z := by
  have hb (g : ℝ) : e.b g (z+δ) = σ*e.b g z := by
    simp only [Ends.b,Q.boundary,h.ch,h.sh]
    ring
  change e.b e.plus (z+δ) * e.b e.minus (z+δ) = e.b e.plus z * e.b e.minus z
  rw [hb,hb,mul_mul_mul_comm,← pow_two,h.sq,one_mul]

variable {v v' : ℂ} {i D L N : ℕ} {τ : ℂ → ℂ}

theorem HalfPeriod.open_translation (h : HalfPeriod δ σ) (e : Ends)
    (hv : v.re ≠ 0) (he : e.u v i = v'+δ)
    (L D : ℕ) (τ : ℂ → ℂ) (c : Fin (N+1) → ℂ) :
    let f := (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).eval c
    Translation (e.sample f v) (e.edge L v) (e.sample f v') (e.edge L v') i D := by
  have hu (j : ℕ) : e.u v (i+j) = e.u v' j + δ := by
    rw [show e.u v (i+j) = e.u v i+j*e.η by simp [Ends.u,add_mul,add_assoc],he,Ends.u]
    ring
  have hr : e.r v i ≠ 0 := by
    intro hz
    have hh := e.coeff_ne hv i
    simp [Ends.coeff,hz] at hh
  refine ⟨⟨1,e.r v i,one_ne_zero,hr,fun j _ => ⟨?_,?_⟩⟩⟩
  · simp only [Ends.sample,Q.Equation.eval,Q.openEnds,dotProduct,hu,one_mul]
    rw [show (2*(e.u v' j+δ)-e.η)/2 = (2*e.u v' j-e.η)/2+δ by ring,h.sh,mul_pow,h.sq,one_mul]
  have hh : e.r v (i+j) = e.r v i * e.r v' j := by
    simp only [Ends.r,prod_range_add,hu,h.boundary,neg_add,h.neg.boundary]
  have h₂ : sinh (2*(e.u v' j+δ)) = sinh (2*e.u v' j) := by
    rw [show 2*(e.u v' j+δ) = 2*e.u v' j+δ+δ by ring,h.sh,h.sh,← mul_assoc,← pow_two,h.sq,one_mul]
  rw [Ends.edge,Ends.edge,Ends.coeff,Ends.coeff,hh,hu,h₂,neg_add,h.neg.boundary,
    h.sh,mul_pow,pow_mul σ,h.sq,one_pow,one_mul]
  ring

theorem HalfPeriod.periodic_translation (h : HalfPeriod δ σ) {a : ℝ}
    (he : (Twisted.grid a).u v i = v'+δ)
    (φ : ℝ) (L D : ℕ) (τ : ℂ → ℂ) (c : Fin (N+1) → ℂ) :
    let f := (Q.periodic L N sinh cosh τ (Twisted.grid a).η (Q.twist φ)).eval c
    Translation ((Twisted.grid a).sample f v) (Twisted.edge a φ L v)
      ((Twisted.grid a).sample f v') (Twisted.edge a φ L v') i D := by
  let e := Twisted.grid a
  change e.u v i = v'+δ at he
  have hu (j : ℕ) : e.u v (i+j) = e.u v' j + δ := by
    rw [show e.u v (i+j) = e.u v i+j*e.η by simp [Ends.u,add_mul,add_assoc],he,Ends.u]
    ring
  refine ⟨⟨σ^N,(Q.twist φ ^ i)⁻¹ * σ^L,pow_ne_zero _ h.nonzero,
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ (Twisted.twist_ne φ))) (pow_ne_zero _ h.nonzero),
    fun j _ => ⟨?_,?_⟩⟩⟩
  · dsimp only [Ends.sample,Q.Equation.eval,Q.periodic,dotProduct]
    unfold e at hu
    rw [hu,show (2*((Twisted.grid a).u v' j+δ)-(Twisted.grid a).η)/2 =
      (2*(Twisted.grid a).u v' j-(Twisted.grid a).η)/2+δ by ring,h.sh,h.ch,Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hs : σ^N = σ^k.val * σ^(N-k.val) := by
      rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)]
    rw [hs,mul_pow,mul_pow]
    ring
  unfold e at hu
  rw [Twisted.edge,Twisted.edge,pow_add,mul_inv,hu,h.sh,mul_pow]
  ring

#print axioms XXZ.StringsIX.Segment.int_shift
#print axioms XXZ.StringsIX.Segment.HalfPeriod.open_translation
#print axioms XXZ.StringsIX.Segment.HalfPeriod.periodic_translation
end XXZ.StringsIX.Segment
end
