import ReadCycTop

/-! Extend the identity from the regular spectral parameters by continuity
of the finite products. No analytic continuation hypothesis is needed. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends.Reading.Cyc
open Complex Step61.Site.Fusion Matrix Filter
open scoped Topology

variable (c : Resonance.Model)

private theorem step_cont (e : ℂ) (x y : Bool) (i j : Fin c.s) :
    Continuous (fun v => step c e v x y i j) := by
  cases x <;> cases y
  · simp only [Ends.a,Matrix.diagonal_apply]
    by_cases h : i=j <;> simp only [h,ite_true,ite_false] <;> fun_prop
  · simp only [Ends.b]
    exact continuous_const
  · simp only [Ends.lower]
    exact continuous_const
  simp only [Ends.d,Matrix.diagonal_apply]
  by_cases h : i=j <;> simp only [h,ite_true,ite_false] <;> fun_prop

theorem word_cont (e : ℂ) (xs : List Bool) (k : ℕ) (i j : Fin c.s) :
    Continuous (fun v => word c e false xs v k i j) := by
  induction xs generalizing k i with
  | nil => exact continuous_const
  | cons x xs ih =>
    have hh (a : Bool) (l : ℕ) :
        Continuous (fun v =>
          (step c e v x a * word c e false xs (v+c.eta 0) l) i j) := by
      simp only [Matrix.mul_apply]
      apply continuous_finsetSum
      intro u _
      exact (step_cont c e x a i u).mul ((ih l u).comp (continuous_id.add continuous_const))
    cases k
    · simp only [word_cons,act,ite_true,add_zero]
      exact hh false 0
    simp only [word_cons,act,Nat.succ_ne_zero,ite_false]
    exact (hh _ _).add (hh _ _)

theorem R_cont (e : ℂ) (n : ℕ) (i j : Fin (n+1)) (k l : Fin c.s) :
    Continuous (fun v => R c e v n i j k l) := word_cont c e _ _ k l

theorem compare (hp : c.p.Coprime c.s) (e v : ℂ)
    (hx : ∀ z, Exchanges c e z (X c e z))
    (hy : ∀ z, Exchanges c e z (Y c e z)) :
    X c e v = factor c e v • Y c e v := by
  apply Matrix.ext
  intro a b
  have h₁ : Continuous (fun z => X c e z a b) := by
    simp only [X,flatten,Matrix.of_apply,J,invJ,mul_diagonal,diagonal_mul,smul_mul_assoc,
      one_mul,mul_smul_comm,mul_one,submatrix_apply,Matrix.smul_apply,smul_eq_mul]
    exact continuous_const.mul (continuous_const.mul (R_cont c e _ _ _ _ _))
  have h₂ : Continuous (fun z => (factor c e z • Y c e z) a b) := by
    simp only [Matrix.smul_apply,smul_eq_mul,Y,flatten,Matrix.of_apply]
    apply Continuous.mul
    · unfold factor
      fun_prop
    exact (R_cont c e _ _ _ _ _).comp (continuous_id.add continuous_const)
  apply tendsto_nhds_unique_of_eventuallyEq
    ((h₁.tendsto v).mono_left (nhdsWithin_le_nhds (s := ({v} : Set ℂ)ᶜ)))
    ((h₂.tendsto v).mono_left nhdsWithin_le_nhds)
  filter_upwards [generic c e v] with z hz
  exact congrArg (fun M : Operator c => M a b)
    (compare_regular c hp hz (hx z) (hy z))

theorem cyclic_intertwines (hp : c.p.Coprime c.s) (e v : ℂ)
    (hx : ∀ z, Exchanges c e z (X c e z))
    (hy : ∀ z, Exchanges c e z (Y c e z)) :
    J c * (R c e v c.s).submatrix c.enter c.enter =
      factor c e v • (R c e (v+c.eta 0) (c.s-2) * J c) := by
  have hm : J c * (R c e v c.s).submatrix c.enter c.enter * invJ c =
      factor c e v • R c e (v+c.eta 0) (c.s-2) := by
    ext i j k l
    exact congrArg (fun M : Operator c => M (i,k) (j,l)) (compare c hp e v hx hy)
  have h := congrArg (fun M => M * J c) hm
  rw [Matrix.mul_assoc _ (invJ c), (inverse c hp).2,mul_one,smul_mul_assoc] at h
  exact h

#print axioms R_cont
#print axioms compare
#print axioms cyclic_intertwines
end XXZ.StringsIX.Highest.Ends.Reading.Cyc
end
