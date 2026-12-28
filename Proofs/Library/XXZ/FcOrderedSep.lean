import XXZ.FcRegularRoots
import XXZ.BetheGenericPairedPoints

/-! Finite exclusion for the rapidities used at the paired sites.
The polynomial constraints live on the ordered roots of Q. -/
noncomputable section
open Complex MvPolynomial
namespace XXZ.Step37.FcPairing
open FcWronskian Bethe
variable {n : ℕ}

theorem cosh_of_s (z : ℂ) : cosh (2*z) = 1 + 2 * s z := by
  rw [cosh_two_mul, cosh_sq, s]
  ring

private theorem exp_eq_s {x y : ℂ} (eq : exp (2*x) = exp (2*y)) : s x = s y := by
  have e : cosh (2*x) = cosh (2*y) := by simp only [cosh,exp_neg,eq]
  rw [cosh_of_s,cosh_of_s] at e
  linear_combination e / 2

def sepCond (i j : Fin n) (c : ℂ) (w : Index n → ℂ) : Prop :=
  ∀ x y : ℂ, s x = w (.inl i) → s y = w (.inl j) →
    exp (2*x) = c * exp (2*y) → i = j ∧ c = 1

theorem impose_pair (i j : Fin n) (c : ℂ) : imposed (sepCond i j c) := by
  by_cases hc : c = 0
  · exact ⟨1,one_ne_zero,fun _ _ _ _ _ _ e => by simp [hc] at e⟩
  let e := log c/2
  have he : exp (2*e) = c := by rw [show 2*e = log c by unfold e; ring, exp_log hc]
  by_cases h : sinh e = 0
  · have e1 : c = 1 := by
      have hs : exp e = exp (-e) := sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right two_ne_zero)
      rw [← he, two_mul, exp_add, ← show exp e * exp (-e) = exp e * exp e by rw [hs], ← exp_add, add_neg_cancel, exp_zero]
    refine (impose_injective n).imp ?_
    intro w hw x y hx hy eq
    rw [e1,one_mul] at eq
    exact ⟨hw (hx.symm.trans ((exp_eq_s eq).trans hy)),e1⟩
  refine (impose_shift h j i).imp ?_
  intro w hw x y hx hy eq
  have heq : s x = s (y+e) := exp_eq_s (by rw [mul_add,exp_add,he,eq,mul_comm c])
  rw [← hy,← hx,shifted_eq] at hw
  exact (hw (by rw [heq,sub_self,zero_mul])).elim

def halfShift (η : ℂ) (v : Fin n → ℂ) (i : Fin n) := v i - η/2

theorem impose_single (i : Fin n) (c : ℂ) :
    imposed (fun w : Index n → ℂ => ∀ z, s z = w (.inl i) → exp (2*z) ≠ c) := by
  let p : MvPolynomial (Index n) ℂ := 1 + 2 * X (.inl i) - C (siteAbscissa c)
  let w : Index n → ℂ := fun _ => siteAbscissa c / 2
  refine (imposed_of p w ?_).imp ?_
  · simp [p,w]; ring_nf; norm_num
  intro x hx z hz eq
  apply hx
  simp [p,←hz,←eq,siteAbscissa,←cosh_of_s,cosh,exp_neg]

theorem impose_separation (n : ℕ) (η : ℂ) (B : Finset ℂ) :
    imposed (fun w : Index n → ℂ => ∀ v : Fin n → ℂ,
        (∀ i, s (v i) = w (.inl i)) → (∀ i, sinh (2*v i) ≠ 0) →
        SeparatedRapidities B (fun i => exp (2*halfShift η v i))) := by
  have singles := imposed_all (fun i : Fin n => imposed_all (fun c : B =>
    impose_single i (c.val * exp η)))
  have pairs := imposed_all (fun i : Fin n => imposed_all (fun j : Fin n =>
    imposed_all (fun c : B => (impose_pair i j c.val).and
      (impose_pair i j (c.val * (exp η)^2)))))
  refine (singles.and pairs).imp ?_
  rintro w ⟨hs,hp⟩ v hv hmid
  have ht (i) : exp (2*v i) = exp (2*halfShift η v i) * exp η := by
    rw [← exp_add]; congr 1; unfold halfShift; ring
  unfold SeparatedRapidities
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i c h hc
    exact hs i ⟨c,h⟩ (v i) (hv i) (by rw [ht,hc])
  · intro i j hn c h hc
    exact hn (((hp i j ⟨c,h⟩).1 (v i) (v j) (hv i) (hv j))
      (by change _ = c * _; rw [ht i,ht j,hc,mul_assoc])).1
  intro i j c h hc
  have eq : exp (2*v i) = c * exp η ^ 2 * exp (2*(-v j)) := by
    rw [mul_neg,exp_neg, ← div_eq_mul_inv,eq_div_iff (exp_ne_zero _), ht i, ht j,←hc]
    ring
  have hm := (hp i j ⟨c,h⟩).2 (v i) (-v j) (hv i) (by simpa [s] using hv j) eq
  change i = j ∧ c * exp η ^ 2 = 1 at hm
  rw [hm.1,hm.2,one_mul,mul_neg] at eq
  exact hmid j (by simp only [sinh,eq,sub_self,zero_div])

theorem generic_separation (n : ℕ) {η : ℝ} (hη : 0 < η) :
    imposed (fun x : Index n → ℂ => ∀ θ : Fin (2*n) → ℂ,
      mapCoeff n (cosh η) x = fcSiteCoordinates n θ → ∃ v, Regular η θ x v ∧
      SeparatedRapidities (shiftedForbiddenPowers (exp η) 8)
        (fun i => exp (2 * halfShift η v i))) := by
  have hh : sinh (η : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh, Complex.ofReal_ne_zero]
    exact (Real.sinh_pos_iff.mpr hη).ne'
  obtain ⟨p,hp,ht⟩ := (impose_requirements hh).and
    (impose_separation n η (shiftedForbiddenPowers (exp η) 8))
  have hfin := rootCoord_finite n
  obtain ⟨b,hb,k⟩ := WeightedMap.avoid (rootCoord n) hp
  refine ⟨b,hb,fun x hx θ hs => ?_⟩
  obtain ⟨w,hw⟩ := WeightedMap.surjective (rootCoord n) x
  obtain ⟨r,s⟩ := ht w (k x w hx hw)
  obtain ⟨v,hv,hz⟩ := r.regular hh hw hs
  exact ⟨v,hv,s v hz hv.middle⟩

end XXZ.Step37.FcPairing
