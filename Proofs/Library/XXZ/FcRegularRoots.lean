import XXZ.FcExcluded
import XXZ.FcRootMap
import XXZ.FcSites

/-! A uniform polynomial exclusion in Q,T coefficients. The site
polynomial is required to equal the actual output of the free-end map. -/
noncomputable section
open Complex MvPolynomial
namespace XXZ.Step37.FcPairing
open FcWronskian

variable {n : ℕ}

def rootRequirements (η : ℂ) (w : Index n → ℂ) : Prop :=
  Function.Injective (fun i => w (.inl i)) ∧ ∀ i : Fin n,
    (w (.inl i) ≠ 0 ∧ 1 + w (.inl i) ≠ 0) ∧
    (T n w).eval (w (.inl i)) ≠ 0 ∧
    ∀ j : Fin n, shifted η (w (.inl i)) (w (.inl j)) ≠ 0

theorem impose_requirements {η : ℂ} (hη : sinh η ≠ 0) :
    imposed (rootRequirements (n := n) η) := by
  refine (impose_injective n).and (imposed_all fun i => ?_)
  have h1 : imposed (fun w : Index n → ℂ => w (.inl i) ≠ 0) := by
    refine (imposed_of (X (Sum.inl i : Index n)) (fun _ => 1) (by simp)).imp ?_
    simp
  have h2 : imposed (fun w : Index n → ℂ => 1 + w (.inl i) ≠ 0) := by
    refine (imposed_of (1 + X (Sum.inl i : Index n)) 0 (by simp)).imp ?_
    simp
  exact (h1.and h2).and ((impose_T i).and (imposed_all fun j => impose_shift hη i j))

theorem rootRequirements.regular {η : ℂ} (hη : sinh η ≠ 0) {w : Index n → ℂ}
    (h : rootRequirements η w) {θ : Fin (2*n) → ℂ}
    {x : Index n → ℂ} (hw : ∀ i, eval w (rootCoord n i) = x i)
    (hs : mapCoeff n (cosh η) x = fcSiteCoordinates n θ) :
    ∃ v, Regular η θ x v ∧ ∀ i, s (v i) = w (.inl i) := by
  let v : Fin n → ℂ := fun i => fcShift (w (.inl i))
  have hz (i) : s (v i) = w (.inl i) := fcShift_spec _
  have hQ : Q n x = ∏ i : Fin n, (Polynomial.X - Polynomial.C (s (v i))) := by
    rw [← funext hw, rootCoord_Q]
    simp only [hz]
  have hT : T n x = T n w := by rw [← funext hw,rootCoord_T]
  refine ⟨v,⟨(fcSiteCoordinates_iff _ _ _ _).mp hs,hQ,?_,hη,?_,?_,?_⟩, hz⟩
  · simp only [hz]
    exact h.1
  · intro i
    have hc : cosh (v i) ≠ 0 := by
      have hk := (h.2 i).1.2
      rw [← hz, s, add_comm, ← cosh_sq] at hk
      exact fun e => hk (by simp [e])
    have hk := (h.2 i).1.1
    rw [← hz, s] at hk
    rw [sinh_two_mul]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (fun e => hk (by simp [e]))) hc
  · intro i
    rw [values,hT,hz]
    exact (h.2 i).2.1
  · intro e he i
    have hm (j : Fin n) : s (v i+e) - s (v j) ≠ 0 := by
      have a := (h.2 i).2.2 j
      rw [← hz, ← hz j, shifted_eq] at a
      rcases he with rfl | rfl
      · exact left_ne_zero_of_mul a
      simpa only [sub_eq_add_neg] using right_ne_zero_of_mul a
    have hi := hm i
    rw [s_sub, show v i+e+v i = 2*v i+e by ring] at hi
    have hd : sinh (2*v i+e) ≠ 0 := right_ne_zero_of_mul hi
    refine ⟨hd,?_,?_⟩
    · rw [show 2*v i+e = 2*(v i+e/2) by ring, sinh_two_mul] at hd
      rw [s, add_comm, ← cosh_sq]
      exact pow_ne_zero 2 (right_ne_zero_of_mul hd)
    rw [hQ,Polynomial.eval_prod]
    simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hm j)

theorem generic_regular (n : ℕ) {η : ℝ} (hη : 0 < η) :
    imposed (fun x : Index n → ℂ => ∀ θ : Fin (2*n) → ℂ,
      mapCoeff n (cosh η) x = fcSiteCoordinates n θ → ∃ v, Regular η θ x v) := by
  have hh : sinh (η : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh, Complex.ofReal_ne_zero]
    exact (Real.sinh_pos_iff.mpr hη).ne'
  obtain ⟨p,hp,ht⟩ := impose_requirements (n := n) hh
  have hfin := rootCoord_finite n
  obtain ⟨b,hb,k⟩ := WeightedMap.avoid (rootCoord n) hp
  refine ⟨b,hb,fun x hx θ hs => ?_⟩
  obtain ⟨w,hw⟩ := WeightedMap.surjective (rootCoord n) x
  obtain ⟨v,hv,_⟩ := (ht w (k x w hx hw)).regular hh hw hs
  exact ⟨v,hv⟩

end XXZ.Step37.FcPairing
