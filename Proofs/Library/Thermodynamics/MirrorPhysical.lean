import XXZ.PhaseFourMirrorSite

/-! The sign change acts on the actual, unnormalized double row.
The same conjugation applies to all spectral parameters. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Mirror
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison Det
variable {n : ℕ}

open Step60.Fusion Step61.Orbit Step61.Chart Step61.Auxiliary Bethe
variable {z : ℂ} {w : Index n → ℂ} {τ : ℂ → ℂ}

theorem flip_equation (hs : sinh z ≠ 0) (h : ScalarEquation n z 0 w τ) :
    ScalarEquation n (move z) 0 (transform w) τ := by
  refine ⟨(flip_map hs w).trans h.1,fun u => ?_⟩
  have hn : normDen n (move z) u = -normDen n z u := by
    simp only [normDen,move,←add_assoc,sinh_add_pi_mul_I,Even.neg_pow (even_two_mul _)]
    ring
  have ha : numeratorA (n:=n) 0 (move z) u = -numeratorA (n:=n) 0 z u := by
    simp only [numeratorA,sitePower,s,move,←add_assoc,sinh_add_pi_mul_I,neg_sq]
    ring
  have hd : numeratorD (n:=n) 0 (move z) u = -numeratorD (n:=n) 0 z u := by
    simp only [numeratorD,move,←add_assoc,cosh_add_pi_mul_I]
    ring
  rw [flipQ,hn,ha,hd,s_plus,s_minus,s_triple,reverse_arg,reverse_arg,reverse_arg]
  linear_combination -((-1:ℂ)^n) * h.2 u

def signs (n : ℕ) : FcMat n := diagonal (fun j => Det.Reflection.sign (lift j))

theorem signs_sq (n : ℕ) : signs n * signs n = 1 := by
  rw [signs,diagonal_mul_diagonal]
  simp [Det.Reflection.sign_sq]

theorem signs_det (n : ℕ) : (signs n).det ≠ 0 := by
  have h := congrArg Matrix.det (signs_sq n)
  rw [det_mul,det_one] at h
  exact left_ne_zero_of_mul (h ▸ one_ne_zero : (signs n).det*(signs n).det ≠ 0)

theorem flip_transfer (z u : ℂ) :
    Step60.Fusion.T n (move z) u = signs n * Step60.Fusion.T n z u * signs n := by
  rw [Step60.Fusion.T,Step60.Fusion.T,←transfer_eq_inhomogeneous,
    ←transfer_eq_inhomogeneous,move,←add_assoc,sinh_add_pi_mul_I,sinh_add_pi_mul_I,
    neg_div_neg_eq,div_neg]
  ext i j
  rw [signs,mul_diagonal,diagonal_mul,Det.Reflection.transfer_neg_b]

theorem line (p : Line n) : ∃ τ, ScalarEquation n p.η 0 p.w τ ∧
    ∀ u, Step60.Fusion.T n p.η u *ᵥ p.v = τ u • p.v := by
  have hx : mapCoeff n (cosh p.η) p.w = fcSiteCoordinates n 0 :=
    (fcSiteCoordinates_iff n 0 _ _).mpr (by simpa using p.site_eq)
  have ht (u : FcParameter) : p.τ u * betheDenominator n p.w p.η u.val =
      betheNumerator n p.w p.η u.val := by
    have e (y : ℂ) : (site n (cosh p.η) p.w).eval (s y) = sitePower (n:=n) 0 y := by
      simp only [(fcSiteCoordinates_iff n 0 _ _).mp hx,eval_prod,eval_sub,eval_X,eval_C,
        sitePower,s]
    rw [betheDenominator,betheNumerator,betheD_eq,betheA,e,e]
    change p.τ u * _ = numeratorA (n:=n) 0 p.η u.val / normDen n p.η u.val * _ +
      numeratorD (n:=n) 0 p.η u.val / normDen n p.η u.val * _
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,eq_div_iff (Step60.Fusion.den_ne n p.pos u)]
    rw [←p.solves u]
    ring
  exact physical_equation p.pos p.ne hx ht p.eigen

theorem signed_ne (p : Line n) : signs n *ᵥ p.v ≠ 0 := by
  intro he
  have hh := congrArg (fun u => signs n *ᵥ u) he
  simp only [mulVec_mulVec,signs_sq,one_mulVec,mulVec_zero] at hh
  exact p.ne hh

theorem flip_line (p : Line n) :
    ∃ τ, ScalarEquation n (move p.η) 0 (transform p.w) τ ∧ ∀ u,
      Step60.Fusion.T n (move p.η) u *ᵥ (signs n *ᵥ p.v) = τ u • (signs n *ᵥ p.v) := by
  obtain ⟨τ,h,h'⟩ := line p
  refine ⟨τ,flip_equation (Pivots.positive_re n (α:=(p.η:ℂ)) p.pos).sinh_ne h,fun u => ?_⟩
  rw [flip_transfer,Matrix.mulVec_mulVec,Matrix.mul_assoc,signs_sq,mul_one,
    ←Matrix.mulVec_mulVec,h',mulVec_smul]

theorem reflected (p : Line n) (j : Index n) :
    EvalAt (move p.η) (signs n *ᵥ p.v) (fun r => r.w j) (transform p.w j) := by
  obtain ⟨τ,hs,he⟩ := flip_line p
  have hm : Pivots n (move p.η) := Pivots.positive_re _ (by simpa [move] using p.pos)
  obtain ⟨P,hP,hE⟩ := regular_read n
  refine ⟨_,hP.atCenter (hE _ hm.sinh_ne (pivot_all hm) 0) j,?_⟩
  have ha := hP _ hm.sinh_ne (pivot_all hm) _ _ _ ⟨_,signed_ne p,he⟩ hs
  rw [applied_action (P j) he]
  exact congrArg (fun a : ℂ => a • (signs n *ᵥ p.v)) (congrFun ha j)

theorem reflected_J (p : Line n) :
    EvalAt (move p.η) (signs n *ᵥ p.v) jdet
      ((J (cosh (move p.η)) (transform p.w)).det) :=
  EvalAt.jacobian (reflected p)

end XXZ.Step65.Mirror
end
