import XXZ.PhaseFourSiteLightPass
import XXZ.PhaseFourSiteLightTrial

/-! Step 69 §7. Express the physical partial trace using the
two no-flip weights and the two adjacent flip weights before
diagonal change of basis. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step61.Site.Fusion.Spin.Pass.Weight
variable {M : ℕ}

def gate (M : ℕ) (S p : ℕ → ℂ) (a b : Bool) :
    Matrix (Fin (M+1)) (Fin (M+1)) ℂ :=
  Matrix.of fun j k =>
    match a,b with
    | false,false => if j=k then S (M-k.val) else 0
    | true,true => if j=k then S k.val else 0
    | false,true => if j.val=k.val+1 then p (k.val+1) else 0
    | true,false => if j.val+1=k.val then p (M+1-k.val) else 0

theorem sparse (M : ℕ) (S p : ℕ → ℂ) (a b : Bool) : Sparse (gate M S p a b) := by
  intro k
  cases a <;> cases b
  · exact ⟨k,fun j hj => by simp [gate,hj]⟩
  · refine ⟨⟨min (k.val+1) M,by omega⟩,fun j hj => ?_⟩
    simp only [ne_eq,Fin.ext_iff] at hj
    simp [gate,show j.val≠k.val+1 by omega]
  · refine ⟨⟨k.val-1,by omega⟩,fun j hj => ?_⟩
    simp only [ne_eq,Fin.ext_iff] at hj
    simp [gate,show j.val+1≠k.val by omega]
  · exact ⟨k,fun j hj => by simp [gate,hj]⟩

variable (S p : ℕ → ℂ) (D : ℕ → ℝ)

theorem above (k : Fin (M+1)) :
    (∑ j : Fin (M+1), D j.val * ‖gate M S p false true j k‖^2) =
      if k.val<M then D (k.val+1)*‖p (k.val+1)‖^2 else 0 := by
  split
  next hk =>
    rw [sum_eq_single (⟨k.val+1,by omega⟩:Fin (M+1))]
    · simp [gate]
    · exact fun j _ hj => by simp only [ne_eq,Fin.ext_iff] at hj; simp [gate,show j.val≠k.val+1 by omega]
    · simp
  next hk =>
    exact sum_eq_zero fun j _ => by simp [gate,show j.val≠k.val+1 by omega]

theorem below (k : Fin (M+1)) :
    (∑ j : Fin (M+1), D j.val * ‖gate M S p true false j k‖^2) =
      if 0<k.val then D (k.val-1)*‖p (M+1-k.val)‖^2 else 0 := by
  split
  next hk =>
    rw [sum_eq_single (⟨k.val-1,by omega⟩:Fin (M+1))]
    · simp [gate,show k.val-1+1=k.val by omega]
    · exact fun j _ hj => by simp only [ne_eq,Fin.ext_iff] at hj; simp [gate,show j.val+1≠k.val by omega]
    · simp
  next hk =>
    exact sum_eq_zero fun j _ => by simp [gate,show j.val+1≠k.val by omega]

theorem one_site (k : Fin (M+1)) :
    (∑ a : Bool, ∑ b : Bool, ∑ j : Fin (M+1), D j.val * ‖gate M S p a b j k‖^2) =
      D k.val*(‖S (M-k.val)‖^2 + ‖S k.val‖^2) +
      (if 0<k.val then D (k.val-1)*‖p (M+1-k.val)‖^2 else 0) +
      (if k.val<M then D (k.val+1)*‖p (k.val+1)‖^2 else 0) := by
  simp only [Fintype.sum_bool,below,above]
  have hh (f : ℕ → ℂ) : (∑ j : Fin (M+1), D j.val * ‖if j=k then f k else 0‖^2) = D k.val * ‖f k‖^2 := by
    rw [sum_eq_single k]
    · simp
    · exact fun j _ hj => by simp [hj]
    · simp
  simp only [gate,Matrix.of_apply]
  rw [hh S,hh (fun i => S (M-i))]
  ring

end XXZ.Step61.Site.Fusion.Spin.Pass.Weight
end

/-! The diagonal simplifies on the two lines with angular
centers 0 and π. All real arguments here are in radians. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace XXZ.Step70.Fusion.Band.Single
variable {x y a t : ℝ}

theorem sinh_sq (z : ℂ) :
    2*‖Complex.sinh z‖^2 = cosh (2*z.re) - cos (2*z.im) := by
  have hr : (((2*z.re:ℝ):ℂ))=z+conj z := by apply Complex.ext <;> simp; ring
  have hi : (((2*z.im:ℝ):ℂ))*Complex.I=z-conj z := by apply Complex.ext <;> simp; ring
  rw [←Complex.ofReal_inj,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sub,
    Complex.ofReal_cosh,Complex.ofReal_cos,←Complex.cosh_mul_I,hr,hi,Complex.cosh_sub,
    Complex.cosh_add,Complex.sinh_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  ring

theorem diag_pair (M k : ℕ) (b : Bool) (a x s : ℝ) (u v : ℂ)
    (hu : 2*u.re=x) (hv : 2*v.re=x)
    (hu' : 2*u.im=base b+(s+angle M a k))
    (hv' : 2*v.im=base b+(s-angle M a k)) :
    ‖Complex.sinh u‖^2 + ‖Complex.sinh v‖^2 = diagonal M b a x s k := by
  have h (t : ℝ) : cos (base b+t) = sign b * cos t := by
    cases b <;> simp [base,sign,cos_add]
  have h₁ := sinh_sq u
  have h₂ := sinh_sq v
  rw [hu,hu',h,cos_add] at h₁
  rw [hv,hv',h,cos_sub] at h₂
  unfold diagonal diag
  linarith

end XXZ.Step70.Fusion.Band.Single
end


