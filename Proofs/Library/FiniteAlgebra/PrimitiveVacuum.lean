import XXZ.PhaseThreePrimitiveTQCoefficient
import XXZ.PhaseThreePeriod

/-! The two scalar weights of the free-end TQ equation after changing
variables to exp(2u) = q³Y. Adapted from the earlier BetheMultiplicativeTQ
and PhysicalHalfFillingBaxter. The functions a and d here are exactly
those of the normalized homogeneous minors. -/

noncomputable section
open Polynomial Complex
namespace XXZ.Step61.Fixed.Comparison
open Step60.Fusion

def transferScalar (L : ℕ) (q y : ℂ) := y^L*(1-q^2)^(2*L)*(1-q^4*y^2)

theorem vacuum_cleared (η u : ℂ) :
    let g := exp (-η); let z := exp u; let x := z^2
    2*g*sinh η=1-g^2 ∧ 2*z*sinh u=x-1 ∧ 2*z*g*sinh (u+η)=x-g^2 ∧
    2*g*x*sinh (2*u+η)=x^2-g^2 ∧ 2*z*cosh u=x+1 ∧ 2*z*g*cosh (u+η)=x+g^2 := by
  dsimp only
  have dbl : exp (2*u) = exp u ^ 2 := by rw [two_mul,exp_add,pow_two]
  simp only [sinh,cosh,exp_neg,exp_add,dbl]
  repeat' constructor
  all_goals field_simp [exp_ne_zero]

theorem multiplicative_transfer_vacuum_of_nonzero (η u : ℂ)
    (d : ((exp u)^2)^2-(exp (-η))^2≠0) (e : 1-(exp (-η))^2≠0) :
    let g := exp (-η); let z := exp u; let x := z^2
    (1+sinh η/sinh (2*u+η)) = (x+1)*(x-g^2)/(x^2-g^2) ∧
    (1-sinh η/sinh (2*u+η)) = (x-1)*(x+g^2)/(x^2-g^2) ∧
    sinh (u+η)/sinh η=(x-g^2)/(z*(1-g^2)) ∧
    sinh u/sinh η=g*(x-1)/(z*(1-g^2)) := by
  let g := exp (-η)
  let z := exp u
  let x := z^2
  have ng : g≠0 := exp_ne_zero _
  have nz : z≠0 := exp_ne_zero _
  have nx : x≠0 := pow_ne_zero _ nz
  change x^2-g^2≠0 at d
  change 1-g^2≠0 at e
  obtain ⟨h₀,h₁,h₂,h₃,-,-⟩ := vacuum_cleared η u
  have cv {c f y : ℂ} (n : c≠0) (eq : c*f=y) : f=y/c := (eq_div_iff n).mpr ((mul_comm _ _).trans eq)
  have a : sinh η=(1-g^2)/(2*g) := cv (mul_ne_zero two_ne_zero ng) h₀
  have b : sinh u=(x-1)/(2*z) := cv (mul_ne_zero two_ne_zero nz) h₁
  have c : sinh (u+η)=(x-g^2)/(2*z*g) := cv (mul_ne_zero (mul_ne_zero two_ne_zero nz) ng) h₂
  have f : sinh (2*u+η)=(x^2-g^2)/(2*g*x) := cv (mul_ne_zero (mul_ne_zero two_ne_zero ng) nx) h₃
  dsimp only
  change _ = (x+1)*(x-g^2)/(x^2-g^2) ∧ _ = (x-1)*(x+g^2)/(x^2-g^2) ∧
    _ = (x-g^2)/(z*(1-g^2)) ∧ _=g*(x-1)/(z*(1-g^2))
  rw [a,b,c,f]
  repeat' constructor
  all_goals field_simp [ng,nz,nx,d,e]
  all_goals ring

private theorem homogeneous_factors (n : ℕ) (η u : ℂ) (hn : sinh (2*u+η) ≠ 0) :
    a n η u = (1+sinh η/sinh (2*u+η))*(sinh (u+η)/sinh η)^(2*(2*n)) ∧
    d n η u = (1-sinh η/sinh (2*u+η))*(sinh u/sinh η)^(2*(2*n)) := by
  have ha : 2*sinh (u+η)*cosh u = sinh (2*u+η)+sinh η := by
    rw [show 2*u+η = u+η+u by ring, sinh_add (u+η), sinh_add u η, cosh_add u η]
    linear_combination sinh η * cosh_sq_sub_sinh_sq u
  have hd : 2*sinh u*cosh (u+η) = sinh (2*u+η)-sinh η := by
    rw [show 2*u+η = u+η+u by ring, sinh_add (u+η), sinh_add u η, cosh_add u η]
    linear_combination -sinh η * cosh_sq_sub_sinh_sq u
  have ha' : 1+sinh η/sinh (2*u+η) = (sinh (2*u+η)+sinh η)/sinh (2*u+η) := by
    rw [add_div,div_self hn]
  have hd' : 1-sinh η/sinh (2*u+η) = (sinh (2*u+η)-sinh η)/sinh (2*u+η) := by
    rw [sub_div,div_self hn]
  rw [a,d,ha,hd,ha',hd',div_pow,div_pow,div_mul_div_comm,div_mul_div_comm]
  exact ⟨rfl,rfl⟩

theorem vacuum_factors (n : ℕ) (η u y : ℂ)
    (h : (exp u)^2=(exp (-η))^3*y) (den : ((exp u)^2)^2-(exp (-η))^2≠0)
    (one : 1-(exp (-η))^2≠0) :
    let q := exp (-η)
    let L := 2*n
    transferScalar L q y *a n η u = q^L*(rightFactor L q).eval y ∧
    q^L*transferScalar L q y *d n η u = (leftFactor L q).eval y := by
  let q := exp (-η)
  let L := 2*n
  let z := exp u
  have nz : z≠0 := exp_ne_zero _
  have nq : q≠0 := exp_ne_zero _
  change z^2=q^3*y at h
  change (z^2)^2-q^2≠0 at den
  change 1-q^2≠0 at one
  have D : (q^3*y)^2-q^2≠0 := h ▸ den
  obtain ⟨b₁,b₂,a₁,a₂⟩ := multiplicative_transfer_vacuum_of_nonzero η u den one
  change 1+sinh η/sinh (2*u+η)=(z^2+1)*(z^2-q^2)/((z^2)^2-q^2) at b₁
  change 1-sinh η/sinh (2*u+η)=(z^2-1)*(z^2+q^2)/((z^2)^2-q^2) at b₂
  change sinh (u+η)/sinh η=(z^2-q^2)/(z*(1-q^2)) at a₁
  change sinh u/sinh η=q*(z^2-1)/(z*(1-q^2)) at a₂
  have bb₁ : (1-q^4*y^2)*(1+sinh η/sinh (2*u+η))=(1+q^3*y)*(1-q*y) := by
    rw [b₁,h,← mul_div_assoc,div_eq_iff D]; ring
  have bb₂ : (1-q^4*y^2)*(1-sinh η/sinh (2*u+η))=(1+q*y)*(1-q^3*y) := by
    rw [b₂,h,← mul_div_assoc,div_eq_iff D]; ring
  have e₁ : y*(1-q^2)^2*(sinh (u+η)/sinh η)^2=q*(1-q*y)^2 := by
    rw [a₁,div_pow,mul_pow]
    field_simp [nz,one]
    rw [h]
    ring
  have e₂ : q*y*(1-q^2)^2*(sinh u/sinh η)^2=(1-q^3*y)^2 := by
    have ny : y≠0 := fun hzero => (pow_ne_zero 2 nz) (by rw [h,hzero,mul_zero])
    rw [a₂]
    simp only [div_pow,mul_pow,h]
    field_simp [nq,ny,one]
    ring
  have hn : sinh (2*u+η) ≠ 0 := by
    intro hz
    have hh := (vacuum_cleared η u).2.2.2.1
    rw [hz,mul_zero] at hh
    exact den hh.symm
  have terms := homogeneous_factors n η u hn
  have p₁ := congrArg (fun x : ℂ => x^L) e₁
  have p₂ := congrArg (fun x : ℂ => x^L) e₂
  simp only [mul_pow,←pow_mul] at p₁ p₂
  change transferScalar L q y *_=q^L*(rightFactor L q).eval y ∧ q^L*transferScalar L q y *_=(leftFactor L q).eval y
  rw [terms.1,terms.2]
  simp only [leftFactor,rightFactor,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_one,transferScalar,
    pow_succ (1-q*y),pow_succ (1-q^3*y)]
  constructor
  · calc
      _ = ((1-q^4*y^2)*(1+sinh η/sinh (2*u+η)))*
          (y^L*(1-q^2)^(2*L)*(sinh (u+η)/sinh η)^(2*L)) := by ring
      _ = _ := by rw [bb₁,p₁]; ring
  · calc
      _ = ((1-q^4*y^2)*(1-sinh η/sinh (2*u+η)))*
          (q^L*y^L*(1-q^2)^(2*L)*(sinh u/sinh η)^(2*L)) := by ring
      _ = _ := by rw [bb₂,p₂]; ring

end XXZ.Step61.Fixed.Comparison
