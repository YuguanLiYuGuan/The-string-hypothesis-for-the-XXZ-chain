import AnnalsGibbs.QSpecialize

/-! Lemma 2.1. Passage from the finite coefficient system to the functional
TQ equation. For open ends the three scalar functions are understood
after multiplication by the common denominator. -/
noncomputable section
open Filter Matrix
open scoped Topology Classical ComplexConjugate
namespace XXZ.AnnalsGibbs.Q

variable {I J N : Type}

/-- The basis functions and scalar data in the variable u of the paper. -/
structure Equation (J : Type) where
  η : ℂ
  τ : ℂ → ℂ
  a : ℂ → ℂ
  d : ℂ → ℂ
  P : ℂ → J → ℂ

def Equation.TQ (D : Equation J) (Q : ℂ → ℂ) : Prop :=
  ∀ u, D.τ u * Q (2*u + D.η) = D.a u * Q (2*u - D.η) + D.d u * Q (2*u + 3*D.η)

variable [Fintype J]

def Equation.eval (D : Equation J) (q : J → ℂ) (w : ℂ) := D.P w ⬝ᵥ q

/-- The basis and the residual functions must be independent.
The last identity is the expansion of each column of the residual. -/
structure Expansion [Fintype I] (D : Equation J) (C : Matrix I J ℂ)
    (R : ℂ → I → ℂ) : Prop where
  independent : ∀ q, D.eval q = 0 → q = 0
  detect : ∀ r, (∀ u, R u ⬝ᵥ r = 0) → r = 0
  columns : ∀ u, R u ᵥ* C =
    D.τ u • D.P (2*u + D.η) -
    (D.a u • D.P (2*u - D.η) + D.d u • D.P (2*u + 3*D.η))

/-- The common proportionality factor allows a twisted periodic
eigenvalue. At imaginary η, conjugation interchanges the two shifts. -/
structure Physical (D : Equation J) : Prop where
  imaginary : conj D.η = -D.η
  basis : ∀ w j, D.P (conj w) j = conj (D.P w j)
  reflected : ∀ u, ∃ c : ℂ, c ≠ 0 ∧
    conj (D.τ (conj u - D.η)) = c * D.τ u ∧
    conj (D.a (conj u - D.η)) = c * D.d u ∧
    conj (D.d (conj u - D.η)) = c * D.a u

variable {D : Equation J} {q : J → ℂ}

theorem conjugate_eval (hp : Physical D) (q : J → ℂ) (w : ℂ) :
    conj (D.eval q w) = D.eval (fun j => conj (q j)) (conj w) := by
  simp [Equation.eval,dotProduct,hp.basis]

theorem conjugate_TQ (hp : Physical D) (h : D.TQ (D.eval q)) :
    D.TQ (D.eval (fun j => conj (q j))) := by
  intro u
  obtain ⟨c,hc,ht,ha,hd⟩ := hp.reflected u
  have he := congrArg (conj : ℂ → ℂ) (h (conj u - D.η))
  have h₂ : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
  have h₃ : conj (3 : ℂ) = 3 := by
    rw [show (3 : ℂ) = 2 + 1 by ring,map_add,h₂,map_one]
  have h0 : conj (2*(conj u - D.η) + D.η) = 2*u + D.η := by
    rw [map_add,map_mul,h₂,map_sub,starRingEnd_self_apply,hp.imaginary]; ring
  have hm : conj (2*(conj u - D.η) - D.η) = 2*u + 3*D.η := by
    rw [map_sub,map_mul,h₂,map_sub,starRingEnd_self_apply,hp.imaginary]; ring
  have hx : conj (2*(conj u - D.η) + 3*D.η) = 2*u - D.η := by
    rw [map_add,map_mul,h₂,map_sub,starRingEnd_self_apply,map_mul,h₃,hp.imaginary]; ring
  rw [map_mul,ht,conjugate_eval hp,h0,map_add,map_mul,ha,conjugate_eval hp,hm,
    map_mul,hd,conjugate_eval hp,hx] at he
  apply mul_left_cancel₀ hc
  rw [mul_add,← mul_assoc,← mul_assoc,← mul_assoc,add_comm (c * D.a u * _)]
  exact he

variable [Fintype I] {C : Matrix I J ℂ} {R : ℂ → I → ℂ}

theorem kernel_iff_TQ (he : Expansion D C R) (q : J → ℂ) :
    C *ᵥ q = 0 ↔ D.TQ (D.eval q) := by
  have h (u : ℂ) : R u ⬝ᵥ (C *ᵥ q) = 0 ↔
      D.τ u * D.eval q (2*u + D.η) =
        D.a u * D.eval q (2*u - D.η) + D.d u * D.eval q (2*u + 3*D.η) := by
    rw [dotProduct_mulVec,he.columns,sub_dotProduct,add_dotProduct,
      smul_dotProduct,smul_dotProduct,smul_dotProduct,sub_eq_zero]
    rfl
  exact ⟨fun hk u => (h u).mp (by rw [hk,dotProduct_zero]),
    fun hq => he.detect _ (fun u => (h u).mpr (hq u))⟩

theorem real_kernel_TQ (he : Expansion D C R) (hp : Physical D) : RealKernel C :=
  fun _ h => (kernel_iff_TQ he _).mpr (conjugate_TQ hp ((kernel_iff_TQ he _).mp h))

def Equation.RealSolution (D : Equation J) (q : J → ℂ) : Prop :=
  D.eval q ≠ 0 ∧ D.TQ (D.eval q) ∧ ∀ w, D.eval q (conj w) = conj (D.eval q w)

theorem solution_of_real_kernel (he : Expansion D C R) (hp : Physical D)
    (hne : q ≠ 0) (hk : C *ᵥ q = 0) (hr : ∀ j, conj (q j) = q j) :
    D.RealSolution q := by
  refine ⟨fun hz => hne (he.independent q hz),(kernel_iff_TQ he q).mp hk,fun w => ?_⟩
  rw [conjugate_eval hp, show (fun j => conj (q j)) = q from funext hr]

variable [DecidableEq J] [Fintype N] [DecidableEq N]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {A : X → I → J → Matrix N N ℂ} {U : Set X} {x y : X}

/-- Conditional on the specified generic Bethe basis and the physical
coefficient identities, any joint line gives a real nonzero TQ solution. -/
theorem real_TQ_of_complete (hU : IsPreconnected U) (hx : x ∈ U) (hy : y ∈ U)
    (ha : ∀ t ∈ U, ∀ i j m n, AnalyticAt ℂ (fun z => A z i j m n) t)
    (h : ∀ᶠ t in 𝓝 x, CompleteAt (A t))
    {v : N → ℂ} (hv : v ≠ 0) (hc : Joint (A y) C v)
    (he : Expansion D C R) (hp : Physical D) :
    ∃ q, D.RealSolution q := by
  obtain ⟨q,hq,hk,hr⟩ := real_solution (specialize_minors hU hx hy ha h hv hc)
    (real_kernel_TQ he hp)
  exact ⟨q,solution_of_real_kernel he hp hq hk hr⟩

/-- A single coordinate stays equal to one throughout a neighbourhood.
Joint lines along the branch need not be chosen analytically. -/
theorem analytic_TQ_of_complete (hU : IsPreconnected U) (hx : x ∈ U)
    (ha : ∀ t ∈ U, ∀ i j m n, AnalyticAt ℂ (fun z => A z i j m n) t)
    (h : ∀ᶠ t in 𝓝 x, CompleteAt (A t))
    {s : ℝ} {F : ℝ → Matrix I J ℂ} {E : ℝ → Equation J}
    (hf : ∀ i j, AnalyticAt ℝ (fun t => F t i j) s)
    (hl : ∀ᶠ t in 𝓝[≠] s, ∃ y ∈ U, ∃ v ≠ 0, Joint (A y) (F t) v)
    (he : ∀ᶠ t in 𝓝 s, ∃ R, Expansion (E t) (F t) R ∧ Physical (E t)) :
    ∃ (j : J) (q : ℝ → J → ℂ), ∀ᶠ t in 𝓝 s,
      AnalyticAt ℝ q t ∧ q t j = 1 ∧ (E t).RealSolution (q t) := by
  have hm : ∀ᶠ t in 𝓝[≠] s, MinorsVanish (F t) := by
    filter_upwards [hl] with t ht
    obtain ⟨y,hy,v,hv,hc⟩ := ht
    exact specialize_minors hU hx hy ha h hv hc
  have hr : ∀ᶠ t in 𝓝 s, RealKernel (F t) := by
    filter_upwards [he] with t ht
    obtain ⟨R,her,hp⟩ := ht
    exact real_kernel_TQ her hp
  obtain ⟨j,q,hq⟩ := analytic_real_solution hf hm hr
  refine ⟨j,q,?_⟩
  filter_upwards [he,hq] with t ht hqt
  obtain ⟨R,her,hp⟩ := ht
  obtain ⟨hat,hj,hk,hc⟩ := hqt
  have hn : q t ≠ 0 := fun hz => one_ne_zero (hj.symm.trans (congrFun hz j))
  exact ⟨hat,hj,solution_of_real_kernel her hp hn hk hc⟩

end XXZ.AnnalsGibbs.Q
