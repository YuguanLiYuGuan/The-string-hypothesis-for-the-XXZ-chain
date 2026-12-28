import AnnalsGibbs.QMinors

/-! Lemma 2.1. Substitute matrices for the coefficients of the scalar
system and continue the full column minors entrywise. A fixed order
of multiplication suffices, since only the action on joint eigenvectors
is used. No analytic transport of a basis is required. -/
noncomputable section
open Filter Matrix
open scoped Topology Classical ComplexConjugate
namespace XXZ.AnnalsGibbs.Q

variable {I J N : Type} [Fintype N] [DecidableEq N]

/-- Each matrix coefficient acts on the same vector by the indicated scalar. -/
def Joint (A : I → J → Matrix N N ℂ) (C : Matrix I J ℂ) (v : N → ℂ) : Prop :=
  ∀ i j, A i j *ᵥ v = C i j • v

theorem product_action {B : J → Matrix N N ℂ} {b : J → ℂ} {v : N → ℂ}
    (h : ∀ j, B j *ᵥ v = b j • v) (l : List J) :
    (l.map B).prod *ᵥ v = (l.map b).prod • v := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [← mulVec_mulVec,ih,mulVec_smul,h j,smul_smul,mul_comm]

variable [Fintype J] [DecidableEq J]

def minorOperator (A : I → J → Matrix N N ℂ) (r : J → I) : Matrix N N ℂ :=
  ∑ σ : Equiv.Perm J, ((Equiv.Perm.sign σ : ℤ) : ℂ) •
    (Finset.univ.toList.map fun j => A (r (σ j)) j).prod

theorem minor_action {A : I → J → Matrix N N ℂ} {C : Matrix I J ℂ} {v : N → ℂ}
    (h : Joint A C v) (r : J → I) :
    minorOperator A r *ᵥ v = (C.submatrix r id).det • v := by
  rw [minorOperator,sum_mulVec,Matrix.det_apply',Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have ht := product_action (B := fun j => A (r (σ j)) j)
    (b := fun j => C (r (σ j)) j) (v := v) (fun j => h _ _) Finset.univ.toList
  rw [smul_mulVec,ht,Finset.prod_map_toList,mul_smul]
  rfl

/-- Generic completeness is an input, established in the paper by the
regular Bethe vectors. It is needed on one open set only. -/
def CompleteAt (A : I → J → Matrix N N ℂ) : Prop :=
  ∃ b : Module.Basis N ℂ (N → ℂ), ∀ k, ∃ (C : Matrix I J ℂ) (q : J → ℂ),
    Joint A C (b k) ∧ q ≠ 0 ∧ C *ᵥ q = 0

theorem complete_minor_zero {A : I → J → Matrix N N ℂ} (h : CompleteAt A) (r : J → I) :
    minorOperator A r = 0 := by
  obtain ⟨b,hb⟩ := h
  apply Matrix.toLin'.injective
  apply b.ext
  intro k
  obtain ⟨C,q,hc,hq,he⟩ := hb k
  rw [Matrix.toLin'_apply,Matrix.toLin'_apply,minor_action hc,minors_of_kernel hq he r,zero_smul,zero_mulVec]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

omit [Fintype J] [DecidableEq J] in
theorem analytic_product {B : X → J → Matrix N N ℂ} {x : X}
    (h : ∀ j m n, AnalyticAt ℂ (fun t => B t j m n) x) (l : List J) (m n : N) :
    AnalyticAt ℂ (fun t => (l.map (B t)).prod m n) x := by
  induction l generalizing m with
  | nil => exact analyticAt_const
  | cons j l ih =>
    simp only [List.map_cons,List.prod_cons,Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum (f := fun k t => B t j m k * (l.map (B t)).prod k n)
      Finset.univ (fun k _ => (h j m k).mul (ih k))

theorem analytic_minor {A : X → I → J → Matrix N N ℂ} {x : X}
    (h : ∀ i j m n, AnalyticAt ℂ (fun t => A t i j m n) x) (r : J → I) (m n : N) :
    AnalyticAt ℂ (fun t => minorOperator (A t) r m n) x := by
  simp only [minorOperator,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (analytic_product (B := fun t j => A t (r (σ j)) j)
    (fun _ _ _ => h _ _ _ _) _ m n)

/-- Analytic continuation in the parameters and restriction to any
individual joint line at the target point. -/
theorem specialize_minors {A : X → I → J → Matrix N N ℂ} {U : Set X} {x y : X}
    (hU : IsPreconnected U) (hx : x ∈ U) (hy : y ∈ U)
    (ha : ∀ t ∈ U, ∀ i j m n, AnalyticAt ℂ (fun z => A z i j m n) t)
    (h : ∀ᶠ t in 𝓝 x, CompleteAt (A t))
    {C : Matrix I J ℂ} {v : N → ℂ} (hv : v ≠ 0) (hc : Joint (A y) C v) :
    MinorsVanish C := by
  intro r
  have hz : minorOperator (A y) r = 0 := by
    ext m n
    have he : AnalyticOnNhd ℂ (fun t => minorOperator (A t) r m n) U :=
      fun t ht => analytic_minor (ha t ht) r m n
    apply he.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hx _ hy
    filter_upwards [h] with t ht
    rw [complete_minor_zero ht]
    rfl
  have he := minor_action hc r
  rw [hz,zero_mulVec] at he
  exact (smul_eq_zero.mp he.symm).resolve_right hv

end XXZ.AnnalsGibbs.Q
