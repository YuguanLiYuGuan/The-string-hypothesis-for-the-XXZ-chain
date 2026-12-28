import AnnalsGibbs.LimitVIIAnalytic
import AnnalsGibbs.LimitVIIMinors

/-! Open-chain equations include the common scalar on all three terms.
Keep the two boundary ratios independent until specialization. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
set_option maxHeartbeats 850000
variable {L M : ℕ} {l : List (Fin L)}

def perEq (L M : ℕ) (z η w : ℂ) := Q.periodic L M (s z) (c z) 0 η w

def opEq (L M : ℕ) (z η p q : ℂ) : Equation (Fin (M+1)) where
  η := η
  τ := 0
  a u := s z (2*u+2*η) * (b z p u * b z q u) * s z (u+η)^(2*L)
  d u := s z (2*u) * (b z p (-u-η) * b z q (-u-η)) * s z u^(2*L)
  P v j := (s z (v/2)^2)^j.val

def cleared (M : ℕ) (l : List (Fin L)) (z η p q u : ℂ) :=
  s z (2*u+η) • op M l z η p q u

theorem per_factors (L M : ℕ) (η w x : ℂ) :
    AnalyticFactors (K := ℂ) (fun z => perEq L M z η w) x := by
  have h (v : ℂ) (j : Fin (M+1)) :
      AnalyticAt ℂ (fun z => (perEq L M z η w).P v j) x :=
    ((s_analytic x (v/2)).pow j.val).mul ((c_analytic x (v/2)).pow (M-j.val))
  refine ⟨fun u j => h (2*u+η) j,fun u j => ?_⟩
  exact (((s_analytic x (u+η)).pow L).mul (h (2*u-η) j)).add
    ((analyticAt_const.mul ((s_analytic x u).pow L)).mul (h (2*u+3*η) j))

theorem op_factors (L M : ℕ) (η p q x : ℂ) :
    AnalyticFactors (K := ℂ) (fun z => opEq L M z η p q) x := by
  have h (v : ℂ) (j : Fin (M+1)) :
      AnalyticAt ℂ (fun z => (opEq L M z η p q).P v j) x :=
    ((s_analytic x (v/2)).pow 2).pow j.val
  have hb (v : ℂ) := (b_analytic x p v).mul (b_analytic x q v)
  refine ⟨fun u j => h (2*u+η) j,fun u j => ?_⟩
  exact ((((s_analytic x (2*u+2*η)).mul (hb u)).mul ((s_analytic x (u+η)).pow (2*L))).mul
    (h (2*u-η) j)).add ((((s_analytic x (2*u)).mul (hb (-u-η))).mul
      ((s_analytic x u).pow (2*L))).mul (h (2*u+3*η) j))

theorem cleared_z (l : List (Fin L)) (η p q x u : ℂ) (i j : Sector L M) :
    AnalyticAt ℂ (fun z => cleared M l z η p q u i j) x :=
  (s_analytic x (2*u+η)).mul (op_z l η p q x u i j)

theorem operators_scale {J N : Type} [DecidableEq N] {E D : Equation J}
    {T H : ℂ → Matrix N N ℂ} (z k : ℂ) (m : J → ℂ) (hη : D.η = z*E.η)
    (hT : ∀ u, T u = k • H (z*u)) (ha : ∀ u, E.a u = k * D.a (z*u))
    (hd : ∀ u, E.d u = k * D.d (z*u)) (hP : ∀ v j, E.P v j = m j * D.P (z*v) j)
    (u : ℂ) (j : J) :
    E.operators T u j = (k * m j) • D.operators H (z*u) j := by
  have h₀ : z * (2*u+E.η) = 2*(z*u)+D.η := by rw [hη]; ring
  have h₁ : z * (2*u-E.η) = 2*(z*u)-D.η := by rw [hη]; ring
  have h₂ : z * (2*u+3*E.η) = 2*(z*u)+3*D.η := by rw [hη]; ring
  ext i n
  simp only [Equation.operators,hT,ha,hd,hP,h₀,h₁,h₂,Matrix.smul_apply,
    Matrix.sub_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 280000
theorem per_vanish (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (z η w : ℂ) :
    Vanish ((perEq L M z η w).operators (per M l z η w)) := by
  refine continue_vanish (E := fun t => perEq L M t η w) (H := fun t => per M l t η w)
    (per_factors L M η w) (per_z l η w) ?_ z
  intro t ht
  have h := per_hyperbolic M hl hall (t*η) w
  rw [homogeneous] at h
  refine h.scale t (fun j => (t⁻¹)^L * (t⁻¹)^j.val)
    (operators_scale (E := perEq L M t η w)
      (D := Q.periodic L M sinh cosh 0 (t*η) w) (T := per M l t η w)
      (H := transfer M l (t*η) 0 w) t ((t⁻¹)^L) (fun j => (t⁻¹)^j.val) rfl ?_ ?_ ?_ ?_)
  · intro u
    rw [per_scale ht,length_sites hl hall]
  · intro u
    simp only [perEq,Q.periodic,s_ne ht,mul_add,mul_pow]
  · intro u
    simp only [perEq,Q.periodic,s_ne ht,mul_pow]
    ring
  · intro v j
    simp only [perEq,Q.periodic,s_ne ht,c,← mul_div_assoc,mul_pow]
    ring

theorem op_vanish (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (z η p q : ℂ) :
    Vanish ((opEq L M z η p q).operators (cleared M l z η p q)) := by
  refine continue_vanish (E := fun t => opEq L M t η p q) (H := fun t => cleared M l t η p q)
    (op_factors L M η p q) (cleared_z l η p q) ?_ z
  intro t ht
  have h := op_hyperbolic M hl hall (t*η) (p*t⁻¹) (q*t⁻¹)
  let k := t⁻¹ * (t⁻¹)^(2*L)
  refine h.scale t (fun j => k * ((t⁻¹)^2)^j.val)
    (operators_scale (E := opEq L M t η p q)
      (D := Open.equation M (t*η) (0 : Fin L → ℂ) (p*t⁻¹) (q*t⁻¹))
      (T := cleared M l t η p q) (H := Open.cleared M l (t*η) 0 (p*t⁻¹) (q*t⁻¹))
      t k (fun j => ((t⁻¹)^2)^j.val) rfl ?_ ?_ ?_ ?_)
  · intro u
    rw [cleared,op_scale ht,length_sites hl hall,s_ne ht,Open.cleared,Open.t,
      two_mul,mul_add,mul_add,smul_smul,smul_smul]
    unfold k
    congr 1
    ring
  · intro u
    simp only [k,opEq,Open.equation,Open.r,Open.ends,Open.bulk_zero,s_ne ht,
      b_scale ht,two_mul,mul_add,mul_pow,add_assoc]
    ring
  · intro u
    simp only [k,opEq,Open.equation,Open.ends,Open.bulk_zero,s_ne ht,
      b_scale ht,two_mul,mul_add,mul_neg,mul_sub,mul_pow]
    ring
  · intro v j
    simp only [opEq,Open.equation,s_ne ht,← mul_div_assoc,mul_pow]

#print axioms per_factors
#print axioms op_factors
#print axioms cleared_z
#print axioms operators_scale
#print axioms per_vanish
#print axioms op_vanish
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
end
