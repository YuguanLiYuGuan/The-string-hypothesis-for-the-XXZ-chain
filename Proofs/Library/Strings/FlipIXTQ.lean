import StringsIX.FlipIXPeriod

/-! Pulling a homogeneous TQ equation back under w ↦ Ω−w.
The three shifts are handled before specializing either boundary.
The open equation is the one multiplied through by s(2u+η). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
open Matrix Complex Finset Step33.WallCount Gibbs.Bond.FlipIX
open scoped ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
variable {L M : ℕ} {z Ω : ℂ} {l : List (Fin L)}

def pull (Ω κ : ℂ) (f : ℂ → ℂ) (w : ℂ) := κ * f (Ω-w)

theorem pull_ne {κ : ℂ} {f : ℂ → ℂ} (hk : κ ≠ 0) (hf : f ≠ 0) :
    pull Ω κ f ≠ 0 := by
  intro he
  apply hf
  funext w
  have hu := congrFun he (Ω-w)
  simp [pull,hk] at hu
  exact hu

theorem reverse_period {σ : ℂ} {f : ℂ → ℂ} (hs : σ*σ=1)
    (hp : ∀ w, f (w+2*Ω) = σ * f w) (w : ℂ) :
    f (w-2*Ω) = σ * f w := by
  have he := hp (w-2*Ω)
  rw [sub_add_cancel] at he
  rw [he,←mul_assoc,hs,one_mul]

theorem pull_equation {D E : Equation (Fin (M+1))} {σ δ : ℂ}
    {f : ℂ → ℂ} (hf : D.TQ f) (hs : σ*σ=1)
    (hp : ∀ w, f (w+2*Ω) = σ * f w)
    (hη : E.η = Ω-D.η) (ht : ∀ u, E.τ u = δ * σ * D.τ (-u))
    (ha : ∀ u, E.a u = δ * D.a (-u)) (hd : ∀ u, E.d u = δ * D.d (-u)) (κ : ℂ) :
    E.TQ (pull Ω κ f) := by
  intro u
  simp only [pull,hη,ht,ha,hd,
    show Ω-(2*u+(Ω-D.η)) = 2*(-u)+D.η by ring,
    show Ω-(2*u-(Ω-D.η)) = 2*(-u)-D.η+2*Ω by ring,
    show Ω-(2*u+3*(Ω-D.η)) = 2*(-u)+3*D.η-2*Ω by ring,
    hp,reverse_period hs hp]
  linear_combination δ*σ*κ*(hf (-u))

theorem pull_real {κ σ : ℂ} {f : ℂ → ℂ}
    (hp : ∀ w, f (w+2*Ω) = σ * f w)
    (hr : ∀ w, f (conj w) = conj (f w))
    (he : (conj Ω = Ω ∧ conj κ = κ) ∨ (conj Ω = -Ω ∧ conj κ = κ * σ)) (w : ℂ) :
    pull Ω κ f (conj w) = conj (pull Ω κ f w) := by
  rw [pull,pull,map_mul,←hr,map_sub]
  rcases he with ⟨h,hk⟩|⟨h,hk⟩
  · rw [h,hk]
  rw [h,hk,show Ω-conj w = -Ω-conj w+2*Ω by ring,hp,mul_assoc]

theorem Period.shift_c (h : Period z Ω) (u : ℂ) :
    c z (u+Ω) = -c z u := by
  rw [add_comm,←sub_neg_eq_add,h.reflect_c,even_c]

theorem Period.periodic_Q (h : Period z Ω) (η : ℂ) (φ : ℝ) (τ : ℂ → ℂ)
    (L : ℕ) (q : Fin (M+1) → ℂ) (w : ℂ) :
    let D := Q.periodic L M (s z) (c z) τ η (twist φ)
    D.eval q (w+2*Ω) = (-1:ℂ)^M * D.eval q w := by
  simp only [Equation.eval,Q.periodic,dotProduct,show (w+2*Ω)/2 = w/2+Ω by ring,
    h.shift_s,h.shift_c,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have ht : (-1:ℂ)^i.val * (-1)^(M-i.val) = (-1)^M := by
    rw [←pow_add,show i.val + (M-i.val) = M by omega]
  rw [neg_eq_neg_one_mul (s _ _),neg_eq_neg_one_mul (c _ _),mul_pow,mul_pow,
    mul_mul_mul_comm ((-1:ℂ)^i.val),ht,mul_assoc]

theorem Period.open_Q (h : Period z Ω) (η : ℂ) (g k : ℝ) (τ : ℂ → ℂ)
    (L : ℕ) (q : Fin (M+1) → ℂ) (w : ℂ) :
    let D := Q.openEnds L M (s z) (c z) τ η g k
    D.eval q (w+2*Ω) = 1 * D.eval q w := by
  simp only [Equation.eval,Q.openEnds,dotProduct,show (w+2*Ω)/2 = w/2+Ω by ring,
    h.shift_s,neg_sq,one_mul]

def perEigen (M : ℕ) (τ : ℂ → ℂ) (u : ℂ) := (-1:ℂ)^M * τ (-u)
def openEigen (τ : ℂ → ℂ) (u : ℂ) := -τ (-u)

theorem Period.periodic_TQ (h : Period z Ω) (η : ℂ) (φ : ℝ) (τ : ℂ → ℂ)
    {q : Fin (M+1) → ℂ}
    (hq : (Q.periodic L M (s z) (c z) τ η (twist (φ+Real.pi*L))).RealSolution q)
    (κ : ℂ) :
    (Q.periodic L M (s z) (c z) (perEigen M τ) (Ω-η) (twist φ)).TQ
      (pull Ω κ ((Q.periodic L M (s z) (c z) τ η (twist (φ+Real.pi*L))).eval q)) := by
  refine pull_equation (δ := 1) (σ := (-1)^M) hq.2.1 (colour_sq M true)
    (h.periodic_Q η (φ+Real.pi*L) τ L q) rfl ?_ ?_ ?_ κ
  · intro u
    simp [Q.periodic,perEigen]
  · intro u
    simpa only [Q.periodic,one_mul,neg_neg] using congrArg (fun x => x ^ L) (h.crossing (-u) η)
  intro u
  simp only [Q.periodic,one_mul,twist_length,h.odd_s,neg_eq_neg_one_mul (s z u),mul_pow]
  have e : (-1:ℂ)^L * (-1)^L = 1 := colour_sq L true
  rw [mul_assoc (twist φ),←mul_assoc ((-1:ℂ)^L),e,one_mul]

theorem b_eq (z η u : ℂ) (g : ℝ) :
    Q.boundary (s z) (c z) η g u = b z (coefficient z η g) u := by
  rw [Q.boundary,b,coefficient]
  ring

theorem Period.change_ends (h : Period z Ω) (η u : ℂ) (g k : ℝ) :
    Q.ends (s z) (c z) (Ω-η) (-g) (-k) u = Q.ends (s z) (c z) η g k (-u) ∧
    Q.ends (s z) (c z) (Ω-η) (-g) (-k) (-u-(Ω-η)) =
      Q.ends (s z) (c z) η g k (- -u-η) := by
  have hi (p : ℂ) : b z (-p) u = b z p (-u) := by
    simpa only [neg_neg] using h.inner p (-u)
  have ho (p : ℂ) : b z (-p) (-u-(Ω-η)) = -b z p (- -u-η) := by
    simpa only [neg_neg] using (h.outer_pair p (-u) η).2
  simp only [Q.ends,b_eq,h.coefficient,hi,ho,neg_mul_neg,and_self]

theorem Period.open_TQ (h : Period z Ω) (η : ℂ) (g k : ℝ) (τ : ℂ → ℂ)
    {q : Fin (M+1) → ℂ}
    (hq : (Q.openEnds L M (s z) (c z) τ η g k).RealSolution q) (κ : ℂ) :
    (Q.openEnds L M (s z) (c z) (openEigen τ) (Ω-η) (-g) (-k)).TQ
      (pull Ω κ ((Q.openEnds L M (s z) (c z) τ η g k).eval q)) := by
  have hp (w : ℂ) : s z (-w) ^ (2*L) = s z w ^ (2*L) := by
    rw [h.odd_s,pow_mul,pow_mul,neg_sq]
  refine pull_equation (δ := -1) hq.2.1 (one_mul 1) (h.open_Q η g k τ L q) rfl ?_ ?_ ?_ κ
  · intro u
    simp only [Q.openEnds,openEigen,show 2*u+(Ω-η) = Ω-(2*(-u)+η) by ring,h.reflect_s]
    ring
  · intro u
    have he : s z (2*u+2*(Ω-η)) = -s z (2*(-u)+2*η) := by
      rw [show 2*u+2*(Ω-η) = (Ω-(2*(-u)+2*η))+Ω by ring,h.shift_s,h.reflect_s]
    simp only [Q.openEnds,he,(h.change_ends η u g k).1,
      show u+(Ω-η) = Ω-(-u+η) by ring,h.reflect_s]
    ring
  intro u
  simp only [Q.openEnds,(h.change_ends η u g k).2,hp]
  rw [mul_neg,h.odd_s]
  ring

#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.pull_ne
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.reverse_period
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.pull_equation
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.pull_real
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.shift_c
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.periodic_Q
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.open_Q
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.periodic_TQ
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.b_eq
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.change_ends
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.open_TQ
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
end
