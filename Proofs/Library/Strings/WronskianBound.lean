import StringsIX.WronskianShift
import StringsIX.WronskianSpan

/-! Degree at the two exponential ends for the exact Q bases used
in Lemma 2.1. No assumptions about distinct or finite Bethe roots. -/
noncomputable section
namespace XXZ.StringsIX.Wronskian
open Complex AnnalsGibbs
variable {L N M : ℕ} {η z : ℂ} {g h : ℝ} {τ : ℂ → ℂ}
set_option maxHeartbeats 1200000
def per (q : Fin (M+1) → ℂ) (w : ℂ) :=
  ∑ j : Fin (M+1), sinh (w/2)^j.val * cosh (w/2)^(M-j.val) * q j
def ends (q : Fin (M+1) → ℂ) (w : ℂ) :=
  ∑ j : Fin (M+1), (sinh (w/2)^2)^j.val * q j

theorem per_eval (q : Fin (M+1) → ℂ) :
    (Q.periodic L M sinh cosh τ η z).eval q = per q := rfl
theorem ends_eval (q : Fin (M+1) → ℂ) :
    (Q.openEnds L M sinh cosh τ η g h).eval q = ends q := rfl

theorem per_span (q : Fin (M+1) → ℂ) (r : ℂ) : Span M (fun u => per q (2*u+r)) := by
  unfold per
  refine Span.sum Finset.univ (F := fun (j : Fin (M+1)) u =>
    sinh ((2*u+r)/2)^j.val * cosh ((2*u+r)/2)^(M-j.val) * q j) ?_
  intro j _
  have h := (((Span.sinh.shift (r/2)).pow j.val).mul
    ((Span.cosh.shift (r/2)).pow (M-j.val))).mul (Span.const (q j))
  simpa only [show ∀ u : ℂ, (2*u+r)/2 = u+r/2 by intro; ring,
    Nat.mul_one,Nat.add_zero,Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)] using h

theorem ends_span (q : Fin (M+1) → ℂ) (r : ℂ) :
    Span (2*M) (fun u => ends q (2*u+r)) := by
  unfold ends
  refine Span.sum Finset.univ (F := fun (j : Fin (M+1)) u =>
    (sinh ((2*u+r)/2)^2)^j.val * q j) ?_
  intro j _
  have hb : Span (2*(M-j.val)) (fun _ => 1) := by
    refine ⟨Polynomial.X^(M-j.val),?_,fun u => ?_⟩
    · rw [Polynomial.natDegree_X_pow]; omega
    rw [Polynomial.eval_pow,Polynomial.eval_X,mul_one,two_mul,exp_add,← sq,pow_mul]
  have ha := ((((Span.sinh.shift (r/2)).pow 2).pow j.val).mul (Span.const (q j))).mul hb
  simpa only [show ∀ u : ℂ, (2*u+r)/2 = u+r/2 by intro; ring,
    show j.val*(2*1)+0+2*(M-j.val)=2*M by omega,mul_one] using ha

theorem B_span (η : ℂ) (g h : ℝ) : Span 2 (B η g h) := by
  have hb (a : ℝ) : Span 1 (Q.boundary sinh cosh η a) := by
    have h := Span.cosh.sub (Span.sinh.smul (2 * (a:ℂ)/sinh η))
    convert h using 1
    funext x
    rw [Q.boundary]
    ring
  exact (hb g).mul (hb h)

theorem B_neg (η : ℂ) (g h : ℝ) : Span 2 (fun u => B η g h (-u)) := by
  simp only [← reverse]
  exact B_span _ _ _

theorem periodic_degree (p : Fin (N+1) → ℂ) (q : Fin (M+1) → ℂ) (η z : ℂ) :
    Span (N+M) (W (per p) (per q) (fun _ => 1) (fun _ => z) η) := by
  have h := ((per_span p η).smul 1).mul (per_span q (-η))
  have h' := ((per_span p (-η)).smul z).mul (per_span q η)
  unfold W
  simpa only [sub_eq_add_neg] using h.sub h'

theorem open_degree (p : Fin (N+1) → ℂ) (q : Fin (M+1) → ℂ) (η : ℂ) (g h : ℝ) :
    Span (2*(N+M)+2) (W (ends p) (ends q) (B η g h) (fun u => B η g h (-u)) η) := by
  have ha := ((B_span η g h).mul (ends_span p η)).mul (ends_span q (-η))
  have hb := ((B_neg η g h).mul (ends_span p (-η))).mul (ends_span q η)
  rw [show 2*(N+M)+2=2+2*N+2*M by omega]
  unfold W
  simpa only [sub_eq_add_neg] using ha.sub hb

#print axioms periodic_degree
#print axioms open_degree
end XXZ.StringsIX.Wronskian
end
