import StringsIX.SpanCurve
import StringsIX.SpanMatrix
import StringsIX.AxisMatrices
import StringsIX.CenterMain

/-! Actual boundary families for the single transfer. The two encodings
of the varied parameter are the physical field and the unitary twist.
No coefficient of a site depends on either. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex Sampling
open scoped Topology
set_option maxHeartbeats 1250000

variable (c : Model) (a : ℕ → ℕ) {γ : ℂ → ℂ × ℂ}


def setB (x : ℝ) := {c with b := x}

def probe (L : ℕ) (x : ℝ) := (c.withLength a L).setB x

theorem setB_id : c.setB c.b = c := rfl

theorem T_entry_open {L N : ℕ} (l r : Sector L N) (xs : List (Fin L)) (η : ℂ)
    (θ : Fin L → ℂ) (p q u : ℂ) :
    Open.transfer N xs η θ p q u l r =
      Open.b p (u+η) * Open.A (Open.monodromy xs η θ q u) l r +
      Open.b p (-u-η) * Open.D (Open.monodromy xs η θ q u) l r := rfl

theorem T_entry_per {L N : ℕ} (l r : Sector L N) (xs : List (Fin L)) (η : ℂ)
    (θ : Fin L → ℂ) (p u : ℂ) :
    ABA.transfer N xs η θ p u l r =
      (ABA.U xs η θ u).A l r + p * (ABA.U xs η θ u).D l r := rfl

theorem T_open_affine (hp : c.per = false) (j : ℕ) (l r : c.Site) (x : ℝ) (z : ℂ × ℂ) :
    (c.setB x).T z j l r = (c.setB 0).T z j l r +
      x*((c.setB 1).T z j l r - (c.setB 0).T z j l r) := by
  dsimp only [T,setB] <;>
    simp only [hp,Bool.false_eq_true,ite_false,T_entry_open,Open.b,fieldRatio,u,eta,ofReal_zero,ofReal_one]
  ring

theorem T_twist_affine (hp : c.per) (j : ℕ) (l r : c.Site) (x : ℝ) (z : ℂ × ℂ) :
    (c.setB x).T z j l r = (c.setB 0).T z j l r +
      ((1-exp (-I*x))/2)*((c.setB Real.pi).T z j l r - (c.setB 0).T z j l r) := by
  have e : Q.twist Real.pi = -1 := by
    rw [Q.twist,neg_mul,mul_comm,exp_neg,exp_pi_mul_I,inv_neg,inv_one]
  have e0 : Q.twist 0 = 1 := by simp [Q.twist]
  dsimp only [T,setB] <;>
    simp only [hp,ite_true,T_entry_per,e,u,eta,e0]
  rw [Q.twist]
  ring

theorem span_T (hg : AnalyticAt ℂ γ 0) (h0 : γ 0 = 0) (j : ℕ) :
    Moving (S:=fun L => Sector L (a L)) c.b
      (fun L x z => (c.probe a L x).T (γ z) j) := by
  let F := fun p : Entries (fun L => Sector L (a L)) =>
    fun x z => (c.probe a p.1 x).T (γ z) j p.2.1 p.2.2
  have hd (p) (x) : DifferentiableAt ℂ (F p x) 0 :=
    (((c.probe a p.1 x).a_T j p.2.1 p.2.2).comp_of_eq hg h0).differentiableAt
  change Jet c.b F
  cases hp : c.per
  · exact Jet.affine hd fun p x z =>
      (c.withLength a p.1).T_open_affine hp j p.2.1 p.2.2 x (γ z)
  exact Jet.phase hd fun p x z =>
    (c.withLength a p.1).T_twist_affine hp j p.2.1 p.2.2 x (γ z)

#print axioms T_open_affine
#print axioms T_twist_affine
#print axioms span_T
end XXZ.StringsIX.Resonance.Model
end
