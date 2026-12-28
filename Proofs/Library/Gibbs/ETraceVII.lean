import AnnalsGibbs.EBulkVII

/-! Contract the two diagonal entries with the actual right boundary. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

def traced (l : List (Fin L)) (η p q t : ℂ) : PS L :=
  Open.b p (sinh η*t + η) • flow l η q t false false +
    Open.b p (-(sinh η*t)-η) • flow l η q t true true

theorem traced_eq (l : List (Fin L)) (η p q t : ℂ) :
    traced l η p q t = (sinh η)⁻¹ ^ (2*l.length) •
      spinMatrix (Open.tau l η 0 p q (sinh η*t)) := by
  unfold traced flow
  rw [Open.tau,spin_add,spin_smul,spin_smul,smul_add,
    smul_comm ((sinh η)⁻¹ ^ (2*l.length)) (Open.b p (sinh η*t + η)),
    smul_comm ((sinh η)⁻¹ ^ (2*l.length)) (Open.b p (-(sinh η*t)-η))]
  rfl

theorem traced_jet {η p q : ℂ} {Δ g r : ℝ} (hc : sinh η ≠ 0)
    (hz : cosh η = Δ) (hq : q*sinh η = -(2*(g:ℂ))) (hp : p*sinh η = -(2*(r:ℂ)))
    (i : Fin L) (l : List (Fin L)) (hl : (i::l).Nodup) :
    traced (i::l) η p q 0 = (2*(Δ:ℂ)) • (1 : PS L) ∧
    HasDerivAt (traced (i::l) η p q)
      ((4*(Δ:ℂ)^2-2) • (1 : PS L) +
       (4*(Δ:ℂ)) • (inside Δ g i l - fieldZ r L i.val)) (0:ℂ) := by
  have h := flow_jet hc hz hq i l hl
  constructor
  · simp [traced,h.1,Open.b,hz,← add_smul,two_mul]; ring
  have d := (hasDerivAt_id' (0:ℂ)).const_mul (sinh η)
  have e := d.add_const η
  have f := d.neg.sub_const η
  have der := (((e.ccosh.add (e.csinh.const_mul p)).smul (h.2 false false)).add
     ((f.ccosh.add (f.csinh.const_mul p)).smul (h.2 true true)))
  convert! der using 1
  simp only [Pi.neg_apply,Pi.add_apply,h.1,Matrix.one_apply_eq,Matrix.add_apply,Matrix.smul_apply,diagAux,edge,
    of_apply,diagonal_apply_eq,ite_true,mul_zero,zero_add,neg_zero,zero_sub,
    Complex.cosh_neg,Complex.sinh_neg,mul_one,hz,neg_mul,mul_neg,hp,fieldZ,Sz,
    ofReal_action,ofReal_div,ofReal_one,ofReal_ofNat]
  have k := Complex.sinh_sq η
  rw [hz] at k
  linear_combination (norm := module) (-(2*(Δ:ℂ)^2)) • E_diag i - (2:ℂ) •
    (congrArg (fun z : ℂ => z • (1 : PS L)) k)

#print axioms traced_eq
#print axioms traced_jet
end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
