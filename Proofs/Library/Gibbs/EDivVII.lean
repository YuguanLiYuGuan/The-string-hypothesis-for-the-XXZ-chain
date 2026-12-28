import AnnalsGibbs.EFreeVII
import AnnalsGibbs.EBulkVII
import AnnalsGibbs.ETraceVII
/-! Exact division by the simple scalar zero at the free-fermion point. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

open Filter
open scoped Topology

def sh (η t : ℂ) := (sinh η)⁻¹ * sinh (sinh η*t)
def ch (η t : ℂ) := cosh (sinh η*t)

theorem sh_der {η : ℂ} (hc : sinh η ≠ 0) : HasDerivAt (sh η) 1 0 := by
  simpa [hc] using! (((hasDerivAt_id' (0:ℂ)).const_mul (sinh η)).csinh.const_mul
    (sinh η)⁻¹)

theorem ch_der (η : ℂ) : HasDerivAt (ch η) 0 0 := by
  simpa using! ((hasDerivAt_id' (0:ℂ)).const_mul (sinh η)).ccosh

theorem small_gate (i : Fin L) {η : ℂ} (hc : sinh η ≠ 0) (hz : cosh η = 0) (t : ℂ) :
    gate i η t = smallGate i (ch η t) (sh η t) := by
  ext a b : 1
  change (sinh η)⁻¹ • spinMatrix (S i η (sinh η*t) a b) = _
  rw [spin_S]
  by_cases h : a=b <;>
    simp [smallGate,h,sh,ch,sinh_add,hz,smul_add,smul_smul,← mul_assoc,
      mul_right_comm (sinh η)⁻¹ _ (sinh η),hc]

def divided (i : Fin L) (l : List (Fin L)) (η q r t : ℂ) : PS L :=
  regular i (ch η t) (sh η t) r (flow l η q t)

theorem divided_eq {η p : ℂ} {r : ℝ} (hc : sinh η ≠ 0) (hz : cosh η = 0)
    (hp : p*sinh η = -(2*(r:ℂ))) {i : Fin L} {l : List (Fin L)}
    (hi : i ∉ l) (q t : ℂ) :
    traced (i::l) η p q t = (-2*sh η t) • divided i l η q r t := by
  have k := Complex.sinh_sq η
  rw [hz,zero_pow (by decide),zero_sub] at k
  have hs : ch η t ^ 2 = 1 - sh η t ^ 2 := by
    rw [ch,sh,mul_pow,inv_pow,k,inv_neg,inv_one,Complex.cosh_sq]; ring
  have h : -sh η t = sinh η * sinh (sinh η*t) := by
    rw [sh,← neg_mul,show -(sinh η)⁻¹ = sinh η by
      field_simp; linear_combination -k]
  have a : Open.b p (sinh η*t+η) = -sh η t - 2*(r:ℂ)*ch η t := by
    rw [h,Open.b,cosh_add,sinh_add,hz,ch]
    linear_combination cosh (sinh η*t) * hp
  have b : Open.b p (-(sinh η*t)-η) = -sh η t + 2*(r:ℂ)*ch η t := by
    rw [h,show -(sinh η*t)-η = -(sinh η*t+η) by ring,Open.b,cosh_neg,sinh_neg,cosh_add,sinh_add,hz,ch]
    linear_combination -cosh (sinh η*t) * hp
  rw [traced,a,b,flow_cons,small_gate i hc hz]
  exact contract _ _ _ _ _ (flow_fresh _ i hi _ _ _) hs

theorem regular_der (i : Fin L) (η r : ℂ) (hc : sinh η ≠ 0)
    {X : ℂ → Aux L} {A : Aux L} (h : Jet X 1 A) :
    HasDerivAt (fun t => regular i (ch η t) (sh η t) r (X t))
      (atSite i A - (2*r) • zSite i) 0 := by
  have s := sh_der hc
  have c := ch_der η
  have d (a b : Bool) := (h.2 a b).mul_const (E L i.val a b)
  have p := (s.neg.sub (c.const_mul (2*r))).div_const (2:ℂ)
  have q := (s.neg.add (c.const_mul (2*r))).div_const (2:ℂ)
  have f := (((d false false).add (d true true)).add
    (c.smul ((d false true).add (d true false)))).add
    (s.smul ((p.smul ((h.2 false false).mul_const (zSite i))).sub
      (q.smul ((h.2 true true).mul_const (zSite i)))))
  convert! f using 1
  simp [atSite,h.1,sh,ch]
  module

theorem divided_der {η q : ℂ} {g r : ℝ} (hc : sinh η ≠ 0) (hz : cosh η = 0)
    (hq : q*sinh η = -(2*(g:ℂ))) (i j : Fin L) (l : List (Fin L)) (hl : (j::l).Nodup) :
    HasDerivAt (divided i (j::l) η q r)
      ((2:ℂ) • (inside 0 g i (j::l) - fieldZ r L i.val)) (0:ℂ) := by
  have e := regular_der i η r hc (flow_jet hc (Δ:=0) (by simpa using hz) hq j l hl)
  rw [atSite_step] at e
  convert! e using 1
  simp only [inside_cons,fieldZ,zSite,Sz,ofReal_action,ofReal_div,ofReal_one,ofReal_ofNat]
  module

#print axioms sh_der
#print axioms ch_der
#print axioms small_gate
#print axioms divided_eq
#print axioms regular_der
#print axioms divided_der
end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
