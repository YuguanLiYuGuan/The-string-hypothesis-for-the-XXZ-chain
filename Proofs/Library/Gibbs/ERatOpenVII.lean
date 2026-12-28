import AnnalsGibbs.EGatRatVII

/-! At the rational point the local weights are s(u) = u and c(u) = 1.
Put u = I*t and divide by I for every site on each of the two passes.
We use Matrix.mul_diagonal and HasDerivAt.smul from
leanprover-community/mathlib4 v4.36.0 (Apache 2.0). -/
noncomputable section
open Matrix Complex Filter
open scoped Matrix.Norms.L2Operator Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product Step33.WallCount
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

def ratInner (l : List (Fin L)) (q t : ℂ) : Row L :=
  Limit.row l 0 I (I*t) *
    Matrix.diagonal (fun a => Limit.b 0 q (sign a * (I*t)) • (1 : Op L)) *
      Limit.row l.reverse 0 I (I*t)

theorem rat_inner_diag (l : List (Fin L)) (q t : ℂ) (a : Bool) :
    ratInner l q t a a = Limit.diag l 0 I q (I*t) a := by
  rw [ratInner, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Fintype.sum_bool, sign, Bool.false_eq_true, ite_false,
    ite_true, neg_one_mul, one_mul, mul_smul_comm, mul_one, smul_mul_assoc, Limit.diag]
  exact add_comm _ _

def ratFlow (l : List (Fin L)) (q t : ℂ) : Aux L :=
  (I⁻¹ ^ (2*l.length)) • coord (ratInner l q t)

theorem rat_flow_cons (i : Fin L) (l : List (Fin L)) (q t : ℂ) :
    ratFlow (i::l) q t = ratGate i t * ratFlow l q t * ratGate i t := by
  have eq : ratInner (i::l) q t =
      Limit.site i 0 I (I*t) * ratInner l q t * Limit.site i 0 I (I*t) := by
    simp [ratInner,Limit.row,mul_assoc]
  simp only [ratFlow,ratGate,eq,coord_mul,List.length_cons,smul_mul_assoc,mul_smul_comm,
    smul_smul,Nat.mul_add,Nat.mul_one,pow_add]
  congr 1
  ring

theorem rat_flow_nil (q t : ℂ) (a b : Bool) :
    ratFlow ([] : List (Fin L)) q t a b =
    if a=b then (1 + q * (sign a * (I*t))) • (1 : PS L) else 0 := by
  by_cases h : a = b
  · simp [ratFlow,ratInner,Limit.row,coord,h,spin_smul,spin_one,Limit.b,Limit.s_zero,Limit.c_zero]
  · simp [ratFlow,ratInner,Limit.row,coord,h]
    rfl

theorem rat_flow_start (q : ℂ) : Jet (ratFlow ([] : List (Fin L)) q) 1
    (Matrix.diagonal fun a => (q * (sign a * I)) • (1 : PS L)) := by
  constructor
  · ext a b : 1
    simp [rat_flow_nil,Matrix.one_apply]
  intro a b
  simp only [rat_flow_nil,Matrix.diagonal_apply]
  by_cases h : a=b
  · simp only [h,ite_true]
    have ht := ((hasDerivAt_id' (0:ℂ)).const_mul I).const_mul (sign b)
    simpa using ((ht.const_mul q).const_add 1).smul_const (1 : PS L)
  · simp only [h,ite_false]
    exact hasDerivAt_const _ _

theorem rat_flow_step (i : Fin L) {l : List (Fin L)} {q : ℂ}
    {M : Aux L} (h : Jet (ratFlow l q) 1 M) (ha : ∀ a b, Away (M a b) i.val) :
    Jet (ratFlow (i::l) q) 1 ((2:ℂ) • edge i 1 + diagAux (atSite i M)) := by
  have e := ((rat_gate_jet i).product h).product (rat_gate_jet i)
  simp only [mul_one,flip_flip,add_mul,first_flip,flip_first,move i ha] at e
  rw [show ratFlow (i::l) q = _ from funext (rat_flow_cons i l q)]
  rw [two_smul,add_right_comm]
  exact e

theorem rat_flow_jet {g : ℝ} {q : ℂ} (hq : q * I = -(2*(g:ℂ)))
    (i : Fin L) (l : List (Fin L)) (hl : (i::l).Nodup) :
    Jet (ratFlow (i::l) q) 1 ((2:ℂ) • edge i 1 + diagAux ((2:ℂ) • inside 1 g i l)) := by
  induction l generalizing i with
  | nil =>
    have move0 := rat_flow_step i (rat_flow_start (L:=L) q) (by
      intro a b
      rw [diagonal_apply]
      split
      · exact fun _ _ => (Commute.one_left _).smul_left _
      · exact fun _ _ => Commute.zero_left _)
    suffices h : (2:ℂ) • inside 1 g i [] =
        atSite i (Matrix.diagonal fun a => (q * (sign a * I)) • (1 : PS L)) by
      rw [h]; exact move0
    simp only [inside_nil,fieldZ,Sz,ofReal_action,ofReal_div,ofReal_one,ofReal_ofNat,atSite,
      Fintype.sum_bool,diagonal_apply,sign,Bool.false_eq_true,Bool.true_eq_false,ite_true,
      ite_false,zero_mul,neg_mul,one_mul,smul_mul_assoc,mul_neg,hq]
    module
  | cons j l ih =>
    obtain ⟨hi,hj⟩ := List.nodup_cons.mp hl
    have hji : j.val ≠ i.val := fun v => hi (by simp [Fin.ext v])
    have m := rat_flow_step i (ih j hj) (by
      intro a b x y
      simp only [Matrix.add_apply,Matrix.smul_apply,edge,of_apply,diagAux,diagonal_apply]
      apply Commute.add_left
      · apply Commute.smul_left
        split
        · exact (E_commute hji _ _ _ _).smul_left _
        · exact E_commute hji _ _ _ _
      · split
        · exact (inside_away 1 g j i l hi x y).smul_left _
        · exact Commute.zero_left _)
    have ms := atSite_step j i 1 (inside 1 g j l)
    rw [ofReal_one] at ms
    rw [ms] at m
    exact m

def ratTrace (l : List (Fin L)) (p q t : ℂ) : PS L :=
  (1 + p*(I*t + I)) • ratFlow l q t false false +
    (1 + p*(-(I*t)-I)) • ratFlow l q t true true

theorem rat_trace_eq (l : List (Fin L)) (p q t : ℂ) :
    ratTrace l p q t = I⁻¹ ^ (2*l.length) •
      spinMatrix (Limit.opFull l 0 I p q (I*t)) := by
  simp only [ratTrace,ratFlow,coord,Matrix.smul_apply,Matrix.of_apply,rat_inner_diag,
    Limit.opFull,spin_add,spin_smul,Limit.b,Limit.s_zero,Limit.c_zero,id_eq,smul_add,
    smul_comm (I⁻¹ ^ (2*l.length)) (1 + p*(I*t + I)),
    smul_comm (I⁻¹ ^ (2*l.length)) (1 + p*(-(I*t)-I))]

theorem rat_trace_jet {p q : ℂ} {g r : ℝ} (hq : q*I = -(2*(g:ℂ))) (hp : p*I = -(2*(r:ℂ)))
    (i : Fin L) (l : List (Fin L)) (hl : (i::l).Nodup) :
    HasDerivAt (ratTrace (i::l) p q)
      ((2:ℂ) • (1 : PS L) + (4:ℂ) • (inside 1 g i l - fieldZ r L i.val)) (0:ℂ) := by
  have h := rat_flow_jet hq i l hl
  have d := (hasDerivAt_id' (0:ℂ)).const_mul I
  have e := ((d.add_const I).const_mul p).const_add 1
  have f := ((d.neg.sub_const I).const_mul p).const_add 1
  have der := (e.smul (h.2 false false)).add (f.smul (h.2 true true))
  convert! der using 1
  simp only [Pi.neg_apply,h.1,Matrix.one_apply_eq,Matrix.add_apply,Matrix.smul_apply,
    diagAux,edge,of_apply,diagonal_apply_eq,ite_true,mul_zero,zero_add,neg_zero,zero_sub,
    mul_one,mul_neg,hp,fieldZ,Sz,ofReal_action,ofReal_div,ofReal_one,ofReal_ofNat]
  linear_combination (norm := module) (-2:ℂ) • E_diag i

theorem rat_ratio (p : ℝ) : Limit.ratio 0 1 p * I = -(2*(p:ℂ)) := by
  rw [Limit.ratio, Limit.s_zero,id_eq,ofReal_one,mul_one,div_mul_cancel₀ _ I_ne_zero]

/-- The reversed order places the field g at site zero and p at the last site. -/
theorem rational_open_derivative (p g : ℝ) (hL : 2 ≤ L) :
    HasDerivAt (ratTrace (chain L) (Limit.ratio 0 1 p) (Limit.ratio 0 1 g))
      ((4*(L:ℂ)-2) • (1 : PS L) + (-4:ℂ) • reduced 1 g p 0 false L) (0:ℂ) := by
  obtain ⟨i,_,l,hl⟩ := at_front hL
  have hn : (i::l).Nodup := by
    rw [← hl]
    exact List.nodup_reverse.mpr (List.nodup_finRange L)
  have hd := rat_trace_jet (rat_ratio g) (rat_ratio p) i l hn
  rw [sum_descending hL 1 g p i l hl, ← hl, ofReal_one, mul_one] at hd
  convert! hd using 1
  module

theorem rational_open {p g : ℝ} (hL : 2 ≤ L) {w : EuclideanSpace ℂ (Bits L)}
    (hw : ‖w‖ = 1)
    (hev : ∀ u : ℂ, ∃ z : ℂ, spinMatrix
      (Limit.opFull (chain L) 0 I (Limit.ratio 0 1 p) (Limit.ratio 0 1 g) u) *ᵥ
        w.ofLp = z • w.ofLp) :
    ∃ e : ℝ, reduced 1 g p 0 false L *ᵥ w.ofLp = (e:ℂ) • w.ofLp := by
  apply read_energy (reduced_self _ _ _ _ _ _) hw (by norm_num : (-4:ℂ) ≠ 0)
    (rational_open_derivative p g hL)
  apply Eventually.of_forall
  intro t
  obtain ⟨z,hz⟩ := hev (I*t)
  refine ⟨I⁻¹ ^ (2*(chain L).length) * z,?_⟩
  rw [rat_trace_eq,smul_mulVec,hz,smul_smul]

#print axioms rat_flow_jet
#print axioms rat_trace_eq
#print axioms rat_trace_jet
#print axioms rational_open_derivative
#print axioms rational_open
end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
