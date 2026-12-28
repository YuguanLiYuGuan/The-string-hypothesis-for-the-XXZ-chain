import StringsIX.ImpLine
import StringsIX.ImpJets
import StringsIX.RatDifferentInput

/-! Thermal pairs only. There are 2n column sites, ordered +,− for
each thermal shift λᵢ = 2s(η)βᵢ, and each site is spin 1/2.
The fundamental column has an analytic eigenvector germ, normalized
by restricting one of its nonzero coordinates to the value 1. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe
variable {W : Q.Weights} {n : ℕ} {z : ℝ}

abbrev Sites (n : ℕ) := Fin n × Bool
abbrev Variables (n : ℕ) := Fin n → ℂ

def pairs (n : ℕ) : List (Sites n) := (List.finRange n).product [false,true]

theorem pairs_nodup (n : ℕ) : (pairs n).Nodup :=
  (List.nodup_finRange n).product (by simp)

def shift (W : Q.Weights) (b : Variables n) (i : Sites n) :=
  if i.2 then -(W.η+W.s W.η*b i.1) else W.η+W.s W.η*b i.1

theorem shift_analytic (W : Q.Weights) (b : Variables n) (i : Sites n) :
    AnalyticAt ℂ (fun x => shift W x i) b := by
  have hx : AnalyticAt ℂ (fun x : Variables n => x i.1) b :=
    (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) i.1).analyticAt _
  have h : AnalyticAt ℂ (fun x : Variables n => W.η+W.s W.η*x i.1) b :=
    analyticAt_const.add (analyticAt_const.mul hx)
  unfold shift
  split_ifs
  · exact h.neg
  exact h

def pair (W : Q.Weights) (y b : ℂ) :=
  phi W ((W.η+W.s W.η*b)-y) * phi W (-(W.η+W.s W.η*b)-y)

theorem vacuum_pairs (W : Q.Weights) (b : Variables n) (y : ℂ) :
    vacuum W (shift W b) (pairs n) y = ∏ i, pair W y (b i) := by
  have e (l : List (Fin n)) :
      vacuum W (shift W b) (l.product [false,true]) y =
        (l.map (fun i => pair W y (b i))).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change phi W (shift W b (i,false)-y) * (phi W (shift W b (i,true)-y) *
        vacuum W (shift W b) (l.product [false,true]) y) =
        pair W y (b i) * (l.map (fun i => pair W y (b i))).prod
      rw [ih,←mul_assoc]
      rfl
  rw [pairs,e,←List.prod_toFinset _ (List.nodup_finRange n)]
  congr 1
  ext i
  simp

theorem pair_zero (W : Q.Weights) (y : ℂ) : pair W y 0 = gFactor W 1 y := by
  simp only [pair,gFactor,Nat.cast_one,one_mul,mul_zero,add_zero]
  rw [show W.η-y = -y+W.η by ring,show -W.η-y = -y-W.η by ring]

def values (W : Q.Weights) (b : Variables n) (x : Sites n → Bool)
    (w : SpinAmplitudes (Sites n)) : Frame (Sites n) :=
  ⟨shift W b,pairs n,x,w⟩

structure Branch (W : Q.Weights) (z : ℝ) (n : ℕ) where
  x : Sites n → Bool
  w : Variables n → SpinAmplitudes (Sites n)
  analytic : ∀ u, AnalyticAt ℂ (fun b => w b u) 0
  line : ∀ᶠ b in 𝓝 0, (values W b x (w b)).Line W z

def direction (i : Fin n) : Variables n := Pi.single i 1

namespace Branch
variable (A : Branch W z n)

def frame (b : Variables n) := values W b A.x (A.w b)
def q (d : ℕ) (y : ℂ) (b : Variables n) := (A.frame b).q W z d y
def coeff (d : ℕ) (y : ℂ) : Taylor.Coeff n := fun S =>
  Jets.mixed direction S (A.q d y) 0

theorem zero (y : ℂ) : A.q 0 y = 0 := funext fun _ => Frame.zero _ _ _ _

theorem one (y : ℂ) :
    A.q 1 y =ᶠ[𝓝 0] fun b => ∏ i, pair W y (b i) := by
  filter_upwards [A.line] with b h
  exact (h.one y).trans (vacuum_pairs W b y)

theorem at_zero (y : ℂ) :
    A.coeff 1 y ∅ = (phi W (-y+W.η)*phi W (-y-W.η))^n := by
  rw [coeff,Jets.empty,(A.one y).self_of_nhds]
  simp [pair_zero,gFactor]

theorem at_empty (A : Branch W z 0) (d : ℕ) (y : ℂ) :
    A.q d y 0 = (trace z d : ℂ) := by
  cases d with
  | zero => simp [A.zero,trace]
  | succ m =>
    have hx : A.w 0 A.x = 1 := A.line.self_of_nhds.normalized
    rw [q,Frame.succ]
    change column W z _ [] m y (A.w 0) A.x = _
    rw [column_empty,hx,mul_one]

theorem joint (d : ℕ) (y : ℂ) :
    AnalyticAt ℂ (fun p : Variables n × ℂ => A.q d p.2 p.1) (0,y) := by
  cases d with
  | zero => simp [A.zero,analyticAt_const]
  | succ m =>
    simp only [q,Frame.succ]
    exact column_analytic W z (pairs n) m
      (ξ:=fun p : Variables n × ℂ => shift W p.1) (y:=Prod.snd) (w:=fun p => A.w p.1)
      (fun i => (shift_analytic W (0:Variables n) i).comp (f:=Prod.fst) (x:=((0:Variables n),y)) analyticAt_fst)
      analyticAt_snd (fun x => (A.analytic x).comp (f:=Prod.fst) (x:=((0:Variables n),y)) analyticAt_fst) A.x

theorem regular (d : ℕ) (y : ℂ) : AnalyticAt ℂ (A.q d y) 0 :=
  (A.joint d y).comp (f:=fun b => (b,y)) (analyticAt_id.prod analyticAt_const)

theorem continuous (d : ℕ) (S : Finset (Fin n)) :
    Continuous fun y => A.coeff d y S :=
  Jets.continuous direction (fun p : Variables n × ℂ => A.q d p.2 p.1) (A.joint d) S

theorem coeff_zero (y : ℂ) : A.coeff 0 y = 0 := by
  have hz := A.zero y
  funext S
  have e : Jets.mixed direction S (A.q 0 y) = 0 := by
    induction S using Finset.induction_on_min with
    | empty => rwa [Jets.empty]
    | insert i S hi ih =>
      rw [Jets.insert_min direction hi,ih]
      funext x
      simp [Jets.partialAt]
  exact congrFun e 0
end Branch

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.pairs_nodup
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.shift_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.vacuum_pairs
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.pair_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Branch.one
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Branch.at_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Branch.at_empty
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Branch.joint
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Branch.regular
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Branch.continuous
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Branch.coeff_zero
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
