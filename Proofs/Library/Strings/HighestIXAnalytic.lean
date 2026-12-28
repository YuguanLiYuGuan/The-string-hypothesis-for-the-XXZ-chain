import StringsIX.HighestIXPair

/-! The deformation is jointly analytic in the additional highest
weight, all n temperature displacements and the input vector. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)

theorem add_half (b : Variables n) (d a : Bool) (v w : Singlet.State n → ℂ)
    (x : Singlet.State n) (t : ℂ) :
    half c b (v + t • w) d a x = half c b v d a x + t * half c b w d a x := by
  let W := weights c
  let V := shifted W (ColumnTrace.shift W b) 1 0
  have h (l : List (Sites n)) (k : ℕ) (y : Singlet.State n) :
      ordered W.s 1 W.η V l (slot a.toNat (v+t • w)) k y =
      ordered W.s 1 W.η V l (slot a.toNat v) k y +
      t * ordered W.s 1 W.η V l (slot a.toNat w) k y := by
    induction l generalizing k y with
    | nil => by_cases he : k = a.toNat <;> simp [ordered,slot,he]
    | cons i l ih =>
      simp only [ordered,List.foldr_cons] at *
      simp only [localAction,ih]
      split_ifs <;> ring
  unfold half
  rw [h,add_div,mul_div_assoc]

theorem affine (z : ℝ) (n : ℕ) : LocalLine.Affine (joint c z (n:=n)) := by
  intro b v w t
  funext i
  simp only [joint,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
  have h := add_half c b.2 d a (fun x => v (j,x)) (fun x => w (j,x)) i.2 t
  change half c b.2 (fun x => v (j,x) + t*w (j,x)) d a i.2 = _ at h
  rw [h]
  ring

theorem extra_analytic (a d : Bool) (i j : Fin c.s) :
    AnalyticAt ℂ (fun e => c.highest (a,d) e i j) 0 := by
  simp only [highest,highestFull,Matrix.submatrix_apply,Matrix.of_apply]
  apply AnalyticAt.mul (c.a_scale.inv (by rw [scale_zero]; exact c.bulk_ne))
  cases a <;> simp only [highestRaw,Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem half_analytic (d a : Bool) (x : Singlet.State n) (j : Fin c.s) (w : Vec c n) :
    AnalyticAt ℂ (fun p : Param n × Vec c n => half c p.1.2 (fun y => p.2 (j,y)) d a x)
      (0,w) := by
  let W := weights c
  let T := Param n × Vec c n
  let V := fun p : T => shifted W (ColumnTrace.shift W p.1.2) 1 0
  have hξ (i : Sites n) : AnalyticAt ℂ (fun p : T => ColumnTrace.shift W p.1.2 i)
      (0,w) := (shift_analytic W 0 i).comp (f:=fun p : T => p.1.2) (x:=((0:Param n),w))
        (analyticAt_snd.comp (f:=Prod.fst) analyticAt_fst)
  have hs (u : ℂ) : AnalyticAt ℂ W.s u :=
    Differentiable.analyticAt (fun r => (W.deriv r).differentiableAt) u
  have hd (i : Sites n) (k : ℕ) :
      AnalyticAt ℂ (fun p : T => W.s (V p i+k*W.η)) (0,w) :=
    (hs _).comp (f:=fun p : T => V p i+k*W.η)
      (((((hξ i).sub analyticAt_const).sub analyticAt_const).div_const (c:=2)).add analyticAt_const)
  have h (l : List (Sites n)) (k : ℕ) (y : Singlet.State n) :
      AnalyticAt ℂ (fun p : T => ordered W.s 1 W.η (V p) l
        (slot a.toNat (fun u => p.2 (j,u))) k y) (0,w) := by
    induction l generalizing k y with
    | nil =>
      by_cases h : k=a.toNat
      · simp only [ordered,List.foldr_nil,slot, h,↓reduceIte]
        exact ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Space c n => ℂ)
          (j,y)).analyticAt w).comp (x:=((0:Param n),w)) (f:=Prod.snd) analyticAt_snd
      simp [ordered,slot,h,analyticAt_const]
    | cons i l ih =>
      change AnalyticAt ℂ (fun p : T => localAction W.s 1 W.η (V p i) i
        (ordered W.s 1 W.η (V p) l (slot a.toNat (fun u => p.2 (j,u)))) k y) (0,w)
      unfold localAction
      split_ifs <;> first
        | exact ((hd i _).mul (ih _ _)).add (analyticAt_const.mul (ih _ _))
        | exact ((hd i _).mul (ih _ _)).add analyticAt_const
  exact (h (pairs n) d.toNat x).div_const

theorem analytic (z : ℝ) (w : Vec c n) :
    AnalyticAt ℂ (fun p : Param n × Vec c n => joint c z p.1 p.2) (0,w) := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  unfold joint
  apply Finset.analyticAt_fun_sum
  intro j _
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro d _
  exact (analyticAt_const.mul ((extra_analytic c a d i.1 j).comp
    (x:=((0:Param n),w)) (f:=fun p : Param n × Vec c n => p.1.1)
      (analyticAt_fst.comp (f:=Prod.fst) analyticAt_fst))).mul (half_analytic c d a i.2 j w)

#print axioms affine
#print axioms analytic
end XXZ.StringsIX.Highest
end
