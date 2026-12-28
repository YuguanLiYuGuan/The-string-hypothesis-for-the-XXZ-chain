import XXZ.PhaseThreeChartParameters

/-! The two maps for applying the inverse and implicit function theorems.
For the second map, evaluating at positive real arguments avoids division
by the vanishing shift at the endpoints. -/
noncomputable section
open Polynomial Complex Module
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k r : ℕ}

def q0 (d : ℕ) (x : Param n m k r) :=
  monic x.1 * (first x.2.1).comp (orbitLambda m d)
def v0 (d : ℕ) (η : ℂ) (x : Param n m k r) :=
  moveV (n-r*m) m d η (monic x.1) x.2.1
def t0 (d : ℕ) (η : ℂ) (x : Param n m k r) :=
  monic x.1 * (v0 d η x).comp (orbitLambda m d)

def leftMap (w : Normal n m k r) : Coordinates n m k →ₗ[ℂ] ℂ[X] :=
  (degreeLT ℂ _).subtype.comp ((LinearMap.fst ℂ _ _).comp w)

def rightMap (w : Normal n m k r) : Coordinates n m k →ₗ[ℂ] ℂ[X] :=
  (degreeLT ℂ _).subtype.comp ((right _ _).subtype.comp ((LinearMap.snd ℂ _ _).comp w))

def qMove (w : Normal n m k r) (d : ℕ) (t : ℂ) (x : Param n m k r) :=
  q0 d x + C t * leftMap w x.2.2
def tMove (w : Normal n m k r) (d : ℕ) (η t : ℂ) (x : Param n m k r) :=
  t0 d η x + C t * rightMap w x.2.2

def raw (w : Normal n m k r) (d : ℕ) (v : ℂ × Param n m k r) : Values n (r*m) :=
  coord (n-r*m) (n+r*m) (Auxiliary.scalar v.2.2.1)
    (qMove w d 1 v.2) (tMove w d v.1 1 v.2)

def node (i : ℕ) := (i:ℂ)+1

theorem node_pos (i : ℕ) : 0 < (node i).re := by simp [node]; positivity

def output (w : Normal n m k r) (d : ℕ) (v : ℂ × Param n m k r) : Limit.Point n :=
  fun i => normEval (k+r+1) m d v.1 (Auxiliary.scalar v.2.2.1) (monic v.2.1)
    (first v.2.2.1) (v0 d v.1 v.2) (leftMap w v.2.2.2) (rightMap w v.2.2.2) (node i)

namespace Family
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E → Param n m k r} {η : E → ℂ} {z : E}

theorem left_at (w : Normal n m k r) (hx : AnalyticAt ℂ x z) :
    Family (fun u => leftMap w (x u).2.2) z :=
  linear_poly (p:=n-r*m) (y:=fun u => (x u).2.2) (analyticAt_snd.comp (analyticAt_snd.comp hx)) _
    (fun y => mem_degreeLT.mp (w y).1.property)

theorem right_at (w : Normal n m k r) (hx : AnalyticAt ℂ x z) :
    Family (fun u => rightMap w (x u).2.2) z :=
  linear_poly (p:=n+r*m) (y:=fun u => (x u).2.2) (analyticAt_snd.comp (analyticAt_snd.comp hx)) _
    (fun y => mem_degreeLT.mp (w y).2.val.property)

theorem v0_at (hx : AnalyticAt ℂ x z) (hm : 0 < m)
    (h : AnalyticAt ℂ η z) (he : η z = angle d m) :
    Family (fun u => v0 d (η u) (x u)) z :=
  moving (x:=fun u => (x u).2.1) (analyticAt_fst.comp (analyticAt_snd.comp hx)) hm h he
    (monic_at (x:=fun u => (x u).1) (analyticAt_fst.comp hx)) _

theorem q0_at (hx : AnalyticAt ℂ x z) (d : ℕ) : Family (fun u => q0 d (x u)) z :=
  (monic_at (x:=fun u => (x u).1) (analyticAt_fst.comp hx)).mul
    ((first_at (x:=fun u => (x u).2.1) (analyticAt_fst.comp (analyticAt_snd.comp hx))).comp (const _))

theorem t0_at (hx : AnalyticAt ℂ x z) (hm : 0 < m)
    (h : AnalyticAt ℂ η z) (he : η z = angle d m) :
    Family (fun u => t0 d (η u) (x u)) z :=
  (monic_at (x:=fun u => (x u).1) (analyticAt_fst.comp hx)).mul ((v0_at hx hm h he).comp (const _))

end Family

set_option maxHeartbeats 950000 in
theorem raw_at (w : Normal n m k r) (hm : 0 < m) (d : ℕ) (x : Param n m k r) :
    AnalyticAt ℂ (raw w d) (angle d m,x) := by
  let z := (angle d m,x)
  have h : AnalyticAt ℂ (Prod.snd : ℂ × Param n m k r → _) z := analyticAt_snd
  have hq := (Family.q0_at h d).add
    (Family.constMul (analyticAt_const (v:=(1:ℂ))) (Family.left_at w h))
  have ht := (Family.t0_at h hm (η:=Prod.fst) (d:=d) analyticAt_fst rfl).add
    (Family.constMul (analyticAt_const (v:=(1:ℂ))) (Family.right_at w h))
  apply analyticAt_pi_iff.mpr
  rintro (i|i)
  · exact hq.coeff i
  · dsimp only [raw,coord,Sum.elim_inr]
    by_cases hi : i.val=n-r*m
    · simp only [hi,↓reduceIte]
      exact Family.scalar_at (k:=k) (r:=r) (x:=fun u : ℂ × Param n m k r => u.2.2.1) (analyticAt_fst.comp (analyticAt_snd.comp h))
    · simp only [hi,↓reduceIte]
      exact ht.coeff i

set_option maxHeartbeats 1700000 in
theorem output_at (w : Normal n m k r) (hm : 2 ≤ m) (hd : d.Coprime m)
    (x : Param n m k r) : AnalyticAt ℂ (output w d) (angle d m,x) := by
  let z := (angle d m,x)
  have h : AnalyticAt ℂ (Prod.snd : ℂ × Param n m k r → _) z := analyticAt_snd
  have hm' : 0 < m := by omega
  have hs : sinh (angle d m) ≠ 0 := by simpa using angle_regular hm' hd 1 (by omega) hm
  have hc : AnalyticAt ℂ (fun u : ℂ × Param n m k r => u.2.2.1) z := analyticAt_fst.comp (analyticAt_snd.comp h)
  refine analyticAt_pi_iff.mpr (fun i => ?_)
  exact Family.normal (Family.monic_at (x:=fun u : ℂ × Param n m k r => u.2.1) (analyticAt_fst.comp h))
    (Family.first_at hc) (Family.v0_at h hm' (η:=Prod.fst) (d:=d) analyticAt_fst rfl)
    (Family.left_at w h) (Family.right_at w h) (Family.scalar_at hc)
    (η:=Prod.fst) analyticAt_fst hs (node_pos i) (k+r+1) m d

end XXZ.Step61.Chart

