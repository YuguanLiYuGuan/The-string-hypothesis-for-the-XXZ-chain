import StringsIX.HighestIXGerm

/-! At weight zero, projection at height zero exactly reproduces
the thermal column with its unchanged site shifts. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)

theorem row_zero (a d : Bool) (j : Fin c.s) :
    c.highest (a,d) 0 c.topHeight j =
      if j=c.topHeight then (if d=a then 1 else 0) else 0 := by
  have hn := c.bulk_ne
  cases a <;> cases d <;>
    simp [highest,highestFull,highestRaw,Spin.opposite,c.scale_zero,topHeight,
      Fin.ext_iff,eq_comm (a:=0) (b:=j.val),hn]

def atTopHeight (v : Vec c n) : Singlet.State n → ℂ := fun x => v (c.topHeight,x)

theorem top_apply (z : ℝ) (b : Variables n) (v : Vec c n) :
    atTopHeight c (joint c z (0,b) v) =
      (normPair c n)⁻¹ • basic (weights c) z n 0 b (atTopHeight c v) := by
  funext x
  change (∑ j : Fin c.s, ∑ a : Bool, ∑ d : Bool,
      weight z a * c.highest (a,d) 0 c.topHeight j *
        half c b (fun y => v (j,y)) d a x) = _
  rw [Finset.sum_eq_single c.topHeight]
  · have h : (Real.exp (z/2) : ℂ) = twist z 1 * Complex.exp z := by
      rw [twist,ofReal_exp,ofReal_div,ofReal_ofNat,Nat.cast_one,← exp_add]
      congr 1
      ring
    have h' : (Real.exp (-z/2) : ℂ) = twist z 1 := by
      simp [twist]
    unfold atTopHeight
    simp only [Fintype.sum_bool,row_zero, Bool.true_eq_false,Bool.false_eq_true,
      ↓reduceIte, weight, h, h',half,Pi.smul_apply,smul_eq_mul, basic,
      column,ColumnTrace.action,sum_range_succ,sum_range_zero,Bool.toNat_true,
      Bool.toNat_false,pow_zero,pow_one]
    ring
  · intro j _ hj
    simp [row_zero,hj]
  simp

variable {c} {z : ℝ}

def Branch.top (v : Branch c z n) (b : Variables n) : Singlet.State n → ℂ :=
  atTopHeight c (v.line (0,b))

theorem Branch.top_init (v : Branch c z n) : v.top 0 = Singlet.amplitude := by
  funext x
  change v.line 0 (c.topHeight,x) = _
  rw [v.initial]
  simp [ref]

theorem Branch.top_analytic (v : Branch c z n) : AnalyticAt ℂ v.top 0 := by
  apply analyticAt_pi_iff.mpr
  intro x
  exact ((analyticAt_pi_iff.mp v.regular) (c.topHeight,x)).comp
    (x:=(0:Variables n)) (f:=fun b : Variables n => ((0:ℂ),b))
    (analyticAt_const.prod analyticAt_id)

theorem Branch.project (v : Branch c z n) :
    ∀ᶠ b in 𝓝 (0:Variables n),
      v.top b (canonical n) = 1 ∧
      basic (weights c) z n 0 b (v.top b) = (normPair c n * v.value (0,b)) • v.top b := by
  have ht : Tendsto (fun b : Variables n => ((0:ℂ),b)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually v.selected] with b hb
  refine ⟨hb.normalized,?_⟩
  have he := congrArg (atTopHeight c) hb.eigen
  rw [top_apply] at he
  change (normPair c n)⁻¹ • basic (weights c) z n 0 b (v.top b) =
    v.value (0,b) • v.top b at he
  rw [mul_smul,← he,smul_inv_smul₀ (normPair_ne c n)]

#print axioms row_zero
#print axioms top_apply
#print axioms Branch.top_analytic
#print axioms Branch.project
end XXZ.StringsIX.Highest
end
