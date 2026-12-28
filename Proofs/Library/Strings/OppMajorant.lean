import StringsIX.OppAnalytic

/-! A local majorant for every length. The normalized expectation
is controlled by the product norm and a single differentiated site. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open scoped Matrix.Norms.L2Operator
open Gibbs.Centered
open Filter hiding join
open scoped Topology
set_option maxHeartbeats 740000

variable {M n : ℕ} {η u : ℂ}


variable {b z w Δ B K δ : ℝ} {hp : Interior M η}

open AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Step61.Site.Fusion.Spin.MetricForm.Line
open XXZ.StringsIX.Returns Gibbs.Bond

open AnnalsGibbs.Inversion
variable {phaseBit : Bool} {t : ℝ}

theorem local_pair {X : Type} [TopologicalSpace X] {x y : X → ℝ}
    (hx : Continuous x) (hy : Continuous y)
    (ha : ∀ z, PassNorm.Admissible (M+1) phaseBit t (y z)) (hne : ∀ z, x z ≠ 0)
    (s : X) :
    ∃ R : ℝ, ∀ᶠ z in 𝓝 s, ∀ n i j,
      ‖normal (M+1) (anisotropy t) (point (M+1) phaseBit t (x z) (y z)) n i j‖ ≤ R := by
  let η := anisotropy t
  let v (z : X) := point (M+1) phaseBit t (x z) (y z)
  let d (z : X) : Data (M+1) (M+1) := ⟨η,v z,Spin.scalar (M+1) η (v z),0,0,0⟩
  have hp : Interior (M+1) η := Product.Recovery.interior_nonzero (ha s).positive
  obtain ⟨H,hH⟩ := PassNorm.Admissible.local_U (continuous_const (y:=t)) hx hy ha hne s
  obtain ⟨C,hC⟩ := (Set.finite_range (fun p : Fin (M+2) × Fin (M+2) =>
    ‖wt (M+1) η p.1.val / wt (M+1) η p.2.val‖)).bddAbove
  have hw (i j : Fin (M+2)) : ‖wt (M+1) η i.val / wt (M+1) η j.val‖ ≤ |C| :=
    (hC (Set.mem_range_self (i,j))).trans (le_abs_self C)
  refine ⟨|C| * H,?_⟩
  filter_upwards [hH] with z hz n i j
  exact Interior.norm_pair_of_U (d:=d z) hp rfl (Product.order false n)
    (hz n _) (abs_nonneg C) hw i j

def boundOne (M : ℕ) (η u : ℂ) (R : ℝ) :=
  siteBound M η u (Spin.scalar M η u) false R

theorem boundOne_continuous (hg : Spin.scalar M η u ≠ 0) (R : ℝ) :
    ContinuousAt (fun v => boundOne M η v R) u := by
  have ha (i j : Aux M) : ContinuousAt (fun v => derivPass M η v 0 1 i j) u :=
    continuousAt_pi' fun x => continuousAt_pi' fun y => (der_analytic hg 1 i j x y).continuousAt
  have hh : ContinuousAt (fun v => ∑ a, ∑ b, ‖derivPass M η v 0 1 b a‖) u :=
    tendsto_finsetSum univ fun a _ => tendsto_finsetSum univ fun b _ => (ha b a).norm.tendsto
  exact (continuousAt_const.mul hh).mul continuousAt_const

def price (hp : Interior M η) (D : ℝ) :=
  (∑ i, ‖trWeight hp i‖) * ((∑ j, ‖unitLine M η j‖) * D)

theorem finite_bound (hp : Interior M η) (b z Δ : ℝ) {R D : ℝ}
    (h : ∀ n i j, ‖normal M η u n i j‖ ≤ R)
    (hd : boundOne M η u R ≤ D) (n : ℕ) :
    ‖finiteMean hp b z Δ n u‖ ≤ price hp D := by
  have hD := (siteBound_nonneg M η u (Spin.scalar M η u) false R).trans hd
  have hh : 0 ≤ price hp D := by unfold price; positivity
  by_cases hn : n = 0
  · simpa [hn,finiteMean] using hh
  have he (i j : Aux M) : ‖derivPass M η u 0 n i j‖ ≤ D * n := by
    rw [derivPass,error_sum]
    rw [mul_comm D]
    refine (norm_sum_le _ _).trans ?_
    have eq : (n:ℝ) * D = ∑ _x : Fin n, D := by simp
    rw [eq]
    refine sum_le_sum fun x _ => ?_
    have hx := site_bound (M:=M) (η:=η) (u:=u) (G:=Spin.scalar M η u)
      (r:=false) (C:=R) (fun n i j => by rw [← normal_P]; exact h n i j) n 0 i j x
    simpa only [norm_zero,zero_mul,add_zero] using hx.trans
      (show siteBound M η u (Spin.scalar M η u) false R + ‖(0:ℂ)‖*R ≤ D by
        simpa only [boundOne,norm_zero,zero_mul,add_zero] using hd)
  have hcol (i : Aux M) :
      ‖columnD M η u 0 n i‖ ≤ (∑ j, ‖unitLine M η j‖) * (D * n) := by
    rw [sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum fun j _ =>
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (he i j) (norm_nonneg _)))
  have htr : ‖traceD hp u 0 n‖ ≤ price hp D * n := by
    rw [price,mul_assoc,mul_assoc,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hcol i) (norm_nonneg _)))
  rw [finiteMean,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : (0:ℝ) < n)]
  exact (mean_le_freeNorm (H:=freeExponent b z Δ) (free_self b z Δ n) _).trans
    (Both.of_norm (b:=b) (z:=z) (Δ:=Δ) htr).fwd

#print axioms local_pair
#print axioms boundOne_continuous
#print axioms finite_bound
end XXZ.StringsIX.Resonance.Opp
end
