import InsState
import PairInsert

/-! Continue the numerator first, so that no assumption about the zeros
of the finite partition function is required. Mathlib's one-variable
identity theorem is applied twice. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

open Filter Gibbs
open scoped Topology
variable {d e n : ℕ}

private theorem from_real {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    (hg : AnalyticOnNhd ℂ g Set.univ) (h : ∀ x : ℝ, f x = g x) : f = g := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hx => by simpa using hx)
  exact hf.eq_of_frequently_eq (z₀ := (0:ℂ)) hg
    (fun hh => (ht.eventually hh).exists.elim fun x hx => hx (h x))

theorem complex_numerator (Δ : ℝ) (A : Physical (n+1)) (F : Params → ℂ)
    (hf : ∀ w, AnalyticAt ℂ F w)
    (h : ∀ b z : ℝ, Insertion.mean b z Δ A = F (b,z) / den Δ (b,z) n)
    (w : Params) :
    pairNumerator Δ A w = pref w n * F w := by
  let G := fun v => pref v n * F v
  have hg (v : Params) : AnalyticAt ℂ G v := by
    have hp : AnalyticAt ℂ (fun w => pref w n) v := by
      have hv : AnalyticAt ℂ (fun w : Params => w.2) v := analyticAt_snd
      exact (hv.neg.mul analyticAt_const).div_const.cexp'
    exact hp.mul (hf v)
  have he (b z : ℝ) : pairNumerator Δ A (b,z) = G (b,z) := by
    have hn : matrixPairZ Δ (n+1) (b,z) ≠ 0 := by
      rw [matrixPairZ_partition]
      exact Complex.ofReal_ne_zero.mpr (partition_pos (free_self b z Δ (n+1))).ne'
    have hr := pairNumerator_ratio b Δ z A
    rw [← mean_state,h b z,normalize] at hr
    exact (div_left_inj₀ hn).mp hr
  have hz (b : ℝ) : (fun u : ℂ => pairNumerator Δ A (b,u)) = (fun u => G (b,u)) := by
    have hp (u : ℂ) : AnalyticAt ℂ (fun x : ℂ => ((b:ℂ),x)) u := by fun_prop
    exact from_real (fun u _ => (pairNumerator_analytic Δ A (b,u)).comp_of_eq (hp u) rfl)
      (fun u _ => (hg (b,u)).comp_of_eq (hp u) rfl) (he b)
  have hp (u : ℂ) : AnalyticAt ℂ (fun x : ℂ => (x,w.2)) u := by fun_prop
  have hb : (fun u : ℂ => pairNumerator Δ A (u,w.2)) = (fun u => G (u,w.2)) :=
    from_real (fun u _ => (pairNumerator_analytic Δ A (u,w.2)).comp_of_eq (hp u) rfl)
      (fun u _ => (hg (u,w.2)).comp_of_eq (hp u) rfl) (fun b => congrFun (hz b) w.2)
  exact congrFun hb w.1

theorem numerator_one (Δ : ℝ) (p q : ℕ) (hd : 0 < d) (X : Physical d) (w : Params) :
    pairNumerator Δ (placed (p+(d+1)+q+1) p X) w = pref w (p+(d+1)+q) *
      pairLeft w ((pairStep Δ w ^ p) (physicalOp Δ w X ((pairStep Δ w ^ q) rightEnd))) := by
  let F : Params → ℂ := fun v => pairLeft v ((pairStep Δ v ^ p)
    (physicalOp Δ v X ((pairStep Δ v ^ q) rightEnd)))
  refine complex_numerator Δ _ F ?_ (fun b z => spin_one b z Δ p q hd X) w
  intro v
  have hT := analytic_pair Δ v
  have hv : AnalyticAt ℂ (fun w => (pairStep Δ w ^ q) rightEnd) v :=
    eval_pair (hT.pow q) analyticAt_const
  exact eval_pair (analytic_pairLeft _) (eval_pair (hT.pow p)
    (eval_pair (analytic_operator (physical d) X Δ v) hv))

theorem numerator_two (Δ : ℝ) (p m q : ℕ) (hd : 0 < d) (he : 0 < e)
    (X : Physical d) (Y : Physical e) (hc : conserving X) (w : Params) :
    let n := p+(d+1)+m+(e+1)+q
    pairNumerator Δ (placed (n+1) p X * placed (n+1) (p+(d+1)+m) Y) w =
      pref w n * pairLeft w ((pairStep Δ w ^ p) (physicalOp Δ w X
        ((pairStep Δ w ^ m) (physicalOp Δ w Y ((pairStep Δ w ^ q) rightEnd))))) := by
  intro n
  let F : Params → ℂ := fun v => pairLeft v ((pairStep Δ v ^ p) (physicalOp Δ v X
    ((pairStep Δ v ^ m) (physicalOp Δ v Y ((pairStep Δ v ^ q) rightEnd)))))
  refine complex_numerator Δ _ F ?_ (fun b z => spin_two b z Δ p m q hd he X Y hc) w
  intro v
  have hT := analytic_pair Δ v
  have hv : AnalyticAt ℂ (fun w => (pairStep Δ w ^ q) rightEnd) v :=
    eval_pair (hT.pow q) analyticAt_const
  have hy := eval_pair (analytic_operator (physical e) Y Δ v) hv
  exact eval_pair (analytic_pairLeft _) (eval_pair (hT.pow p)
    (eval_pair (analytic_operator (physical d) X Δ v) (eval_pair (hT.pow m) hy)))

/-- The denominator is simultaneously nonzero at every length in
the neighbourhood supplied by physical_insertions. -/
theorem complex_ratios {K γ : ℝ} {w : Params} {Δ : ℝ}
    {t : Params → ℂ} {P : Params → H →L[ℂ] H} {u : Params → H}
    {ψ : Params → H →L[ℂ] ℂ} (h : PhysicalBounds Δ t P u ψ w K γ) :
    (∀ n : ℕ, matrixPairZ Δ (n+1) w ≠ 0) ∧
    (∀ (p q d : ℕ) (_ : 0 < d) (X : Physical d),
      let n := p+(d+1)+q
      pairNumerator Δ (placed (n+1) p X) w / matrixPairZ Δ (n+1) w =
        physicalOne Δ w p q X) ∧
    (∀ (p m q d e : ℕ) (_ : 0 < d) (_ : 0 < e) (X : Physical d) (Y : Physical e),
      conserving X →
      let n := p+(d+1)+m+(e+1)+q
      pairNumerator Δ (placed (n+1) p X * placed (n+1) (p+(d+1)+m) Y) w /
        matrixPairZ Δ (n+1) w = physicalTwo Δ w p m q X Y) := by
  refine ⟨fun n => ?_,fun p q d hd X => ?_,fun p m q d e hd he X Y hc => ?_⟩
  · rw [den_spin]
    exact mul_ne_zero (Complex.exp_ne_zero _) (h.nonzero.2 n)
  · dsimp only
    rw [numerator_one Δ p q hd X,physicalOne,one,normalize]
  · dsimp only
    rw [numerator_two Δ p m q hd he X Y hc,physicalTwo,two,normalize]

#print axioms numerator_one
#print axioms numerator_two

end XXZ.AnnalsGibbs.Original.Insertion
end
