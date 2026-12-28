import StringsIX.CoreIXActualCompact
import StringsIX.FlipIXLimit

/-! The exponential bound is uniform in the spectral point on compact
subsets. It covers the single-site return and both orientations. Padding
a return to read its bulk mean costs just the Gibbs cut constant. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open Filter hiding join
open Centered Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

variable {c : Model} {K : Set ℂ} {u : ℂ}

theorem compact_returns (hc : c.p.Coprime c.s) (hk : IsCompact K)
    (hs : K ⊆ c.returnRegion) (a r : Bool) (b z Δ : ℝ) :
    ∃ T δ : ℝ, 0 < T ∧ 0 < δ ∧ ∀ u ∈ K,
      LocalReturns (freeExponent b z Δ) ((c.returnModel u).localOps r a) T δ := by
  obtain ⟨B,δ,hB,hδ,hb⟩ := compact_interior hc hk hs b z Δ
  obtain ⟨D,hD,hd⟩ := compact_letters hk hs a r
  let J := 16 * Bond.size b z Δ
  let K₀ := cutConstant J
  have hK : 0 < K₀ := cutConstant_pos J
  let q : ℝ := Fintype.card c.Core
  let t := q*(q*(D*B*D))
  let v := q*(q*(√K₀*(√K₀*D*B)*D))*Real.exp δ
  let T := D+t+v
  have ht : 0 ≤ t := by unfold t q; positivity
  have hv : 0 ≤ v := by unfold v q; positivity
  have hT : 0 < T := by unfold T; positivity
  refine ⟨T,δ,hT,hδ,fun u hu => ?_⟩
  obtain ⟨h₀,hp,ha⟩ := hd u hu
  let d := c.returnModel u
  have H (k : ℕ) : Control (rootAt b z Δ) (d.localOps r a k) T (T*Real.exp (-δ*k)) := by
    cases k with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
      exact Control.of_norm (h₀.trans (show D ≤ T by unfold T; linarith))
    | succ k =>
      have H₀ := excursion (c:=d) (n:=k) (r:=r) (a:=a) hB hK.le
        (xxz_cut (b:=b) (w:=z) (Δ:=Δ) (J:=J) le_rfl) hD hp ha
        (hb u hu k r) (by positivity)
      refine H₀.mono (show t ≤ T by unfold T; linarith) ?_
      refine le_trans (b:=v * Real.exp (-δ*(k+1:ℕ))) ?_
        (mul_le_mul_of_nonneg_right (show v ≤ T by unfold T; linarith)
          (Real.exp_pos _).le)
      unfold v q
      rw [mul_assoc _ (Real.exp δ),← Real.exp_add,Nat.cast_succ,
        show δ + -δ * (↑k + 1) = -δ*k by ring]
      change ((Fintype.card c.Core:ℝ) * (Fintype.card c.Core *
        (√K₀ * (√K₀ * D * (B * Real.exp (-δ*k))) * D))) ≤ _
      exact le_of_eq (by ring)
  exact ⟨d.local_charge r a,fun k => (H k).op,fun k => (H k).forward,fun k => (H k).backward⟩

theorem compact_padding (hc : c.p.Coprime c.s) (hk : IsCompact K)
    (hs : K ⊆ c.returnRegion) (a : Bool) (b z Δ : ℝ) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ u ∈ K, ∀ N k,
      ‖(c.returnModel u).paddingMean a b z Δ k N‖ ≤ B * Real.exp (-δ*k) := by
  obtain ⟨T,δ,hT,hδ,ht⟩ := compact_returns hc hk hs a false b z Δ
  let J := 16 * Bond.size b z Δ
  have hj := cutConstant_pos J
  refine ⟨(1+cutConstant J)*T,δ,by positivity,hδ,?_⟩
  intro u hu N k
  let d := c.returnModel u
  have hr := (ht u hu).xxz hT.le (J:=J) le_rfl (d.array_inserted false a)
  exact (mean_le_freeNorm (H:=freeExponent b z Δ) (free_self b z Δ (N+(k+1)+N))
    (d.array false a _ k ⟨N,by omega⟩)).trans (hr.decay _ _ _)

theorem compact_finiteMu (hc : c.p.Coprime c.s) (hk : IsCompact K)
    (hs : K ⊆ c.returnRegion) (a : Bool) (b z Δ : ℝ) :
    ∃ C : ℝ, ∀ u ∈ K, ∀ N, ‖(c.returnModel u).finiteMu a b z Δ N‖ ≤ C := by
  obtain ⟨B,δ,hB,hδ,hd⟩ := compact_padding hc hk hs a b z Δ
  have hh : Summable (fun k : ℕ => B*Real.exp (-δ*k)) := (geoms hδ B 0).summable
  refine ⟨∑' k : ℕ, B*Real.exp (-δ*k),fun u hu N => ?_⟩
  exact (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hd u hu N k).trans
    (hh.sum_le_tsum _ fun _ _ => by positivity))

theorem padding_analytic (c : Model) (hu : u.re ≠ 0) (a : Bool) (b z Δ : ℝ) (k N : ℕ) :
    AnalyticAt ℂ (fun v => (c.returnModel v).paddingMean a b z Δ k N) u := by
  have ins (n : ℕ) (i : Fin (n-k)) (x y : Bits n) :
      AnalyticAt ℂ (fun v => (c.returnModel v).array false a n k i x y) u := by
    have hi : (index false (n-k) i).val + (k+1) ≤ n := by
      have h := (index false (n-k) i).isLt
      omega
    simp only [array,atSites,dite_eq_left hi,Matrix.of_apply]
    exact (analyticAt_const.mul (c.O_analytic hu a (k+1) _ _)).mul analyticAt_const
  simp only [paddingMean,central,mean,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (ins _ _ j i)

theorem finiteMu_analytic (c : Model) (hu : u.re ≠ 0) (a : Bool) (b z Δ : ℝ) (N : ℕ) :
    AnalyticAt ℂ (fun v => (c.returnModel v).finiteMu a b z Δ N) u :=
  Finset.analyticAt_fun_sum (range N) fun k _ => c.padding_analytic hu a b z Δ k N

#print axioms XXZ.StringsIX.Resonance.Model.compact_returns
#print axioms XXZ.StringsIX.Resonance.Model.compact_padding
#print axioms XXZ.StringsIX.Resonance.Model.compact_finiteMu
#print axioms XXZ.StringsIX.Resonance.Model.finiteMu_analytic
end XXZ.StringsIX.Resonance.Model
end
