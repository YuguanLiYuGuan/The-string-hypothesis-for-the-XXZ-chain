import StringsIX.BandIXLocal
import StringsIX.BandIXQuotient

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Metric
namespace SeriesEnd
variable {W : Q.Weights} {b z Δ ρ C K x y : ℝ} {a : ℂ} {d n m k l : ℕ}
variable {r : Bool} {P Q : ChainOp} {D F : Square (Fin d) ℂ} {X Y H : JointOp d}
variable {U V : ℝ → ℕ → ℂ} {v : Fin d → ℂ}

theorem ratio (hp : Ends b z Δ ρ K) (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (m : ℕ) {S : Set ℂ} (hs : IsCompact S) (hg : ∀ a ∈ S, Good W (m+1) a) :
    ∃ r C : ℝ, 0 < r ∧ ∀ a ∈ S,
      Disk b r (fun t R => Chain.ratio (model W) z R (m+1) a t) C := by
  have hr := analytic_weighted hp hK hρ (ordinary_bound hW hw hΔ 1)
    (ordinary_insertion hW hw hΔ) (fun _ => 1)
  obtain ⟨r,c,hr',hr'',hc,h⟩ := hr.shrink hρ
    ⟨lower b z Δ,lower_pos ..,(eventually_ge_atTop 2).mono fun R hR => by
      rw [ordinary_ratio]; exact relativeTrace_lower hW hw hΔ b z hR⟩
  obtain ⟨B,hB,hk⟩ := compact_bound hW hw hs hg
  obtain ⟨A,hA⟩ := variation_bound (m+1) B
  refine ⟨r,totalCost K Δ (A+pairCost Δ) (ρ+|b|) (columnWeight z m) / c,hr',?_⟩
  intro a ha
  have ht := hk 0 a ha
  rw [norm_difference hW hw (hg a ha)] at ht
  have hh := (extra_bound hW hw hΔ (hg a ha)).le (add_le_add (hA _ ht) (le_refl _))
  have hu := analytic_weighted hp hK hρ hh
    (extra_insertion hW hw hΔ (hg a ha) ht) (columnWeight z m)
  refine (h hu).replace ?_ le_rfl
  intro t
  filter_upwards with R
  rw [ordinary_ratio,physical_ratio W t z Δ]

def FreeAnalytic (z Δ : ℝ) : Prop :=
  ∀ b : ℝ, ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ Ends b z Δ ρ K

theorem FreeAnalytic.regular (h : FreeAnalytic z Δ) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (hy : Good W (m+1) a) (b : ℝ) :
    AnalyticAt ℝ (fun t => Z W z t (m+1) a) b ∧
    Tendsto (fun R => Chain.ratio (model W) z R (m+1) a b) atTop (𝓝 (Z W z b (m+1) a)) := by
  obtain ⟨ρ,K,hr,hk,hp⟩ := h b
  obtain ⟨r,C,hr',hc⟩ := ratio hp hk hr hW hw hΔ m (isCompact_singleton (x:=a))
    (by rintro _ rfl; exact hy)
  obtain ⟨f,hf,_,ht⟩ := hc a rfl
  have he (t : ℝ) (hu : (t:ℂ) ∈ ball (b:ℂ) r) : Z W z t (m+1) a = f t := by
    rw [Z,ite_eq_right (Nat.succ_ne_zero _)]
    exact (ht t hu).limUnder_eq
  refine ⟨?_,by rw [he b (mem_ball_self hr')]; exact ht b (mem_ball_self hr')⟩
  have ha := hf.analyticAt (ball_mem_nhds _ hr')
  exact (ha.restrictScalars.comp (Complex.ofRealCLM.analyticAt _)).congr
    ((show ∀ᶠ t : ℝ in 𝓝 b, (t:ℂ) ∈ ball (b:ℂ) r from
        Complex.continuous_ofReal.continuousAt (ball_mem_nhds (b:ℂ) hr')).mono
      (fun t ht => (he t ht).symm))

#print axioms ratio
#print axioms FreeAnalytic.regular
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
