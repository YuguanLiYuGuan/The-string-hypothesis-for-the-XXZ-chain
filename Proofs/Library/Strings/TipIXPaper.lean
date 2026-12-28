import StringsIX.TipIXActual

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
variable {r : Bool} {P : ChainOp}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {F J : Cluster.Transfer E} {U : Cluster.Flow E G} {V : ℂ → Cluster.Flow E G}
open Bethe
variable {L : ℂ → E →L[ℂ] ℂ} {R : ℂ → E}
variable {A : ℂ → E →L[ℂ] E} {t : ℂ}

open Taylor XXZ.AnnalsGibbs.Distinct.Impurity

theorem hot_limit (h : Window W z ρ) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (hrb : b ∈ Set.Ioo (-ρ) ρ) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun R a => Chain.ratio (model W) z R (m+1) a b)
      (Z W z b (m+1)) atTop {a | Good W (m+1) a} ∧
    AnalyticOnNhd ℂ (Z W z b (m+1)) {a | Good W (m+1) a} := by
  let U := {a | Good W (m+1) a}
  have ho : IsOpen U := regular_open _ _
  let F := fun R a => if 2 ≤ R then Chain.ratio (model W) z R (m+1) a b else 0
  have ha (R : ℕ) : DifferentiableOn ℂ (F R) U := by
    by_cases h : 2 ≤ R
    · simp only [F,ite_eq_left h]
      obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le' h
      exact fun a ha => (finite_value hW hw ha L z b).differentiableAt.differentiableWithinAt
    simp only [F,ite_eq_right h]
    exact differentiableOn_const _
  have hb (a : ℂ) (ha : a ∈ U) : ∃ B : ℝ, ∀ᶠ y in 𝓝 a, ∀ R, ‖F R y‖ ≤ B := by
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha)
    obtain ⟨B,hB,h⟩ := bounded_ratio (m:=m) hW hw hΔ b z (isCompact_closedBall a r)
      (fun _ ht => hs ht)
    refine ⟨B,?_⟩
    filter_upwards [Metric.closedBall_mem_nhds a hr] with y hy R
    unfold F
    split
    · exact h R (by assumption) y hy
    rwa [norm_zero]
  have ht (a : ℂ) (ha : a ∈ U) : Tendsto (fun R => F R a) atTop (𝓝 (Z W z b (m+1) a)) := by
    refine (h.point ha (in_disk hrb)).2.1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with R hR
    exact (ite_eq_left hR).symm
  obtain ⟨hl,hd⟩ := XXZ.StringsIX.locally_of_pointwise ho ha hb ht
  refine ⟨hl.congr_inseparable ?_,fun _ h => hd.analyticAt (ho.mem_nhds h)⟩
  filter_upwards [eventually_ge_atTop 2] with R hR a _
  exact Inseparable.of_eq (ite_eq_left hR)
/-- The conjunction in the manuscript for the actual (d=m+1)-dimensional
insertion at one real temperature and one field. The last equality is
coefficientwise in the square-zero variables. -/
def Insertion (hW : Physical W) (hw : W.s W.η ≠ 0) (b z : ℝ) :=
  Nonvanishing W z b ∧ ∀ m : ℕ,
  (TendstoLocallyUniformlyOn (fun R a => Chain.ratio (model W) z R (m+1) a b)
      (Z W z b (m+1)) atTop {a | Good W (m+1) a} ∧
    AnalyticOnNhd ℂ (Z W z b (m+1)) {a | Good W (m+1) a}) ∧
  ∀ a, Good W (m+1) a →
    AnalyticAt ℝ (fun t => Z W z t (m+1) a) b ∧
    ∀ (k : ℕ) (S : Finset (Fin k)),
      iteratedDeriv S.card (fun t => Z W z t (m+1) a) 0 =
      (matrixCoefficients hW hw z k).q (m+1) a S / (gFactor W (m+1) a)^k

theorem hot_insertion
    (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t)
    (hw : W.s W.η ≠ 0) (z : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ b ∈ Set.Ioo (-ρ) ρ, Insertion (Seam.physical_of_cases hp) hw b z := by
  have hW := Seam.physical_of_cases hp
  have hΔ := (Complex.conj_eq_iff_re.mp (real_delta W)).symm
  obtain ⟨ρ,hr,h⟩ := exists_window hW hw z
  refine ⟨ρ,hr,fun b hb => ⟨?_,fun m => ⟨hot_limit h hW hw hΔ hb m,?_⟩⟩⟩
  · exact Seam.nonzero_given_limit hp hw (fun _ _ hy => (h.point hy (in_disk hb)).2.1)
  · exact fun a hy => ⟨(h.point hy (in_disk hb)).1,fun _ => thermal_series hW hw z hy⟩

theorem ordinary.insertion [CompleteSpace E] [CompleteSpace G]
    (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t)
    (hw : W.s W.η ≠ 0) (h : ordinary z (W.c W.η).re E G) (b : ℝ) :
    Insertion (Seam.physical_of_cases hp) hw b z := by
  have hW := Seam.physical_of_cases hp
  have hΔ := (Complex.conj_eq_iff_re.mp (real_delta W)).symm
  exact ⟨Seam.nonzero_given_limit hp hw (fun _ _ hy => (h.ends.regular hW hw hΔ hy b).2),
    fun m => ⟨h.ends.spectral hW hw hΔ b m,fun a hy =>
      ⟨(h.ends.regular hW hw hΔ hy b).1,fun _ => thermal_series hW hw z hy⟩⟩⟩

#print axioms hot_limit
#print axioms hot_insertion
#print axioms ordinary.insertion
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
