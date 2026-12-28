import StringsIX.ImpxIXSource
import StringsIX.SpinImpOne

/-! Apply the project Taylor argument on the common real interval.
Here the underlying curves are the thermodynamic limits themselves.
The Plücker relation on this interval does not need a nonvanishing
witness or real analyticity on the rest of the line. -/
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

open Taylor XXZ.AnnalsGibbs.Distinct.Impurity
variable {W : Q.Weights} {ρ z b : ℝ} {a : ℂ} {i j k l : ℤ}

theorem interval_unique {X Y : ℝ → ℂ} {U : Set ℝ}
    (hc : IsPreconnected U) (h0 : (0:ℝ) ∈ U)
    (hx : AnalyticOnNhd ℝ X U) (hy : AnalyticOnNhd ℝ Y U)
    (h : ∀ n, iteratedDeriv n X 0 = iteratedDeriv n Y 0) : U.EqOn X Y := by
  have hx₀ := hx 0 h0
  have hy₀ := hy 0 h0
  have hz : analyticOrderAt (X-Y) 0 = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hx₀.sub hy₀)).mpr
    intro k _
    rw [iteratedDeriv_sub hx₀.contDiffAt hy₀.contDiffAt,h,sub_self]
  have he : X =ᶠ[𝓝 (0:ℝ)] Y :=
    (analyticOrderAt_eq_top.mp hz).mono fun _ he => sub_eq_zero.mp he
  exact hx.eqOn_of_preconnected_of_eventuallyEq hy hc h0 he

def curve (W : Q.Weights) (z : ℝ) (i j : ℤ) (a : ℂ) (u : ℝ) :=
  minor (Z W z u) W.η i j a

theorem Window.curve_analytic (h : Window W z ρ) (hij : i ≤ j)
    (hi : clean W i a) (hj : clean W j a) :
    AnalyticOnNhd ℝ (curve W z i j a) (Set.Ioo (-ρ) ρ) := by
  have hg := good_pair hij hi hj
  intro t ht
  unfold curve minor
  cases hd : (j-i).toNat with
  | zero =>
    simp only [Z_zero]
    exact analyticAt_const
  | succ d =>
    rw [hd] at hg
    exact (h.point hg (in_disk ht)).1

theorem all_terms (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    (n d : ℕ) {y : ℂ} (hy : Good W d y) (S : Finset (Fin n)) :
    (matrixCoefficients hW hw z n).q d y S / (gFactor W d y)^n =
      iteratedDeriv S.card (fun u => Z W z u d y) 0 := by
  cases d with
  | zero => simp [matrixCoefficients,Branch.transfer,Branch.coeff_zero,Z_zero]
  | succ m => exact (thermal_series hW hw z hy S).symm

theorem curve_expansion (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ)
    (hij : i ≤ j) (hi : clean W i a) (hj : clean W j a) :
    (matrixCoefficients hW hw z n).column.Q i j a =
      fun S => pairFactor W i j a n * jet n (curve W z i j a) S := by
  have hg := good_pair hij hi hj
  funext S
  have he := (div_eq_iff (pow_ne_zero n (show gFactor W (j-i).toNat
    (a+((i+j:ℤ):ℂ)*W.η) ≠ 0 from mul_ne_zero hg.1 hg.2))).mp (all_terms hW hw z n _ hg S)
  rw [Transfer.column_eq,pair_eq_g hij]
  exact he.trans (mul_comm ..)

theorem Window.plucker (h : Window W z ρ) (hr : 0 < ρ)
    (hW : Physical W) (hw : W.s W.η ≠ 0) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (hi : clean W i a) (hj : clean W j a) (hk : clean W k a) (hl : clean W l a) :
    (Set.Ioo (-ρ) ρ).EqOn (curve W z i k a * curve W z j l a)
      (curve W z i l a * curve W z j k a + curve W z k l a * curve W z i j a) := by
  have h₀ : 0 ∈ Set.Ioo (-ρ) ρ := ⟨neg_neg_of_pos hr,hr⟩
  have hA := h.curve_analytic (hij.trans hjk) hi hk
  have hB := h.curve_analytic (hjk.trans hkl) hj hl
  have hC := h.curve_analytic ((hij.trans hjk).trans hkl) hi hl
  have hD := h.curve_analytic hjk hj hk
  have hE := h.curve_analytic hkl hk hl
  have hF := h.curve_analytic hij hi hj
  refine interval_unique isPreconnected_Ioo h₀ (hA.mul hB)
    ((hC.mul hD).add (hE.mul hF)) fun n => ?_
  have he := (matrixCoefficients hW hw z n).column.finite hw hij hjk hkl a
  rw [curve_expansion hW hw z n (hij.trans hjk) hi hk,
    curve_expansion hW hw z n (hjk.trans hkl) hj hl,
    curve_expansion hW hw z n ((hij.trans hjk).trans hkl) hi hl,
    curve_expansion hW hw z n hjk hj hk,curve_expansion hW hw z n hkl hk hl,
    curve_expansion hW hw z n hij hi hj,product_scale,product_scale,product_scale,
    product_jet n (hA 0 h₀) (hB 0 h₀),product_jet n (hC 0 h₀) (hD 0 h₀),
    product_jet n (hE 0 h₀) (hF 0 h₀)] at he
  have h₁ : pairFactor W i l a n * pairFactor W j k a n =
      pairFactor W i k a n * pairFactor W j l a n := by simp only [pairFactor,mul_pow]; ring
  have h₂ : pairFactor W k l a n * pairFactor W i j a n =
      pairFactor W i k a n * pairFactor W j l a n := by simp only [pairFactor,mul_pow]; ring
  rw [h₁,h₂,←mul_add] at he
  rw [iteratedDeriv_add ((hC 0 h₀).mul (hD 0 h₀)).contDiffAt ((hE 0 h₀).mul (hF 0 h₀)).contDiffAt]
  exact mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero n (mul_ne_zero hi hk)) (pow_ne_zero n (mul_ne_zero hj hl))) he

theorem Window.identities (h : Window W z ρ) (hr : 0 < ρ)
    (hW : Physical W) (hw : W.s W.η ≠ 0) (hb : b ∈ Set.Ioo (-ρ) ρ)
    (P : Source W b) (hp : P.Z = Z W z) : P.Identities where
  one := by
    intro y hy
    rw [hp]
    filter_upwards with u
    rw [Z,ite_eq_right one_ne_zero,(limit_one hW hw hy z u).limUnder_eq]
  plucker := by
    intro i j k l hij hjk hkl a hi hj hk hl
    rw [hp]
    filter_upwards [isOpen_Ioo.mem_nhds hb] with u hu
    exact h.plucker hr hW hw hij hjk hkl hi hj hk hl hu

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.curve_expansion
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Window.plucker
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Window.identities
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
