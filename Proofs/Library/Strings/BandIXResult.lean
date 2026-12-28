import StringsIX.BandIXSlopes
import StringsIX.ImpxIXIdentities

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
variable {r : Bool} {P : ChainOp} {D F : Square (Fin d) ℂ} {X Y H : JointOp d}
variable {U V : ℝ → ℕ → ℂ} {v : Fin d → ℂ}

open Taylor XXZ.AnnalsGibbs.Distinct.Impurity
theorem FreeAnalytic.whole (h : FreeAnalytic z Δ) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) {i j : ℤ} (hij : i ≤ j)
    (hi : clean W i a) (hj : clean W j a) :
    AnalyticOnNhd ℝ (curve W z i j a) Set.univ := by
  have hg := good_pair hij hi hj
  intro t ht
  unfold curve minor
  cases hd : (j-i).toNat with
  | zero =>
    simp only [Z_zero]
    exact analyticAt_const
  | succ d =>
    rw [hd] at hg
    exact (h.regular hW hw hΔ hg t).1
theorem FreeAnalytic.equations (h : FreeAnalytic z Δ) (hΔ : W.c W.η = Δ)
    (hW : Physical W) (hw : W.s W.η ≠ 0)
    (P : Source W b) (hp : P.Z = Z W z) : P.Identities where
  one := by
    intro y hy
    rw [hp]
    filter_upwards with u
    rw [Z,ite_eq_right one_ne_zero,(limit_one hW hw hy z u).limUnder_eq]
  plucker := by
    intro i j k l hij hjk hkl a hi hj hk hl
    rw [hp]
    have hA := h.whole hW hw hΔ (hij.trans hjk) hi hk
    have hB := h.whole hW hw hΔ (hjk.trans hkl) hj hl
    have hC := h.whole hW hw hΔ ((hij.trans hjk).trans hkl) hi hl
    have hD := h.whole hW hw hΔ hjk hj hk
    have hE := h.whole hW hw hΔ hkl hk hl
    have hF := h.whole hW hw hΔ hij hi hj
    obtain ⟨r,hr,hp⟩ := exists_window hW hw z
    have h₀ : 0 ∈ Set.Ioo (-r) r := ⟨neg_neg_of_pos hr,hr⟩
    have he := (hA.mul hB).eqOn_of_preconnected_of_eventuallyEq
      ((hC.mul hD).add (hE.mul hF)) isPreconnected_univ (Set.mem_univ (0:ℝ))
      ((show ∀ᶠ t : ℝ in 𝓝 0, t ∈ Set.Ioo (-r) r from isOpen_Ioo.mem_nhds h₀).mono (fun u hu =>
        hp.plucker hr hW hw hij hjk hkl hi hj hk hl hu))
    filter_upwards with u
    exact he (Set.mem_univ u)

def custom (h : FreeAnalytic z Δ) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (hn : Nonvanishing W z b) : Source W b where
  Z := Z W z
  Zb d y := deriv (fun u => Z W z u d y) b
  analytic := by
    intro d y hy
    cases d with
    | zero =>
      have e : Z W z b 0 = fun _ => 0 := funext (Z_zero W z b)
      simp [e,Z_zero,analyticAt_const]
    | succ m => exact ⟨(h.spectral hW hw hΔ b m).2 y hy,h.slope hW hw hΔ hy b⟩
  nontrivial := by
    intro d hd
    cases d with
    | zero => omega
    | succ m => exact hn m
  deriv := by
    intro d y hy
    cases d with
    | zero => simp [Z_zero,hasDerivAt_const]
    | succ m => exact (h.regular hW hw hΔ hy b).1.differentiableAt.hasDerivAt

theorem all_sources
    (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t)
    (hw : W.s W.η ≠ 0)
    (h : FreeAnalytic z (W.c W.η).re) (b : ℝ) :
    ∃ P : Source W b, P.Z = Z W z ∧ Limits P z ∧ P.Identities := by
  have hW := Seam.physical_of_cases hp
  have hΔ := (Complex.conj_eq_iff_re.mp (real_delta W)).symm
  have hn := Seam.nonzero_given_limit (z:=z) (b:=b) hp hw
    (fun j a ha => (h.regular hW hw hΔ ha b).2)
  let P := custom h hW hw hΔ hn
  obtain ⟨ρ,_,hr⟩ := exists_window hW hw z
  have hl := hr.limits hW hw (fun _ _ hy t _ => (h.regular hW hw hΔ hy t).1) P rfl
  exact ⟨P,rfl,hl,h.equations hΔ hW hw P rfl⟩

#print axioms FreeAnalytic.equations
#print axioms custom
#print axioms all_sources
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
