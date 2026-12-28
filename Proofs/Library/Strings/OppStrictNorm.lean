import StringsIX.OppStrictMean

/-! Local deterministic bounds before division by p. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 450000
open Gibbs.Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
variable {c : Model} {b z Δ B C : ℝ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

open Prob Inversion.Reorder Inversion.Reorder.Fusion Inversion.Reorder.Fusion.Selection
open Spin.MetricForm Spin.MetricForm.Line Model
variable {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
variable {M : ℕ} {phaseBit : Bool} {t x y : ℝ}



open Paper117B.Periodic
variable {a g δ : ℝ}

private theorem error_bound {η u : ℂ} {R D : ℝ}
    (h : ∀ n i j, ‖normal M η u n i j‖ ≤ R)
    (hd : boundOne M η u R ≤ D) (n : ℕ) :
    ∀ i j : Aux M, ‖derivPass M η u 0 n i j‖ ≤ D * n := by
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
  exact he

def BothBounds (M : ℕ) (η u : ℂ) (R D : ℝ) : Prop :=
  (∀ r i j n, ‖passZero M η u r i j n‖ ≤ R) ∧
    (∀ r i j (n : ℕ), ‖passAt M η u 0 r i j n‖ ≤ D*n)

theorem local_bounds {v : ℂ} (hv : v ∈ window (M+1) phaseBit t) :
    ∃ R D : ℝ, 0 ≤ R ∧ 0 ≤ D ∧ ∀ᶠ w in 𝓝 v,
      BothBounds (M+1) (anisotropy t) (parameter (M+1) phaseBit t w) R D := by
  let U := window (M+1) phaseBit t
  obtain ⟨R,hR⟩ := local_pair (M:=M) (phaseBit:=phaseBit) (t:=t)
    (show Continuous (fun s : U => (s:ℂ).re) from Complex.continuous_re.comp continuous_subtype_val)
    (show Continuous (fun s : U => (s:ℂ).im) from Complex.continuous_im.comp continuous_subtype_val)
    (fun s => s.property.2) (fun s => s.property.1) ⟨v,hv⟩
  have hr := (eventually_nhds_subtype_iff U ⟨v,hv⟩ (fun w =>
    ∀ n i j, ‖normal (M+1) (anisotropy t) (point (M+1) phaseBit t w.re w.im) n i j‖ ≤ R)).mp hR
  change ∀ᶠ w in 𝓝[U] v, _ at hr
  rw [((window_open _ _ _).nhdsWithin_eq hv)] at hr
  have hc : Continuous (parameter (M+1) phaseBit t) := by unfold parameter; fun_prop
  have hb := (boundOne_continuous (window_scalar hv) R).comp (x:=v) hc.continuousAt
  let D := boundOne (M+1) (anisotropy t) (parameter (M+1) phaseBit t v) R + 1
  refine ⟨|R|,|D|,abs_nonneg _,abs_nonneg _,?_⟩
  filter_upwards [hr,hb.eventually_lt_const (lt_add_one _)] with w hw hh
  let η := anisotropy t
  let u := parameter (M+1) phaseBit t w
  have ha : ∀ n i j, ‖normal (M+1) η u n i j‖ ≤ R := by
    dsimp only [u]
    rw [parameter_eq]
    exact hw
  have he := error_bound ha (D:=|D|) (le_trans hh.le (le_abs_self D))
  constructor
  · intro r i j n
    have hn := (ha n i j).trans (le_abs_self R)
    rw [normal_P] at hn
    unfold passZero
    cases r
    · exact hn
    rw [← reflect_pair,Gibbs.Bond.reflect_norm]
    exact hn
  intro r i j n
  unfold passAt
  cases r
  · exact he n i j
  exact (error_reflection (M+1) n η u (Spin.scalar (M+1) η u) 0 i j 0 0 0).1.le.trans (he n i j)

theorem start_local_bounds {v : ℂ} (hv : v ∈ Twisted.domain phaseBit δ)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|) :
    ∃ R D : ℝ, 0 ≤ R ∧ 0 ≤ D ∧ ∀ᶠ w in 𝓝 v,
      BothBounds (M+1) (anisotropy t) (Twisted.start M t w) R D := by
  let shift (w : ℂ) := w - (Line.phase phaseBit : ℂ)*Complex.I
  have eq (w : ℂ) : parameter (M+1) phaseBit t (shift w) = Twisted.start M t w := by
    simp only [parameter,shift,sub_add_cancel,Twisted.start,Nat.cast_succ]
    ring
  have hs : Continuous shift := by unfold shift; fun_prop
  have hw : shift v ∈ window (M+1) phaseBit t := by
    constructor
    · simpa [shift] using hv.1
    simpa [shift] using (Gibbs.Bond.admissible_width (Nat.succ_pos M) hp hd hv.2)
  obtain ⟨R,D,hR,hD,h⟩ := local_bounds hw
  exact ⟨R,D,hR,hD,by simpa only [eq] using (hs.tendsto v).eventually h⟩

#print axioms local_bounds
#print axioms start_local_bounds
end XXZ.StringsIX.Resonance.Opp.General
end
