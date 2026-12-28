import Bridge.AxisSplitMean
import StringsIX.OppStrictSmall
import StringsIX.OppStrictSector

/-!
The centred derivative of a double row of passes is o(L) in the canonical Gibbs law (04_inversion.tex:300-330, for any
local matrices).

The product of two fused transfer matrices with displaced arguments is a sum over t of a_t(s) X_t(s) Y_t(s), where Y_t is an
entry of a pass, and X_t is an entry of the pass in the reverse order for open chains and 1 for periodic chains (`ringR`).

* `reflect_passR`: the reflection of the chain exchanges the two orders;
* `Bulk.small`: the centred derivative of a pass, in both orders, and its adjoint satisfy `Model.sublinear`, the condition on the
  Hilbert-Schmidt norms in the free Gibbs states for which the absolute mean in the canonical Gibbs law of every orthonormal
  eigenbasis of the Hamiltonian is o(L);
* `ring_tiny`: hence so does the derivative of the double row at s = 0 minus r L d times its value, where d = `centreR` and
  r = 1 for periodic, r = 2 for open chains;
* `ring_norm`: this derivative is O(L) in norm, with a constant in terms of the bounds of the pass, of the derivative of one local
  matrix and of the coefficients.

The files `StringsIX.OppStrictSmall`, `OppStrictSector`, `OppStrictThermal`, `OppIXReflection` contain the same statements for the
hyperbolic weight.
-/

set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Gibbs Gibbs.Centered Gibbs.Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (chainK path Both)
open StringsIX.Resonance.Opp.General (mult bounded_sublinear)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ}
  {b z w Δ B K δ : ℝ}

/-! ### Reflection -/

/-- The reflection of the chain exchanges the two orders of a pass. -/
theorem reflect_passR (n : ℕ) (s : ℂ) (i j : ι) : Bond.reflect n (passR H n false s i j) = passR H n true s i j := rfl

theorem reflect_derC (d : ℂ) (n : ℕ) (i j : ι) : Bond.reflect n (derC H d n false i j) = derC H d n true i j := rfl

theorem passR_norm (r : Bool) (n : ℕ) (i j : ι) : ‖passR H n r 0 i j‖ = ‖passR H n false 0 i j‖ := by
  cases r
  · rfl
  · rw [← reflect_passR,Bond.reflect_norm]

theorem derC_norm (d : ℂ) (r : Bool) (n : ℕ) (i j : ι) : ‖derC H d n r i j‖ = ‖derC H d n false i j‖ := by
  cases r
  · rfl
  · rw [← reflect_derC,Bond.reflect_norm]

theorem reflect_both {n : ℕ} {A : Physical n} {C : ℝ} (h : Both (rootAt b w Δ) A C) :
    Both (rootAt b w Δ) (Bond.reflect n A) C :=
  ⟨(StringsIX.Resonance.Opp.reflect_freeNorm b w Δ A).le.trans h.fwd,by
    rw [← StringsIX.Resonance.Opp.reflect_adjoint]
    exact (StringsIX.Resonance.Opp.reflect_freeNorm b w Δ Aᴴ).le.trans h.adj⟩

/-! ### The centred derivative of a pass -/

section Small

private theorem recentre {C : ℝ} (hp : ∀ n i j, ‖passR H n false 0 i j‖ ≤ C) (d : ℝ → ℂ) (hd : ContinuousAt d z)
    (r : Bool) (i j : ι) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 z)) :
    Tendsto (fun n => ‖derC H (d z) n r i j - derC H (d (s n)) n r i j‖ / (n:ℝ)) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => ‖d (s n) - d z‖ * C) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self,norm_zero,zero_mul] using
      (((hd.tendsto.comp hs).sub (tendsto_const_nhds (x:=d z))).norm.mul_const C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_iff₀ hnp]
  simp only [derC,sub_sub_sub_cancel_left,← sub_smul,← mul_sub,norm_smul,norm_mul,Complex.norm_natCast]
  rw [mul_comm _ (n:ℝ),← mul_assoc,passR_norm]
  exact mul_le_mul_of_nonneg_left (hp n _ _) (by positivity)

private theorem weighted_bound {n : ℕ} {C : ℝ} {A : Physical n} (hn : 1 ≤ n)
    (ha : freeNorm (rootAt b w Δ) A ≤ C * Real.sqrt (n+1)) :
    weighted (rootAt b w Δ n) A ≤ (2*C^2) * (n * (1+Real.log n)^0) := by
  have hnt : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha 2
  rw [Real.sq_sqrt (weighted_nonneg _ _),mul_pow,Real.sq_sqrt (by positivity)] at he
  simp only [pow_zero,mul_one]
  exact he.trans (by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hnt)])

/-- The centred derivative of a pass, in both orders, and its adjoint are sublinear in the Gibbs states near the field z. -/
theorem Bulk.small [Nonempty ι] (h : Bulk H e f b z Δ B K δ) (r : Bool) (i j : ι) :
    sublinear b z Δ (fun n => derC H (centreR H e f b z Δ) n r i j) ∧
      sublinear b z Δ (fun n => (derC H (centreR H e f b z Δ) n r i j)ᴴ) := by
  obtain ⟨hd,C,hw⟩ := h.bound
  have hp := h.caps.self_of_nhds.norm
  let d := fun w => centreR H e f b w Δ
  have hr : ∀ᶠ w in 𝓝 z, ∀ n : ℕ, 16 ≤ n → Both (rootAt b w Δ) (derC H (d w) n r i j) (C * Real.sqrt (n+1)) := by
    filter_upwards [hw] with w hw n hn
    cases r
    · exact hw n hn i j
    · exact reflect_both (hw n hn i j)
  constructor
  · intro s hs
    refine ⟨fun n => derC H (d (s n)) n r i j,0,2*C^2,recentre hp d hd r i j s hs,?_⟩
    filter_upwards [hs.eventually hr,eventually_ge_atTop 16] with n hw hn
    exact weighted_bound (by omega) (hw n hn).fwd
  · intro s hs
    refine ⟨fun n => (derC H (d (s n)) n r i j)ᴴ,0,2*C^2,?_,?_⟩
    · change Tendsto (fun n => ‖(derC H (d z) n r i j)ᴴ - (derC H (d (s n)) n r i j)ᴴ‖ / (n:ℝ)) atTop (𝓝 0)
      simpa only [← conjTranspose_sub,Matrix.l2_opNorm_conjTranspose] using recentre hp d hd r i j s hs
    filter_upwards [hs.eventually hr,eventually_ge_atTop 16] with n hw hn
    exact weighted_bound (by omega) (hw n hn).adj

end Small

/-! ### The double row -/

section Ring
variable {T : Type} [Fintype T]

/-- The pass in the reverse order for open chains and the identity for periodic chains. -/
def backR (per : Bool) (H : Letter → ℂ → Matrix ι ι ℂ) (L : ℕ) (s : ℂ) (p : ι × ι) : Physical L :=
  match per with
  | true => 1
  | false => passR H L true s p.1 p.2

/-- The centred derivative of `backR` at s = 0. -/
def backC (per : Bool) (H : Letter → ℂ → Matrix ι ι ℂ) (d : ℂ) (L : ℕ) (p : ι × ι) : Physical L :=
  match per with
  | true => 0
  | false => derC H d L true p.1 p.2

/-- The double row: a sum of products of two passes with coefficients a_t(s). -/
def ringR (per : Bool) (H : Letter → ℂ → Matrix ι ι ℂ) (a : T → ℂ → ℂ) (l r : T → ι × ι) (L : ℕ) (s : ℂ) : Physical L :=
  ∑ t, a t s • (backR per H L s (l t) * passR H L false s (r t).1 (r t).2)

/-- The term t of the centred derivative of `ringR` at s = 0. -/
def insertR (per : Bool) (H : Letter → ℂ → Matrix ι ι ℂ) (a : T → ℂ → ℂ) (l r : T → ι × ι) (d : ℂ) (L : ℕ) (t : T) :
    Physical L :=
  deriv (a t) 0 • (backR per H L 0 (l t) * passR H L false 0 (r t).1 (r t).2) +
  a t 0 • (backC per H d L (l t) * passR H L false 0 (r t).1 (r t).2 +
    backR per H L 0 (l t) * derC H d L false (r t).1 (r t).2)

variable (per : Bool) {a : T → ℂ → ℂ} (l r : T → ι × ι)

theorem passR_diff (hs : Returns.Smooth H) (L : ℕ) (r : Bool) (i j : ι) (x y : Bits L) :
    DifferentiableAt ℂ (fun s => passR H L r s i j x y) 0 :=
  StringsIX.Resonance.Opp.chainK_diff hs (path r x y) i j

theorem backR_diff (hs : Returns.Smooth H) (L : ℕ) (p : ι × ι) (x y : Bits L) :
    DifferentiableAt ℂ (fun s => backR per H L s p x y) 0 := by
  cases per
  · exact passR_diff hs L true p.1 p.2 x y
  · exact differentiableAt_const _

theorem backR_error (d : ℂ) (L : ℕ) (p : ι × ι) : derivM (fun s => backR per H L s p) =
    backC per H d L p + ((mult per - 1) * (L * d)) • backR per H L 0 p := by
  cases per
  · change derR H L true p.1 p.2 =
      derC H d L true p.1 p.2 + (((if false then (1:ℂ) else 2) - 1) * (L * d)) • passR H L true 0 p.1 p.2
    rw [derC]
    simp only [Bool.false_eq_true,ite_false]
    rw [show (2:ℂ) - 1 = 1 by norm_num,one_mul,sub_add_cancel]
  · have h : derivM (fun _ : ℂ => (1 : Physical L)) = 0 := by
      ext x y
      exact deriv_const _ _
    change derivM (fun _ : ℂ => (1 : Physical L)) = 0 + (((if true then (1:ℂ) else 2) - 1) * (L * d)) • (1 : Physical L)
    rw [h]
    simp

theorem ring_term (hs : Returns.Smooth H) (ha : ∀ t, DifferentiableAt ℂ (a t) 0) (L : ℕ) (t : T) (x y : Bits L) :
    HasDerivAt (fun s => (a t s • (backR per H L s (l t) * passR H L false s (r t).1 (r t).2)) x y)
      ((deriv (a t) 0 • (backR per H L 0 (l t) * passR H L false 0 (r t).1 (r t).2) +
        a t 0 • (derivM (fun s => backR per H L s (l t)) * passR H L false 0 (r t).1 (r t).2 +
          backR per H L 0 (l t) * derR H L false (r t).1 (r t).2)) x y) 0 :=
  StringsIX.Resonance.Opp.derivM_smul_mul (fun s => backR per H L s (l t)) (fun s => passR H L false s (r t).1 (r t).2) (ha t)
    (backR_diff per hs L (l t)) (passR_diff hs L false _ _) x y

theorem ring_diff (hs : Returns.Smooth H) (ha : ∀ t, DifferentiableAt ℂ (a t) 0) (L : ℕ) (x y : Bits L) :
    DifferentiableAt ℂ (fun s => ringR per H a l r L s x y) 0 := by
  simp only [ringR,Matrix.sum_apply]
  exact (HasDerivAt.fun_sum (u:=univ) fun t _ => ring_term per l r hs ha L t x y).differentiableAt

/-- The derivative of the double row at s = 0 minus r L d times its value is the sum of the terms `insertR`. -/
theorem ring_error (hs : Returns.Smooth H) (ha : ∀ t, DifferentiableAt ℂ (a t) 0) (d : ℂ) (L : ℕ) :
    derivM (ringR per H a l r L) - (mult per * L * d) • ringR per H a l r L 0 = ∑ t, insertR per H a l r d L t := by
  unfold ringR
  rw [StringsIX.Resonance.Opp.derivM_sum (fun t s => a t s • (backR per H L s (l t) * passR H L false s (r t).1 (r t).2))
    (fun t x y => (ring_term per l r hs ha L t x y).differentiableAt),Finset.smul_sum,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  have h1 : derivM (fun s => a t s • (backR per H L s (l t) * passR H L false s (r t).1 (r t).2)) =
      deriv (a t) 0 • (backR per H L 0 (l t) * passR H L false 0 (r t).1 (r t).2) +
        a t 0 • (derivM (fun s => backR per H L s (l t)) * passR H L false 0 (r t).1 (r t).2 +
          backR per H L 0 (l t) * derR H L false (r t).1 (r t).2) := by
    ext x y
    exact (ring_term per l r hs ha L t x y).deriv
  have h2 : derR H L false (r t).1 (r t).2 =
      derC H d L false (r t).1 (r t).2 + ((L:ℂ)*d) • passR H L false 0 (r t).1 (r t).2 := by rw [derC,sub_add_cancel]
  rw [h1,backR_error per d,h2,insertR]
  generalize backR per H L 0 (l t) = X
  generalize passR H L false 0 (r t).1 (r t).2 = Y
  generalize backC per H d L (l t) = X'
  generalize derC H d L false (r t).1 (r t).2 = Y'
  rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  ext x y
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem backR_norm {C : ℝ} (hp : ∀ n i j, ‖passR H n false 0 i j‖ ≤ C) (L : ℕ) (p : ι × ι) :
    ‖backR per H L 0 p‖ ≤ C + 1 := by
  cases per
  · exact ((passR_norm true L p.1 p.2).le.trans (hp L p.1 p.2)).trans (le_add_of_nonneg_right zero_le_one)
  · have h : 0 ≤ C := (norm_nonneg _).trans (hp L p.1 p.2)
    exact (norm_one (α := Physical L)).le.trans (by linarith)

/-! ### Smallness in the canonical law -/

section Tiny
open Q.Generic
variable {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool} {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ} {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

/-- **The centred derivative of the double row is o(L) in absolute mean** in the canonical Gibbs law on the vectors of every
orthonormal eigenbasis V_L of the Hamiltonian in the sectors N = m_L, m_L/L → ν. -/
theorem ring_tiny [Nonempty ι] (c : StringsIX.Resonance.Model) (h : Bulk H e f b z Δ B K δ) (ha : ∀ t, DifferentiableAt ℂ (a t) 0)
    (hν : 0 < ν) (hν' : ν < 1) (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i, reduced Δ gL gR (φ L) periodic L *ᵥ (liftVector (spinBasis (V L) i)).ofLp =
        (E L i:ℂ) • (liftVector (spinBasis (V L) i)).ofLp) :
    c.tiny V (Boundary.thermal b E) (fun L =>
      derivM (ringR per H a l r L) - (mult per * L * centreR H e f b z Δ) • ringR per H a l r L 0) := by
  simp only [ring_error per l r h.laws.smooth ha]
  refine tiny.total (X := fun t L => insertR per H a l r (centreR H e f b z Δ) L t) fun t => ?_
  have hp := h.caps.self_of_nhds.norm
  have h1 : ∀ n, ‖backR per H n 0 (l t)‖ ≤ B + 1 := fun n => backR_norm per hp n (l t)
  have h2 : ∀ n, ‖passR H n false 0 (r t).1 (r t).2‖ ≤ B := fun n => hp n _ _
  have h3 : ∀ n, ‖backR per H n 0 (l t) * passR H n false 0 (r t).1 (r t).2‖ ≤ (B+1)*B := fun n =>
    (norm_mul_le _ _).trans (mul_le_mul (h1 n) (h2 n) (norm_nonneg _) ((norm_nonneg _).trans (h1 n)))
  have k0 := (bounded_sublinear (b:=b) (z:=z) (Δ:=Δ)
    (A:=fun n => backR per H n 0 (l t) * passR H n false 0 (r t).1 (r t).2) h3).one c hν hν' ht hz he
  have k1 : c.tiny V (Boundary.thermal b E) fun n =>
      backC per H (centreR H e f b z Δ) n (l t) * passR H n false 0 (r t).1 (r t).2 := by
    cases per
    · exact sublinear.right (fun n => derC H (centreR H e f b z Δ) n true (l t).1 (l t).2)
        (fun n => passR H n false 0 (r t).1 (r t).2) (h.small true _ _).2 h2 c hν hν' ht hz he
    · refine (bounded_sublinear (b:=b) (z:=z) (Δ:=Δ) (B:=0) fun n => ?_).one c hν hν' ht hz he
      change ‖(0 : Physical n) * _‖ ≤ 0
      rw [zero_mul,norm_zero]
  have k2 := ((h.small false (r t).1 (r t).2).1.multiply (X:=fun n => backR per H n 0 (l t)) h1).one c hν hν' ht hz he
  exact (k0.scale (deriv (a t) 0)).plus ((k1.plus k2).scale (a t 0))

end Tiny

/-! ### Norms -/

/-- A bound of the derivative of the double row per site, for a pass bounded by C, a derivative of one local matrix bounded by D
and coefficients bounded by W. -/
def ringCost (T : Type) [Fintype T] (C D W : ℝ) : ℝ :=
  (Fintype.card T : ℝ) * (W * ((C+1)*C) + W * ((C*D*C + C)*C + (C+1)*(C*D*C + C)))

theorem ring_norm {C D W : ℝ} (hs : Returns.Smooth H) (ha : ∀ t, DifferentiableAt ℂ (a t) 0)
    (hp : ∀ n i j, ‖passR H n false 0 i j‖ ≤ C) (hC : 0 ≤ C) (hD : ∑ i, ∑ j, ‖derC H 0 1 false i j‖ ≤ D)
    (hW : ∀ t, ‖a t 0‖ + ‖deriv (a t) 0‖ ≤ W) {L : ℕ} (hL : 1 ≤ L) :
    ‖derivM (ringR per H a l r L)‖ ≤ ringCost T C D W * L := by
  have hD0 : 0 ≤ D := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _).trans hD
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h0 := ring_error per l r hs ha 0 L
  rw [mul_zero,zero_smul,sub_zero] at h0
  have h1 (i j : ι) : ‖derC H 0 L false i j‖ ≤ (C*D*C + C) * L := by
    have h := der_norm hs hC hp L 0 i j
    rw [norm_zero,add_zero,mul_one] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h2 : siteCost H false C ≤ C*D*C := by
      unfold siteCost
      have h3 : ∑ a, ∑ b, ‖derC H 0 1 false b a‖ ≤ D := (Finset.sum_comm).le.trans hD
      gcongr
    linarith
  have h2 (p : ι × ι) : ‖backC per H 0 L p‖ ≤ (C*D*C + C) * L := by
    cases per
    · exact (derC_norm 0 true L p.1 p.2).le.trans (h1 p.1 p.2)
    · change ‖(0 : Physical L)‖ ≤ _
      rw [norm_zero]
      positivity
  have h3 (t : T) : ‖insertR per H a l r 0 L t‖ ≤ (W * ((C+1)*C) + W * ((C*D*C + C)*C + (C+1)*(C*D*C + C))) * L := by
    have hw0 : ‖a t 0‖ ≤ W := (le_add_of_nonneg_right (norm_nonneg _)).trans (hW t)
    have hw1 : ‖deriv (a t) 0‖ ≤ W := (le_add_of_nonneg_left (norm_nonneg _)).trans (hW t)
    have hW0 : 0 ≤ W := (norm_nonneg _).trans hw0
    have e1 := backR_norm per hp L (l t)
    have e2 := hp L (r t).1 (r t).2
    have e3 := h2 (l t)
    have e4 := h1 (r t).1 (r t).2
    have k1 : ‖backR per H L 0 (l t) * passR H L false 0 (r t).1 (r t).2‖ ≤ (C+1)*C :=
      (norm_mul_le _ _).trans (mul_le_mul e1 e2 (norm_nonneg _) (by linarith))
    have k2 : ‖backC per H 0 L (l t) * passR H L false 0 (r t).1 (r t).2‖ ≤ (C*D*C + C) * L * C :=
      (norm_mul_le _ _).trans (mul_le_mul e3 e2 (norm_nonneg _) (by positivity))
    have k3 : ‖backR per H L 0 (l t) * derC H 0 L false (r t).1 (r t).2‖ ≤ (C+1) * ((C*D*C + C) * L) :=
      (norm_mul_le _ _).trans (mul_le_mul e1 e4 (norm_nonneg _) (by linarith))
    unfold insertR
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · refine (norm_smul_le _ _).trans ((mul_le_mul hw1 k1 (norm_nonneg _) hW0).trans ?_)
      exact le_mul_of_one_le_right (by positivity) hL'
    · refine (norm_smul_le _ _).trans ((mul_le_mul hw0 ((norm_add_le _ _).trans (add_le_add k2 k3)) (norm_nonneg _) hW0).trans
        (le_of_eq ?_))
      ring
  rw [h0]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun t _ => h3 t).trans (le_of_eq ?_))
  rw [sum_const,card_univ,nsmul_eq_mul,ringCost]
  ring

end Ring

#print axioms Bulk.small
#print axioms ring_error
#print axioms ring_tiny
#print axioms ring_norm
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end
