import Bridge.Est
import StringsIX.PerResult
import StringsIX.RatResult
import StringsIX.SinResult
import StringsIX.LinResult

/-!
Interface with StringsIX at Δ ≥ 1: the fused eigenvalues, the strips and Lemma 2.1.

For Δ > 1 the weight is 𝗌 = sin with η = it, t = arcosh Δ, for Δ = 1 it is 𝗌(u) = u with η = i.  The functions F_ij of
02_spectrum.tex, 300-301, for these weights are `Inv.fusedT … sin cos t` and `Inv.fusedT … id 1 1`.  StringsIX has them in four
forms, with the matrix level M + 1 = D - 1.

* `Twisted.Trig` (Δ > 1, periodic), `Twisted.Linear` (Δ = 1, periodic) and `RatEnds` (Δ = 1, open): the weight 𝗌 at the spectral
  argument v = w/2.
* `SineEnds` (Δ > 1, open): the weight sinh with η = t at v = w/(2i), for the eigenvalue i^{-2L}τ(iv).  Here the edge factors and
  the fused eigenvalues are those of the sine weight divided by i^{2L+1}, and p_D is the same.

At w = ζ - Dη these are the functions `factorSin`, `denSin`, `prodSin` and `factorRat`, `denRat`, `prodRat` of ζ.  The strip
|Im ζ| < t without the lines sin Re ζ = 0 (Re ζ = 0 at Δ = 1) lies in the domain of Proposition 3.2 in StringsIX.  The last part
has the transfer matrices of one sector with the weight 𝗌(u) = z⁻¹ sinh zu, z ∈ {1, i, 0}, and Lemma 2.1 for each joint
eigenvector.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge
open Inversion.Reorder.Fusion (SineEnds RatEnds)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff)

/-! ### The recursion -/

/-- A common factor K of τ, a, d cancels in the recursion of 02_spectrum.tex, 300-301, and a common factor C of the edge factors
is a factor of the fused eigenvalues. -/
theorem value_scale {h h' τ τ' a a' d d' : ℕ → ℂ} {C K : ℂ} (hK : K ≠ 0) (e1 : ∀ j, h j = C * h' j) (e2 : ∀ j, τ j = K * τ' j)
    (e3 : ∀ j, a j = K * a' j) (e4 : ∀ j, d j = K * d' j) (i m : ℕ) :
    Inversion.Reorder.Fusion.value h τ a d i m = C * Inversion.Reorder.Fusion.value h' τ' a' d' i m := by
  induction m using Nat.twoStepInduction with
  | zero => rw [Inversion.Reorder.Fusion.value_zero, Inversion.Reorder.Fusion.value_zero, mul_zero]
  | one => rw [Inversion.Reorder.Fusion.value_one, Inversion.Reorder.Fusion.value_one, e1]
  | more m ih ih' =>
    rw [Inversion.Reorder.Fusion.value_step, Inversion.Reorder.Fusion.value_step, ih, ih', e2, e3, e4]
    rw [show K * τ' (i+m) * (C * Inversion.Reorder.Fusion.value h' τ' a' d' i (m+1)) -
        K * a' (i+m) * (C * Inversion.Reorder.Fusion.value h' τ' a' d' i m) =
        K * (C * (τ' (i+m) * Inversion.Reorder.Fusion.value h' τ' a' d' i (m+1) -
          a' (i+m) * Inversion.Reorder.Fusion.value h' τ' a' d' i m)) by ring, mul_div_mul_left _ _ hK, mul_div_assoc]

/-! ### Periodic chains -/

section Per
variable (t b : ℝ) (L : ℕ) (v : ℂ)

theorem edge_per_sin (j : ℕ) : Inversion.Reorder.Fusion.Twisted.Trig.edge t b L v j =
    Lim.hPer Complex.sin (t * Complex.I) (Q.twist b) L j (2*v) := by
  change (Q.twist b ^ j)⁻¹ * Complex.sin ((Inversion.Reorder.Fusion.Twisted.grid t).u v j) ^ L = _
  rw [u_eq]; rfl

/-- Periodic chains, Δ > 1: the fused eigenvalues of StringsIX at v are F_{i,i+m} at w = 2v. -/
theorem spec_per_sin (τ : ℂ → ℂ) (i m : ℕ) : Inversion.Reorder.Fusion.Twisted.Trig.spec t b L τ v i m =
    Inv.fusedT (.per (Q.twist b) (twist_ne b)) Complex.sin Complex.cos t L τ i (i+m) (2*v) := by
  unfold Inv.fusedT
  rw [Nat.add_sub_cancel_left, ← (value_eq _ _ _ _ i m).1]
  refine value_congr (fun j => edge_per_sin t b L v j) (fun j => congrArg τ (u_eq v _ j)) (fun j => ?_) (fun j => ?_) i m
  · change Complex.sin ((Inversion.Reorder.Fusion.Twisted.grid t).u v (j+1)) ^ L = Complex.sin (_ + _) ^ L
    rw [u_eq]
    congr 2
    change _ + ((j+1 : ℕ) : ℂ) * (t * Complex.I) = _
    push_cast; ring
  · change Q.twist b * Complex.sin ((Inversion.Reorder.Fusion.Twisted.grid t).u v j) ^ L = Q.twist b * Complex.sin _ ^ L
    rw [u_eq]; rfl

theorem edge_per_id (j : ℕ) : Inversion.Reorder.Fusion.Twisted.Linear.edge b L v j =
    Lim.hPer id ((1:ℝ) * Complex.I) (Q.twist b) L j (2*v) := by
  change (Q.twist b ^ j)⁻¹ * ((Inversion.Reorder.Fusion.Twisted.grid 1).u v j) ^ L = _
  rw [u_eq]; rfl

/-- Periodic chains, Δ = 1: the fused eigenvalues of StringsIX at v are F_{i,i+m} at w = 2v. -/
theorem spec_per_id (τ : ℂ → ℂ) (i m : ℕ) : Inversion.Reorder.Fusion.Twisted.Linear.spec b L τ v i m =
    Inv.fusedT (.per (Q.twist b) (twist_ne b)) id (fun _ => 1) 1 L τ i (i+m) (2*v) := by
  unfold Inv.fusedT
  rw [Nat.add_sub_cancel_left, ← (value_eq _ _ _ _ i m).1]
  refine value_congr (fun j => edge_per_id b L v j) (fun j => congrArg τ (u_eq v _ j)) (fun j => ?_) (fun j => ?_) i m
  · change ((Inversion.Reorder.Fusion.Twisted.grid 1).u v (j+1)) ^ L = (_ + _) ^ L
    rw [u_eq]
    congr 1
    change _ + ((j+1 : ℕ) : ℂ) * (((1:ℝ):ℂ) * Complex.I) = _
    push_cast; ring
  · change Q.twist b * ((Inversion.Reorder.Fusion.Twisted.grid 1).u v j) ^ L = Q.twist b * _ ^ L
    rw [u_eq]; rfl
end Per

/-! ### Open chains -/

section Open
variable (s c : ℂ → ℂ) (η : ℂ) (b g : ℝ) (L : ℕ) {w : ℂ} {u : ℕ → ℂ}

theorem open_edge (hu : ∀ j : ℕ, u j = w/2 + j*η) (j : ℕ) :
    (∏ k ∈ Finset.range j, Q.ends s c η b g (u k) / Q.ends s c η b g (-u k)) * s (2*u j) / Q.ends s c η b g (-u j) *
      s (u j) ^ (2*L) = Lim.hOpen s c η b g L j w := by
  change (∏ k ∈ Finset.range j, Lim.BEnd s c η b g (u k) / Lim.BEnd s c η b g (-u k)) * s (2*u j) / Lim.BEnd s c η b g (-u j) *
      s (u j) ^ (2*L) = _
  unfold Lim.hOpen Lim.rEnd
  simp only [hu]
  ring

theorem open_upper (hu : ∀ j : ℕ, u j = w/2 + j*η) (j : ℕ) :
    s (2*u (j+1)) * Q.ends s c η b g (u j) * s (u (j+1)) ^ (2*L) / s (2*u j + η) =
      (Lim.Ends.op b g).a s c η L (w/2 + j*η) := by
  have h : u (j+1) = w/2 + j*η + η := by rw [hu]; push_cast; ring
  rw [h, hu j, mul_add 2 (w/2 + j*η)]
  rfl

theorem open_lower (hu : ∀ j : ℕ, u j = w/2 + j*η) (j : ℕ) :
    s (2*u j) * Q.ends s c η b g (-u (j+1)) * s (u j) ^ (2*L) / s (2*u j + η) =
      (Lim.Ends.op b g).d s c η L (w/2 + j*η) := by
  have h : -u (j+1) = -(w/2 + j*η) - η := by rw [hu]; push_cast; ring
  rw [h, hu j]
  rfl
end Open

section OpenId
variable (b g : ℝ) (L : ℕ) (v : ℂ)
open Q.Generic.ABA

theorem u_rat (j : ℕ) : (RatEnds.mk b g).u v j = 2*v/2 + j*((1:ℝ) * Complex.I) := by
  change v + j*Complex.I = _
  push_cast; ring

theorem ends_rat : (RatEnds.mk b g).BZ 0 = Q.ends id (fun _ => 1) ((1:ℝ) * Complex.I) b g := by
  unfold RatEnds.BZ
  rw [Limit.s_zero, Limit.c_zero, Complex.ofReal_one, one_mul]

theorem edge_op_id (j : ℕ) : (RatEnds.mk b g).edge L v j =
    Lim.hOpen id (fun _ => 1) ((1:ℝ) * Complex.I) b g L j (2*v) := by
  rw [← open_edge id (fun _ => 1) _ b g L (u_rat b g v) j]
  unfold RatEnds.edge RatEnds.edgeZ RatEnds.coeffZ RatEnds.rZ
  rw [ends_rat, Limit.s_zero]

/-- Open chains, Δ = 1: the fused eigenvalues of StringsIX at v are F_{i,i+m} at w = 2v. -/
theorem spec_op_id (τ : ℂ → ℂ) (i m : ℕ) : (RatEnds.mk b g).spec L τ v i m =
    Inv.fusedT (.op b g) id (fun _ => 1) 1 L τ i (i+m) (2*v) := by
  have e1 : ((1:ℝ):ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  unfold Inv.fusedT
  rw [Nat.add_sub_cancel_left, ← (value_eq _ _ _ _ i m).1]
  refine value_congr (fun j => edge_op_id b g L v j) (fun j => congrArg τ (u_rat b g v j)) (fun j => ?_) (fun j => ?_) i m
  · rw [← open_upper id (fun _ => 1) _ b g L (u_rat b g v) j]
    unfold RatEnds.upper RatEnds.upperZ
    rw [ends_rat, Limit.s_zero, e1]
  · rw [← open_lower id (fun _ => 1) _ b g L (u_rat b g v) j]
    unfold RatEnds.lower RatEnds.lowerZ
    rw [ends_rat, Limit.s_zero, e1]
end OpenId

section OpenSin
variable (t b g : ℝ) (L : ℕ) (v : ℂ)

theorem u_sin (j : ℕ) : (SineEnds.mk t b g).u v j * Complex.I = 2*v*Complex.I/2 + j*(t * Complex.I) := by
  change (v + j*(t:ℂ)) * Complex.I = _
  ring

theorem ends_sin (x : ℂ) : Q.ends Complex.sin Complex.cos (t * Complex.I) b g (x * Complex.I) = (SineEnds.mk t b g).B x := by
  rw [mul_comm (t:ℂ)]
  exact (SineEnds.mk t b g).ends_mul_I x

/-- sin ix = i sinh x: the open edge factors for the sine weight at w = 2iv are i^{2L+1} times those of `SineEnds` at v. -/
theorem edge_op_sin (j : ℕ) : Lim.hOpen Complex.sin Complex.cos (t * Complex.I) b g L j (2*v*Complex.I) =
    Complex.I ^ (2*L+1) * (SineEnds.mk t b g).edge L v j := by
  rw [← open_edge Complex.sin Complex.cos _ b g L (u_sin t b g v) j]
  unfold SineEnds.edge SineEnds.coeff SineEnds.r
  simp only [← neg_mul, ends_sin, ← mul_assoc, Complex.sin_mul_I, mul_pow]
  ring

theorem rot_quot (A B C D E : ℂ) : A * Complex.I * B * (C * D) / (E * Complex.I) = D * (A * B * C / E) := by
  rw [show A * Complex.I * B * (C * D) = (D * (A * B * C)) * Complex.I by ring, mul_div_mul_right _ _ Complex.I_ne_zero,
    mul_div_assoc]

theorem upper_sin (x y : ℂ) : Complex.sin (2*(y*Complex.I)) * Q.ends Complex.sin Complex.cos (t * Complex.I) b g (x * Complex.I) *
      Complex.sin (y*Complex.I) ^ (2*L) / Complex.sin (2*(x*Complex.I) + t*Complex.I) =
    Complex.I ^ (2*L) * (Complex.sinh (2*y) * (SineEnds.mk t b g).B x * Complex.sinh y ^ (2*L) / Complex.sinh (2*x + t)) := by
  rw [show 2*(x*Complex.I) + t*Complex.I = (2*x + t)*Complex.I by ring, ← mul_assoc 2 y Complex.I, ends_sin, Complex.sin_mul_I,
    Complex.sin_mul_I, Complex.sin_mul_I, mul_pow]
  exact rot_quot _ _ _ _ _

theorem lower_sin (x y : ℂ) : Complex.sin (2*(x*Complex.I)) *
      Q.ends Complex.sin Complex.cos (t * Complex.I) b g (-(y * Complex.I)) *
      Complex.sin (x*Complex.I) ^ (2*L) / Complex.sin (2*(x*Complex.I) + t*Complex.I) =
    Complex.I ^ (2*L) * (Complex.sinh (2*x) * (SineEnds.mk t b g).B (-y) * Complex.sinh x ^ (2*L) / Complex.sinh (2*x + t)) := by
  rw [show 2*(x*Complex.I) + t*Complex.I = (2*x + t)*Complex.I by ring, ← mul_assoc 2 x Complex.I, ← neg_mul, ends_sin,
    Complex.sin_mul_I, Complex.sin_mul_I, Complex.sin_mul_I, mul_pow]
  exact rot_quot _ _ _ _ _

/-- Open chains, Δ > 1: the fused eigenvalues of StringsIX at v, for the eigenvalue i^{-2L}τ(iv), are those for the sine weight,
F_{i,i+m} at w = 2iv, divided by i^{2L+1}. -/
theorem spec_op_sin (τ : ℂ → ℂ) (i m : ℕ) : Inv.fusedT (.op b g) Complex.sin Complex.cos t L τ i (i+m) (2*v*Complex.I) =
    Complex.I ^ (2*L+1) * (SineEnds.mk t b g).spec L (SineEnds.rescale L τ) v i m := by
  have h0 : Complex.I ^ (2*L) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  unfold Inv.fusedT
  rw [Nat.add_sub_cancel_left, ← (value_eq _ _ _ _ i m).1]
  refine value_scale (K := Complex.I ^ (2*L)) h0 (fun j => edge_op_sin t b g L v j) (fun j => ?_) (fun j => ?_) (fun j => ?_) i m
  · rw [← u_sin t b g v j]
    change _ = Complex.I ^ (2*L) * ((Complex.I ^ (2*L))⁻¹ * τ (_ * Complex.I))
    rw [mul_inv_cancel_left₀ h0]
  · rw [← open_upper Complex.sin Complex.cos _ b g L (u_sin t b g v) j]
    exact upper_sin t b g L _ _
  · rw [← open_lower Complex.sin Complex.cos _ b g L (u_sin t b g v) j]
    exact lower_sin t b g L _ _
end OpenSin

/-! ### The functions of ζ on the strip -/

/-- A function of w = ζ - Dη and its derivative, from its values as a function of ζ. -/
theorem deriv_shift {t φ : ℝ} {D : ℕ} {F G : ℂ → ℂ} {C : ℂ} (h : ∀ ζ, F (Inv.shiftD t φ D ζ) = C * G ζ) (ζ : ℂ) :
    deriv F (Inv.shiftD t φ D ζ) = C * deriv G ζ := by
  have h1 : (fun ζ => F (ζ + ((φ - D * t : ℝ) : ℂ) * Complex.I)) = fun ζ => C * G ζ := funext h
  have h2 := congrFun (congrArg deriv h1) ζ
  rw [deriv_comp_add_const, deriv_const_mul_field] at h2
  exact h2

/-- p_D and the quotient of (3.14) at w = ζ - Dη, from the factors as functions of ζ; a common factor C ≠ 0 of F_{0D}, F_{1,D+1}
and C² of h_0h_D cancels. -/
theorem quot_wron_shift {t φ : ℝ} {D : ℕ} {A B H A' B' H' : ℂ → ℂ} {C : ℂ} (hC : C ≠ 0)
    (hA : ∀ ζ, A (Inv.shiftD t φ D ζ) = C * A' ζ) (hB : ∀ ζ, B (Inv.shiftD t φ D ζ) = C * B' ζ)
    (hH : ∀ ζ, H (Inv.shiftD t φ D ζ) = C ^ 2 * H' ζ) (ζ : ℂ) :
    Inv.quot H A B (Inv.shiftD t φ D ζ) = A' ζ * B' ζ / H' ζ ∧
      ∀ s : ℝ, Inv.wron H A B (Inv.shiftD t φ D ζ) / (2 * (s:ℂ)) = StringsIX.SplitIX.difference s A' B' H' ζ := by
  have h2 : C ^ 2 ≠ 0 := pow_ne_zero _ hC
  refine ⟨?_, fun s => ?_⟩
  · unfold Inv.quot
    rw [hA, hB, hH, show C * A' ζ * (C * B' ζ) = C ^ 2 * (A' ζ * B' ζ) by ring, mul_div_mul_left _ _ h2]
  · unfold Inv.wron StringsIX.SplitIX.difference
    rw [hA, hB, hH, deriv_shift hA, deriv_shift hB,
      show C * A' ζ * (C * deriv B' ζ) - C * deriv A' ζ * (C * B' ζ) = C ^ 2 * (A' ζ * deriv B' ζ - deriv A' ζ * B' ζ) by ring,
      mul_div_mul_left _ _ h2]

theorem two_start_zero (M : ℕ) (t : ℝ) (ζ : ℂ) : 2 * Inversion.Reorder.Fusion.Twisted.start M t ζ = Inv.shiftD t 0 (M+2) ζ := by
  have h1 : Step61.Site.Fusion.Spin.MetricForm.Line.anisotropy t = t * Complex.I := rfl
  unfold Inversion.Reorder.Fusion.Twisted.start Inv.shiftD
  rw [h1]
  push_cast
  ring

theorem two_start_lin (M : ℕ) (ζ : ℂ) : 2 * Inversion.Reorder.Fusion.Twisted.Linear.start M ζ = Inv.shiftD 1 0 (M+2) ζ := by
  unfold Inversion.Reorder.Fusion.Twisted.Linear.start Inv.shiftD
  push_cast
  ring

theorem two_start_sin (t b g : ℝ) (M : ℕ) (ζ : ℂ) :
    2 * (SineEnds.mk t b g).start M ζ * Complex.I = Inv.shiftD t 0 (M+2) ζ := by
  unfold SineEnds.start Inv.shiftD
  have h : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination (-ζ) * h

section Strip
variable (per : Bool) (M L : ℕ) (t b g : ℝ) (τ : ℂ → ℂ)

/-- The factor of F_ij in `spec_op_sin`: 1 for periodic and i^{2L+1} for open chains. -/
def unitSin (per : Bool) (L : ℕ) : ℂ :=
  match per with
  | true => 1
  | false => Complex.I ^ (2*L+1)

theorem unitSin_ne : unitSin per L ≠ 0 := by
  cases per
  · exact pow_ne_zero _ Complex.I_ne_zero
  · exact one_ne_zero

/-- Δ > 1: the fused eigenvalue F_{i,i+D} of StringsIX, D = M + 2, at w = ζ - Dη as a function of ζ. -/
def factorSin (i : ℕ) (ζ : ℂ) : ℂ :=
  match per with
  | true => Inversion.Reorder.Fusion.Twisted.Trig.spec t b L τ (Inversion.Reorder.Fusion.Twisted.start M t ζ) i (M+2)
  | false => (SineEnds.mk t b g).spec L (SineEnds.rescale L τ) ((SineEnds.mk t b g).start M ζ) i (M+2)

/-- Δ > 1: the product h_0h_D of StringsIX at w = ζ - Dη. -/
def denSin (ζ : ℂ) : ℂ :=
  match per with
  | true => Inversion.Reorder.Fusion.Twisted.Trig.edge t b L (Inversion.Reorder.Fusion.Twisted.start M t ζ) 0 *
      Inversion.Reorder.Fusion.Twisted.Trig.edge t b L (Inversion.Reorder.Fusion.Twisted.start M t ζ) (M+2)
  | false => (SineEnds.mk t b g).edge L ((SineEnds.mk t b g).start M ζ) 0 *
      (SineEnds.mk t b g).edge L ((SineEnds.mk t b g).start M ζ) (M+2)

/-- Δ > 1: the function p_D of Proposition 3.2 of StringsIX. -/
def prodSin (ζ : ℂ) : ℂ :=
  match per with
  | true => Inversion.Reorder.Fusion.Twisted.Trig.P t b L (M+2) τ (Inversion.Reorder.Fusion.Twisted.start M t ζ)
  | false => (SineEnds.mk t b g).P L (M+2) (SineEnds.rescale L τ) ((SineEnds.mk t b g).start M ζ)

theorem prodSin_quot (ζ : ℂ) : prodSin per M L t b g τ ζ =
    factorSin per M L t b g τ 0 ζ * factorSin per M L t b g τ 1 ζ / denSin per M L t b g ζ := by
  cases per <;> rfl

/-- Δ = 1: the fused eigenvalue F_{i,i+D} of StringsIX, D = M + 2, at w = ζ - iD as a function of ζ. -/
def factorRat (i : ℕ) (ζ : ℂ) : ℂ :=
  match per with
  | true => Inversion.Reorder.Fusion.Twisted.Linear.spec b L τ (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ) i (M+2)
  | false => (RatEnds.mk b g).spec L τ (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ) i (M+2)

/-- Δ = 1: the product h_0h_D of StringsIX at w = ζ - iD. -/
def denRat (ζ : ℂ) : ℂ :=
  match per with
  | true => Inversion.Reorder.Fusion.Twisted.Linear.edge b L (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ) 0 *
      Inversion.Reorder.Fusion.Twisted.Linear.edge b L (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ) (M+2)
  | false => (RatEnds.mk b g).edge L (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ) 0 *
      (RatEnds.mk b g).edge L (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ) (M+2)

/-- Δ = 1: the function p_D of Proposition 3.2 of StringsIX. -/
def prodRat (ζ : ℂ) : ℂ :=
  match per with
  | true => Inversion.Reorder.Fusion.Twisted.Linear.P b L (M+2) τ (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ)
  | false => (RatEnds.mk b g).P L (M+2) τ (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ)

theorem prodRat_quot (ζ : ℂ) : prodRat per M L b g τ ζ =
    factorRat per M L b g τ 0 ζ * factorRat per M L b g τ 1 ζ / denRat per M L b g ζ := by
  cases per <;> rfl

theorem fused_sin (i : ℕ) (ζ : ℂ) :
    Inv.fusedT (ends per b g) Complex.sin Complex.cos t L τ i (i + (M+2)) (Inv.shiftD t 0 (M+2) ζ) =
      unitSin per L * factorSin per M L t b g τ i ζ := by
  cases per
  · rw [← two_start_sin t b g]
    exact spec_op_sin t b g L _ τ i (M+2)
  · rw [← two_start_zero]
    exact (spec_per_sin t b L _ τ i (M+2)).symm.trans (one_mul _).symm

theorem edges_sin (ζ : ℂ) : (ends per b g).h Complex.sin Complex.cos (t * Complex.I) L 0 (Inv.shiftD t 0 (M+2) ζ) *
    (ends per b g).h Complex.sin Complex.cos (t * Complex.I) L (M+2) (Inv.shiftD t 0 (M+2) ζ) =
      unitSin per L ^ 2 * denSin per M L t b g ζ := by
  cases per
  · rw [← two_start_sin t b g]
    change Lim.hOpen Complex.sin Complex.cos (t * Complex.I) b g L 0 _ * Lim.hOpen Complex.sin Complex.cos (t * Complex.I) b g L
      (M+2) _ = (Complex.I ^ (2*L+1)) ^ 2 * ((SineEnds.mk t b g).edge L _ 0 * (SineEnds.mk t b g).edge L _ (M+2))
    rw [edge_op_sin, edge_op_sin]
    ring
  · rw [← two_start_zero]
    change Lim.hPer Complex.sin (t * Complex.I) (Q.twist b) L 0 _ * Lim.hPer Complex.sin (t * Complex.I) (Q.twist b) L (M+2) _ =
      1 ^ 2 * (Inversion.Reorder.Fusion.Twisted.Trig.edge t b L _ 0 * Inversion.Reorder.Fusion.Twisted.Trig.edge t b L _ (M+2))
    rw [edge_per_sin, edge_per_sin, one_pow, one_mul]

theorem fused_rat (i : ℕ) (ζ : ℂ) :
    Inv.fusedT (ends per b g) id (fun _ => 1) 1 L τ i (i + (M+2)) (Inv.shiftD 1 0 (M+2) ζ) = factorRat per M L b g τ i ζ := by
  rw [← two_start_lin]
  cases per
  · exact (spec_op_id b g L _ τ i (M+2)).symm
  · exact (spec_per_id b L _ τ i (M+2)).symm

theorem edges_rat (ζ : ℂ) : (ends per b g).h id (fun _ => 1) Complex.I L 0 (Inv.shiftD 1 0 (M+2) ζ) *
    (ends per b g).h id (fun _ => 1) Complex.I L (M+2) (Inv.shiftD 1 0 (M+2) ζ) = denRat per M L b g ζ := by
  have e1 : ((1:ℝ):ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  rw [← two_start_lin]
  cases per
  · change Lim.hOpen id (fun _ => 1) Complex.I b g L 0 _ * Lim.hOpen id (fun _ => 1) Complex.I b g L (M+2) _ =
      (RatEnds.mk b g).edge L _ 0 * (RatEnds.mk b g).edge L _ (M+2)
    rw [edge_op_id, edge_op_id, e1]
  · change Lim.hPer id Complex.I (Q.twist b) L 0 _ * Lim.hPer id Complex.I (Q.twist b) L (M+2) _ =
      Inversion.Reorder.Fusion.Twisted.Linear.edge b L _ 0 * Inversion.Reorder.Fusion.Twisted.Linear.edge b L _ (M+2)
    rw [edge_per_id, edge_per_id, e1]

/-- **Δ > 1, both kinds of ends: p_D(ζ - Dη) of `Inv.EstP` is the function of Proposition 3.2 of StringsIX**, and the quotient of
(3.14) is the difference of its factors. -/
theorem quot_wron_sin (ζ : ℂ) :
    Inv.quot (fun w => (ends per b g).h Complex.sin Complex.cos (t * Complex.I) L 0 w *
        (ends per b g).h Complex.sin Complex.cos (t * Complex.I) L (M+2) w)
      (Inv.fusedT (ends per b g) Complex.sin Complex.cos t L τ 0 (M+2))
      (Inv.fusedT (ends per b g) Complex.sin Complex.cos t L τ 1 (M+2+1)) (Inv.shiftD t 0 (M+2) ζ) = prodSin per M L t b g τ ζ ∧
    ∀ s : ℝ, Inv.wron (fun w => (ends per b g).h Complex.sin Complex.cos (t * Complex.I) L 0 w *
        (ends per b g).h Complex.sin Complex.cos (t * Complex.I) L (M+2) w)
      (Inv.fusedT (ends per b g) Complex.sin Complex.cos t L τ 0 (M+2))
      (Inv.fusedT (ends per b g) Complex.sin Complex.cos t L τ 1 (M+2+1)) (Inv.shiftD t 0 (M+2) ζ) / (2 * (s:ℂ)) =
      StringsIX.SplitIX.difference s (factorSin per M L t b g τ 0) (factorSin per M L t b g τ 1) (denSin per M L t b g) ζ := by
  have h0 : ∀ ζ, _ = _ := fused_sin per M L t b g τ 0
  have h1 : ∀ ζ, _ = _ := fused_sin per M L t b g τ 1
  rw [zero_add] at h0
  rw [add_comm 1 (M+2)] at h1
  rw [prodSin_quot]
  exact quot_wron_shift (unitSin_ne per L) h0 h1 (edges_sin per M L t b g) ζ

/-- **Δ = 1, both kinds of ends: p_D(ζ - iD) of `Inv.EstP` is the function of Proposition 3.2 of StringsIX**, and the quotient of
(3.14) is the difference of its factors. -/
theorem quot_wron_rat (ζ : ℂ) :
    Inv.quot (fun w => (ends per b g).h id (fun _ => 1) Complex.I L 0 w *
        (ends per b g).h id (fun _ => 1) Complex.I L (M+2) w)
      (Inv.fusedT (ends per b g) id (fun _ => 1) 1 L τ 0 (M+2))
      (Inv.fusedT (ends per b g) id (fun _ => 1) 1 L τ 1 (M+2+1)) (Inv.shiftD 1 0 (M+2) ζ) = prodRat per M L b g τ ζ ∧
    ∀ s : ℝ, Inv.wron (fun w => (ends per b g).h id (fun _ => 1) Complex.I L 0 w *
        (ends per b g).h id (fun _ => 1) Complex.I L (M+2) w)
      (Inv.fusedT (ends per b g) id (fun _ => 1) 1 L τ 0 (M+2))
      (Inv.fusedT (ends per b g) id (fun _ => 1) 1 L τ 1 (M+2+1)) (Inv.shiftD 1 0 (M+2) ζ) / (2 * (s:ℂ)) =
      StringsIX.SplitIX.difference s (factorRat per M L b g τ 0) (factorRat per M L b g τ 1) (denRat per M L b g) ζ := by
  have h0 : ∀ ζ, _ = _ := fused_rat per M L b g τ 0
  have h1 : ∀ ζ, _ = _ := fused_rat per M L b g τ 1
  rw [zero_add] at h0
  rw [add_comm 1 (M+2)] at h1
  rw [prodRat_quot]
  exact quot_wron_shift one_ne_zero (fun ζ => (h0 ζ).trans (one_mul _).symm) (fun ζ => (h1 ζ).trans (one_mul _).symm)
    (fun ζ => (edges_rat per M L b g ζ).trans (by rw [one_pow, one_mul])) ζ
end Strip

/-! ### The strips -/

theorem domain_sin (t : ℝ) (b g : ℝ) : Inv.offLines t {x | Real.sin x = 0} = (SineEnds.mk t b g).domain := by
  ext ζ
  change (|ζ.im| < t ∧ ¬ Real.sin ζ.re = 0) ↔ (Real.sin ζ.re ≠ 0 ∧ |ζ.im| < t)
  exact and_comm

/-- In periodic chains StringsIX excludes only the lines Re ζ ∈ 2πℤ. -/
theorem domain_trig (t : ℝ) : Inv.offLines t {x | Real.sin x = 0} ⊆ Inversion.Reorder.Fusion.Twisted.Trig.domain t := by
  intro ζ hζ
  refine ⟨fun h => hζ.2 ?_, hζ.1⟩
  change Real.sin ζ.re = 0
  rw [show ζ.re = 2 * (ζ.re/2) by ring, Real.sin_two_mul, h]
  ring

theorem domain_rat : Inv.offLines 1 {0} = Inversion.Reorder.Fusion.Twisted.Linear.domain := by
  ext ζ
  change (|ζ.im| < 1 ∧ ¬ ζ.re = 0) ↔ (ζ.re ≠ 0 ∧ |ζ.im| < 1)
  exact and_comm

/-! ### Transfer matrices and Lemma 2.1 -/

section Transfer
open Q.Generic Q.Generic.ABA Gibbs Gibbs.Bond

/-- The transfer matrix at u of the sector N of a chain of L sites, for the weight 𝗌(u) = z⁻¹ sinh zu (z = 1: sinh, z = i: sin,
z = 0: 𝗌(u) = u) and η = it: periodic with the twist e^{-ib}, or open with the ratios b, g of the end fields. -/
def transferZ (per : Bool) (L N : ℕ) (z : ℂ) (t b g : ℝ) : ℂ → Matrix (Sector L N) (Sector L N) ℂ :=
  match per with
  | true => Limit.periodicTransfer N (Energy.chain L) z t b
  | false => Limit.openTransfer N (List.finRange L) z t b g

/-- (eq:TQ) of StringsIX for the weight 𝗌(u) = z⁻¹ sinh zu, η = it and N particles. -/
def equationZ (per : Bool) (L N : ℕ) (z : ℂ) (t b g : ℝ) (τ : ℂ → ℂ) : Q.Equation (Fin (N+1)) :=
  match per with
  | true => Q.periodic L N (Limit.s z) (Limit.c z) τ (Complex.I * t) (Q.twist b)
  | false => Q.openEnds L N (Limit.s z) (Limit.c z) τ (Complex.I * t) b g

/-- `V` is an orthonormal basis of the sector N of joint eigenvectors of the transfer matrices for the weight z⁻¹ sinh zu, with
the eigenvalue functions `f i` of the spectral parameter u. -/
def JointZ (per : Bool) (L N : ℕ) (z : ℂ) (t b g : ℝ) (V : Frame L N) (f : Values L N) : Prop :=
  ∀ i u, (transferZ per L N z t b g u).mulVec (V i).ofLp = f i u • (V i).ofLp

/-- A joint eigenbasis with Baxter polynomials as in Lemma 2.1: nonzero, with Q(w̄) = conj Q(w) and (eq:TQ). -/
def FixedZ (per : Bool) (L N : ℕ) (z : ℂ) (t b g : ℝ) (V : Frame L N) (f : Values L N) (q : Coeff L N) : Prop :=
  ∀ i, (∀ u, (transferZ per L N z t b g u).mulVec (V i).ofLp = f i u • (V i).ofLp) ∧
    (equationZ per L N z t b g (f i)).RealSolution (q i)

/-- For z = 1 these are the transfer matrices of `Joint`, 0 ≤ Δ < 1. -/
theorem transferZ_one (per : Bool) (L N : ℕ) (t b g : ℝ) :
    transferZ per L N 1 t b g = Inversion.Reorder.Fusion.Selection.transfer per L N t b g := by
  have h1 : ∀ x : ℝ, Limit.ratio 1 t x * 1⁻¹ = Open.ratio t x := fun x => by
    unfold Limit.ratio Open.ratio
    rw [Limit.s_ne one_ne_zero, inv_one, one_mul, one_mul, mul_one]
  funext u
  cases per
  · change Limit.op N (List.finRange L) 1 (Complex.I * t) (Limit.ratio 1 t b) (Limit.ratio 1 t g) u = _
    rw [Limit.op_scale one_ne_zero, h1, h1, inv_one, one_pow, one_smul, one_mul, one_mul]
    rfl
  · change Limit.per N (Energy.chain L) 1 (Complex.I * t) (Q.twist b) u = _
    rw [Limit.per_scale one_ne_zero, inv_one, one_pow, one_smul, one_mul, one_mul]
    rfl

variable {per : Bool} {L N : ℕ} {z : ℂ} {t b g : ℝ} {V : Frame L N} {f : Values L N} {q : Coeff L N}

/-- Such bases exist for all lengths, sectors and real parameters, z ∈ ℝ ∪ iℝ. -/
theorem exists_jointZ (hz : conj z = z ∨ conj z = -z) (per : Bool) (L N : ℕ) (t b g : ℝ) :
    ∃ (V : Frame L N) (f : Values L N), JointZ per L N z t b g V f := by
  cases per
  · obtain ⟨V, f, h⟩ := Limit.open_basis_Q N (List.nodup_finRange L) (fun i => List.mem_finRange i) hz t b g
    exact ⟨V, f, fun i u => (h i).1 u⟩
  · obtain ⟨V, f, h⟩ := Limit.periodic_basis_Q N (List.nodup_reverse.mpr (List.nodup_finRange L)) (l := Energy.chain L)
      (by simp [Energy.chain]) hz t b
    exact ⟨V, f, fun i u => (h i).1 u⟩

theorem frame_ne (V : Frame L N) (i : Sector L N) : (V i).ofLp ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (V.orthonormal.ne_zero i)

theorem FixedZ.joint (h : FixedZ per L N z t b g V f q) : JointZ per L N z t b g V f := fun i => (h i).1

/-- Lemma 2.1 (AnnalsGibbs) for the weight z⁻¹ sinh zu: every joint eigenvector has a nonzero solution Q of (eq:TQ) with
Q(w̄) = conj Q(w). -/
theorem JointZ.fixed (hz : conj z = z ∨ conj z = -z) (h : JointZ per L N z t b g V f) :
    ∃ q : Coeff L N, FixedZ per L N z t b g V f q := by
  have h2 : ∀ i, ∃ c, (equationZ per L N z t b g (f i)).RealSolution c := by
    intro i
    cases per
    · exact Limit.open_Q (List.nodup_finRange L) (fun j => List.mem_finRange j) hz t b g (frame_ne V i) (h i)
    · obtain ⟨c, -, -, hc⟩ := Limit.periodic_Q (List.nodup_reverse.mpr (List.nodup_finRange L)) (l := Energy.chain L)
        (by simp [Energy.chain]) hz t b (frame_ne V i) (h i)
      exact ⟨c, hc⟩
  choose q hq using h2
  exact ⟨q, fun i => ⟨h i, hq i⟩⟩

/-- The eigenvalues are entire functions of the spectral parameter. -/
theorem JointZ.analytic (h : JointZ per L N z t b g V f) (i : Sector L N) (u : ℂ) : AnalyticAt ℂ (f i) u := by
  cases per
  · exact Open.analytic_joint_eigenvalue (frame_ne V i) (h i) (Limit.op_u (List.finRange L) z (Complex.I * t) _ _) u
  · exact Open.analytic_joint_eigenvalue (frame_ne V i) (h i) (Limit.per_u (Energy.chain L) z (Complex.I * t) (Q.twist b)) u

/-- The Baxter data of a joint eigenvector at Δ > 1 are those of Lemma 2.1 for the sine weight. -/
theorem FixedZ.solves_sin (h : FixedZ per L N Complex.I t b g V f q) (i : Sector L N) :
    Bax.Solves (ends per b g) Complex.sin Complex.cos (t * Complex.I) L (f i) (q i) := by
  have h1 : Differentiable ℂ (f i) := fun u => (h.joint.analytic i u).differentiableAt
  have h2 := (h i).2
  cases per
  · refine solves_op h1 ?_
    have h3 : (Q.openEnds L N (Limit.s Complex.I) (Limit.c Complex.I) (f i) (Complex.I * t) b g).RealSolution (q i) := h2
    rwa [Limit.s_I, Limit.c_I, mul_comm] at h3
  · refine solves_per (twist_ne b) h1 ?_
    have h3 : (Q.periodic L N (Limit.s Complex.I) (Limit.c Complex.I) (f i) (Complex.I * t) (Q.twist b)).RealSolution (q i) := h2
    rwa [Limit.s_I, Limit.c_I, mul_comm] at h3

/-- The Baxter data of a joint eigenvector at Δ = 1 are those of Lemma 2.1 for the weight 𝗌(u) = u. -/
theorem FixedZ.solves_rat (h : FixedZ per L N 0 1 b g V f q) (i : Sector L N) :
    Bax.Solves (ends per b g) id (fun _ => 1) Complex.I L (f i) (q i) := by
  have h1 : Differentiable ℂ (f i) := fun u => (h.joint.analytic i u).differentiableAt
  have h2 := (h i).2
  cases per
  · refine solves_op h1 ?_
    have h3 : (Q.openEnds L N (Limit.s 0) (Limit.c 0) (f i) (Complex.I * (1:ℝ)) b g).RealSolution (q i) := h2
    rwa [Limit.s_zero, Limit.c_zero, Complex.ofReal_one, mul_one] at h3
  · refine solves_per (twist_ne b) h1 ?_
    have h3 : (Q.periodic L N (Limit.s 0) (Limit.c 0) (f i) (Complex.I * (1:ℝ)) (Q.twist b)).RealSolution (q i) := h2
    rwa [Limit.s_zero, Limit.c_zero, Complex.ofReal_one, mul_one] at h3
end Transfer

/-! ### The prescribed basis in the coordinates of the Gibbs state -/

section Lifted
open Q.Generic Q.Generic.ABA Gibbs Gibbs.Bond
open Inversion.Reorder.Fusion.Selection (lifted)
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {t b g : ℝ}

theorem lift_per {L N : ℕ} {z : ℂ} {t b g : ℝ} {V : Frame L N} {f : Values L N} (h : JointZ true L N z t b g V f) (i : Sector L N)
    (u : ℂ) : (spinMatrix (Limit.perFull (Energy.chain L) z (Complex.I * t) (Q.twist b) u)).mulVec
      (liftVector (spinBasis V i)).ofLp = f i u • (liftVector (spinBasis V i)).ofLp := by
  rw [spinBasis, OrthonormalBasis.map_apply]
  exact lift_eigenvalue _ (fun N => Limit.per N (Energy.chain L) z (Complex.I * t) (Q.twist b) u)
    (fun _ => Limit.per_restrict _ z (Complex.I * t) (Q.twist b) u) (h i u)

theorem lift_op {L N : ℕ} {z : ℂ} {t b g : ℝ} {V : Frame L N} {f : Values L N} (h : JointZ false L N z t b g V f) (i : Sector L N)
    (u : ℂ) : (spinMatrix (Limit.opFull (List.finRange L) z (Complex.I * t) (Limit.ratio z t b) (Limit.ratio z t g) u)).mulVec
      (liftVector (spinBasis V i)).ofLp = f i u • (liftVector (spinBasis V i)).ofLp := by
  rw [spinBasis, OrthonormalBasis.map_apply]
  exact lift_eigenvalue _ (fun N => Limit.op N (List.finRange L) z (Complex.I * t) (Limit.ratio z t b) (Limit.ratio z t g) u)
    (fun _ => Limit.op_restrict _ z (Complex.I * t) (Limit.ratio z t b) (Limit.ratio z t g) u) (h i u)

/-- The matrices depend only on z². -/
theorem opFull_even {L : ℕ} (l : List (Fin L)) (z η p q u : ℂ) : Limit.opFull l (-z) η p q u = Limit.opFull l z η p q u := by
  simp only [Limit.opFull, Limit.diag, Limit.row, Limit.site, Limit.b, Limit.s_even, Limit.c_even]

theorem ratio_even (z : ℂ) (t g : ℝ) : Limit.ratio (-z) t g = Limit.ratio z t g := by
  unfold Limit.ratio
  rw [Limit.s_even]

/-- Periodic chains, Δ > 1: the prescribed basis is a realization in the sense of StringsIX. -/
theorem JointZ.trig (ht : 0 < t) (h : ∀ L, JointZ true L (m L) Complex.I t b g (V L) (f L)) :
    Inversion.Reorder.Fusion.Twisted.Trig.Realization t b (lifted V) f := by
  have hs : Inversion.Reorder.Fusion.Twisted.Trig.Lines t b (lifted V) f := fun L i => by
    refine ⟨fun v => ?_, (h L).analytic i, ?_⟩
    · rw [Inversion.Reorder.Fusion.Twisted.Trig.basic]
      exact WithLp.ofLp_injective 2 (lift_per (h L) i v)
    · exact Limit.trig_periodic (List.nodup_reverse.mpr (List.nodup_finRange L)) (l := Energy.chain L)
        (by simp [Energy.chain]) t b (frame_ne (V L) i) ((h L) i)
  exact ⟨hs, fun _ => Inversion.Reorder.Fusion.Twisted.Trig.energy_on_basis ht hs,
    fun L i _ hv n => Inversion.Reorder.Fusion.Twisted.Trig.p_eigen hv (hs L i).1 n⟩

/-- Periodic chains, Δ = 1. -/
theorem JointZ.lin (h : ∀ L, JointZ true L (m L) 0 1 b g (V L) (f L)) :
    Inversion.Reorder.Fusion.Twisted.Linear.Lines b (lifted V) f := fun L i => by
  refine ⟨fun v => ?_, (h L).analytic i, ?_⟩
  · rw [Inversion.Reorder.Fusion.Twisted.Linear.basic]
    have h1 := lift_per (h L) i v
    rw [Complex.ofReal_one, mul_one] at h1
    exact WithLp.ofLp_injective 2 h1
  · exact Limit.rat_periodic (List.nodup_reverse.mpr (List.nodup_finRange L)) (l := Energy.chain L)
      (by simp [Energy.chain]) b (frame_ne (V L) i) ((h L) i)

/-- Open chains, Δ > 1, for the eigenvalues i^{-2L}τ(iv). -/
theorem JointZ.sine (ht : 0 < t) (h : ∀ L, JointZ false L (m L) Complex.I t b g (V L) (f L)) :
    (SineEnds.mk t b g).AllLevels (lifted V) fun L i => SineEnds.rescale L (f L i) := by
  refine (SineEnds.mk t b g).all_levels_of_lines ht
    ((SineEnds.mk t b g).lines_scale fun L i => ⟨fun u => ?_, (h L).analytic i, ?_⟩)
  · unfold SineEnds.sineMatrix
    rw [ratio_even, ratio_even, opFull_even]
    exact lift_op (h L) i u
  · exact Limit.trig_open (List.nodup_finRange L) (fun j => List.mem_finRange j) t b g (frame_ne (V L) i) ((h L) i)

/-- Open chains, Δ = 1. -/
theorem JointZ.rat (h : ∀ L, JointZ false L (m L) 0 1 b g (V L) (f L)) : (RatEnds.mk b g).AllLevels (lifted V) f := by
  refine (RatEnds.mk b g).all_levels_of_lines fun L i => ⟨fun u => ?_, (h L).analytic i, ?_⟩
  · have h1 := lift_op (h L) i u
    rw [Complex.ofReal_one, mul_one] at h1
    exact h1
  · exact Limit.rat_open (List.nodup_finRange L) (fun j => List.mem_finRange j) b g (frame_ne (V L) i) ((h L) i)
end Lifted

#print axioms spec_per_sin
#print axioms spec_per_id
#print axioms spec_op_id
#print axioms spec_op_sin
#print axioms quot_wron_sin
#print axioms quot_wron_rat
#print axioms transferZ_one
#print axioms exists_jointZ
#print axioms JointZ.fixed
#print axioms FixedZ.solves_sin
#print axioms FixedZ.solves_rat
#print axioms JointZ.trig
#print axioms JointZ.lin
#print axioms JointZ.sine
#print axioms JointZ.rat
end XXZ.AnnalsGibbs.TBA.Bridge
end
