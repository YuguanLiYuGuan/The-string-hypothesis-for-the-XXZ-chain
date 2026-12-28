import AnnalsGibbs.ClaudeTBABaxD

/-!
The estimates of Section 3.2 for Δ < 1 depend on the phase φ_D only modulo 2π.

For Δ < 1 the phases φ_D of 04_inversion.tex:7-15 are multiples of π, and the strip of the dimension D is centred at the line
Im w = φ_D - Da.  Under w ↦ w + 2πi the edge factors h_l, the coefficients of (eq:TQ), the eigenvalue τ (by Lemma 2.1) and hence
all F_ij are multiplied by one sign, (-1)^L for periodic chains and 1 for open chains.  So p_D and the expression of (3.14) are
unchanged, and an estimate proved for φ_D ∈ {0,π} holds for φ_D + 2πk.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bax
open Lim Seg Plane Ang Inv

/-- The sign (-1)^L of periodic chains and 1 of open chains. -/
def sgn (L : ℕ) : Ends → ℂ
  | .per _ _ => (-1) ^ L
  | .op _ _ => 1

theorem sgn_sq (L : ℕ) (e : Ends) : sgn L e * sgn L e = 1 := by
  cases e
  · change (-1:ℂ) ^ L * (-1) ^ L = 1
    rw [← mul_pow]; norm_num
  · exact one_mul 1

theorem sgn_ne (L : ℕ) (e : Ends) : sgn L e ≠ 0 := fun h => by simpa [h] using sgn_sq L e

section Shift
variable {t : ℝ} {L : ℕ}

theorem sh_pi (u : ℂ) : Complex.sinh (u + π * Complex.I) = -Complex.sinh u := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]; ring

theorem ch_pi (u : ℂ) : Complex.cosh (u + π * Complex.I) = -Complex.cosh u := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]; ring

theorem sh_two_pi (u : ℂ) : Complex.sinh (u + 2 * (π * Complex.I)) = Complex.sinh u := by
  rw [two_mul, ← add_assoc, sh_pi, sh_pi, neg_neg]

theorem BEnd_pi (η : ℂ) (gm gp : ℝ) (u : ℂ) : BEnd Complex.sinh Complex.cosh η gm gp (u + π * Complex.I) =
    BEnd Complex.sinh Complex.cosh η gm gp u := by
  simp only [BEnd, bEnd, sh_pi, ch_pi]; ring

theorem BEnd_neg_pi (η : ℂ) (gm gp : ℝ) (u : ℂ) : BEnd Complex.sinh Complex.cosh η gm gp (u - π * Complex.I) =
    BEnd Complex.sinh Complex.cosh η gm gp u := by
  rw [← BEnd_pi η gm gp (u - π * Complex.I), sub_add_cancel]

theorem a_pi (e : Ends) (η u : ℂ) : e.a Complex.sinh Complex.cosh η L (u + π * Complex.I) =
    sgn L e * e.a Complex.sinh Complex.cosh η L u := by
  cases e with
  | per tw h =>
    change Complex.sinh (u + π * Complex.I + η) ^ L = (-1) ^ L * Complex.sinh (u + η) ^ L
    rw [show u + π * Complex.I + η = u + η + π * Complex.I by ring, sh_pi, neg_pow]
  | op gm gp =>
    change Complex.sinh (2*(u + π * Complex.I) + 2*η) * BEnd _ _ η gm gp (u + π * Complex.I) *
      Complex.sinh (u + π * Complex.I + η) ^ (2*L) / Complex.sinh (2*(u + π * Complex.I) + η) = 1 * (_ / _)
    rw [show 2*(u + π * Complex.I) + 2*η = 2*u + 2*η + 2 * (π * Complex.I) by ring,
      show 2*(u + π * Complex.I) + η = 2*u + η + 2 * (π * Complex.I) by ring,
      show u + π * Complex.I + η = u + η + π * Complex.I by ring, sh_two_pi, sh_two_pi, sh_pi, BEnd_pi, pow_mul, neg_sq,
      ← pow_mul, one_mul]

theorem d_pi (e : Ends) (η u : ℂ) : e.d Complex.sinh Complex.cosh η L (u + π * Complex.I) =
    sgn L e * e.d Complex.sinh Complex.cosh η L u := by
  cases e with
  | per tw h =>
    change tw * Complex.sinh (u + π * Complex.I) ^ L = (-1) ^ L * (tw * Complex.sinh u ^ L)
    rw [sh_pi, neg_pow]; ring
  | op gm gp =>
    change Complex.sinh (2*(u + π * Complex.I)) * BEnd _ _ η gm gp (-(u + π * Complex.I) - η) *
      Complex.sinh (u + π * Complex.I) ^ (2*L) / Complex.sinh (2*(u + π * Complex.I) + η) = 1 * (_ / _)
    rw [show 2*(u + π * Complex.I) = 2*u + 2 * (π * Complex.I) by ring,
      show 2*u + 2 * (π * Complex.I) + η = 2*u + η + 2 * (π * Complex.I) by ring,
      show -(u + π * Complex.I) - η = -u - η - π * Complex.I by ring, sh_two_pi, sh_two_pi, sh_pi, BEnd_neg_pi, pow_mul, neg_sq,
      ← pow_mul, one_mul]

theorem h_pi (e : Ends) (η : ℂ) (l : ℕ) (w : ℂ) : e.h Complex.sinh Complex.cosh η L l (w + 2 * (π * Complex.I)) =
    sgn L e * e.h Complex.sinh Complex.cosh η L l w := by
  have h1 : ∀ l : ℕ, (w + 2 * (π * Complex.I))/2 + l*η = w/2 + l*η + π * Complex.I := fun l => by ring
  cases e with
  | per tw h =>
    change (tw ^ l)⁻¹ * Complex.sinh ((w + 2 * (π * Complex.I))/2 + l*η) ^ L =
      (-1) ^ L * ((tw ^ l)⁻¹ * Complex.sinh (w/2 + l*η) ^ L)
    rw [h1, sh_pi, neg_pow]; ring
  | op gm gp =>
    change hOpen _ _ η gm gp L l (w + 2 * (π * Complex.I)) = 1 * hOpen _ _ η gm gp L l w
    unfold hOpen rEnd
    have h2 : ∀ l : ℕ, BEnd Complex.sinh Complex.cosh η gm gp (-(w/2 + l*η + π * Complex.I)) =
        BEnd Complex.sinh Complex.cosh η gm gp (-(w/2 + l*η)) := fun l => by
      rw [neg_add, ← sub_eq_add_neg, BEnd_neg_pi]
    simp only [h1, h2, BEnd_pi]
    rw [mul_add 2 (w/2 + l*η), sh_two_pi, sh_pi, pow_mul, neg_sq, ← pow_mul, one_mul]

/-- h_0h_D has the period 2πi. -/
theorem hh_pi (e : Ends) (η : ℂ) (D : ℕ) (w : ℂ) :
    (fun w => e.h Complex.sinh Complex.cosh η L 0 w * e.h Complex.sinh Complex.cosh η L D w) (w + 2 * (π * Complex.I)) =
      (fun w => e.h Complex.sinh Complex.cosh η L 0 w * e.h Complex.sinh Complex.cosh η L D w) w := by
  simp only
  rw [h_pi, h_pi]
  linear_combination (e.h Complex.sinh Complex.cosh η L 0 w * e.h Complex.sinh Complex.cosh η L D w) * sgn_sq L e

variable {e : Ends} {M : ℕ} {τ : ℂ → ℂ} {q : Fin (M+1) → ℂ}

/-- The Baxter polynomial is multiplied by a sign under w ↦ w + 2πi. -/
theorem poly_pi (e : Ends) (q : Fin (M+1) → ℂ) : ∃ ε : ℂ, ε ≠ 0 ∧ ∀ w,
    poly Complex.sinh Complex.cosh q e (w + 2 * (π * Complex.I)) = ε * poly Complex.sinh Complex.cosh q e w := by
  have h1 : ∀ w : ℂ, (w + 2 * (π * Complex.I))/2 = w/2 + π * Complex.I := fun w => by ring
  cases e with
  | per tw h =>
    refine ⟨(-1) ^ M, pow_ne_zero _ (by norm_num), fun w => ?_⟩
    simp only [poly, h1, sh_pi, ch_pi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : (j:ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
    have h4 : (-1:ℂ) ^ M = (-1) ^ (j:ℕ) * (-1) ^ (M - (j:ℕ)) := by rw [← pow_add, Nat.add_sub_cancel' h3]
    rw [h4, neg_pow (Complex.sinh _), neg_pow (Complex.cosh _)]; ring
  | op gm gp =>
    refine ⟨1, one_ne_zero, fun w => ?_⟩
    simp only [poly, h1, sh_pi, neg_sq, one_mul]

theorem poly_diff (e : Ends) (q : Fin (M+1) → ℂ) : Differentiable ℂ (poly Complex.sinh Complex.cosh q e) := by
  cases e <;> (unfold poly; fun_prop)

/-- The eigenvalue function of Lemma 2.1 satisfies τ(u + πi) = (-1)^L τ(u) for periodic and τ(u + πi) = τ(u) for open chains. -/
theorem Solves.tau_pi (h : Solves e Complex.sinh Complex.cosh (t * Complex.I) L τ q) (u : ℂ) :
    τ (u + π * Complex.I) = sgn L e * τ u := by
  obtain ⟨ε, hε, h1⟩ := poly_pi e q
  have h0 : ∃ v : ℂ, Complex.sinh v ≠ 0 := ⟨1, fun h => by
    have := congrArg Complex.re h
    rw [← Complex.ofReal_one, ← Complex.ofReal_sinh, Complex.ofReal_re, Complex.zero_re, Real.sinh_eq_zero] at this
    exact one_ne_zero this⟩
  have h2 : ∀ᵐ p : ℝ × ℝ, e.d Complex.sinh Complex.cosh (t * Complex.I) L (wL p/2 + (0:ℕ)*(t * Complex.I)) ≠ 0 :=
    (Ends.h_ratio_ae (s := Complex.sinh) (c := Complex.cosh) (t * Complex.I) L e Complex.differentiable_sinh
      Complex.differentiable_cosh Complex.sinh_zero (by simp) h0).mono fun p hp => (hp 0).2.2.1
  obtain ⟨w₀, hw⟩ := Function.ne_iff.1 h.ne
  have h3 : ∀ᵐ p : ℝ × ℝ, poly Complex.sinh Complex.cosh q e (wL p + t * Complex.I) ≠ 0 :=
    entire_ae (F := fun w => poly Complex.sinh Complex.cosh q e (w + t * Complex.I))
      ((poly_diff e q).comp (by fun_prop)) ⟨w₀ - t * Complex.I, by simpa using hw⟩
  have h4 : ∀ᵐ p : ℝ × ℝ, τ (wL p/2 + π * Complex.I) = sgn L e * τ (wL p/2) := by
    filter_upwards [h2, h3] with p a b
    rw [Nat.cast_zero, zero_mul, add_zero] at a
    have e1 := h.TQ _ a
    have e2 := h.TQ (wL p/2 + π * Complex.I) (by rw [d_pi]; exact mul_ne_zero (sgn_ne L e) a)
    rw [a_pi, d_pi, show 2*(wL p/2 + π * Complex.I) + t * Complex.I = 2*(wL p/2) + t * Complex.I + 2*(π * Complex.I) by ring,
      show 2*(wL p/2 + π * Complex.I) - t * Complex.I = 2*(wL p/2) - t * Complex.I + 2*(π * Complex.I) by ring,
      show 2*(wL p/2 + π * Complex.I) + 3*(t * Complex.I) = 2*(wL p/2) + 3*(t * Complex.I) + 2*(π * Complex.I) by ring,
      h1, h1, h1] at e2
    rw [show wL p + t * Complex.I = 2*(wL p/2) + t * Complex.I by ring] at b
    refine mul_right_cancel₀ (mul_ne_zero hε b) ?_
    linear_combination e2 - sgn L e * ε * e1
  have hw : Continuous fun p : ℝ × ℝ => wL p/2 := by unfold wL; fun_prop
  have h5 := (Continuous.ae_eq_iff_eq (volume : Measure (ℝ × ℝ)) (f := fun p => τ (wL p/2 + π * Complex.I))
    (g := fun p => sgn L e * τ (wL p/2)) (h.hol.continuous.comp (hw.add continuous_const))
    (continuous_const.mul (h.hol.continuous.comp hw))).1 h4
  have h6 := congrFun h5 (2*u.re, 2*u.im)
  have h7 : wL (2*u.re, 2*u.im)/2 = u := by
    refine Complex.ext ?_ ?_ <;> simp [wL]
  rwa [h7] at h6

/-- A common factor of the coefficients of the recursion is a factor of all F_ij. -/
theorem fusedOp_scale {ε : ℂ} (hε : ε ≠ 0) (h a d T : ℕ → ℂ) (i : ℕ) :
    ∀ m, fusedOp (A := ℂ) (fun l => ε * h l) (fun l => ε * a l) (fun l => ε * d l) (fun l => ε * T l) i m =
        ε * fusedOp (A := ℂ) h a d T i m ∧
      fusedOp (A := ℂ) (fun l => ε * h l) (fun l => ε * a l) (fun l => ε * d l) (fun l => ε * T l) i (m+1) =
        ε * fusedOp (A := ℂ) h a d T i (m+1)
  | 0 => ⟨(mul_zero ε).symm, rfl⟩
  | m+1 => ⟨(fusedOp_scale hε h a d T i m).2, by
      change (ε * d (i+m))⁻¹ * (ε * T (i+m) * _ - ε * a (i+m) * _) = ε * ((d (i+m))⁻¹ * (T (i+m) * _ - a (i+m) * _))
      rw [(fusedOp_scale hε h a d T i m).1, (fusedOp_scale hε h a d T i m).2, mul_inv]
      generalize fusedOp (A := ℂ) h a d T i m = x
      generalize fusedOp (A := ℂ) h a d T i (m+1) = y
      linear_combination ((d (i+m))⁻¹ * (T (i+m) * y - a (i+m) * x) * ε) * inv_mul_cancel₀ hε⟩

/-- F_ij(w + 2πi) = (-1)^L F_ij(w) for periodic chains and F_ij(w + 2πi) = F_ij(w) for open chains. -/
theorem Solves.fused_pi (h : Solves e Complex.sinh Complex.cosh (t * Complex.I) L τ q) (i j : ℕ) (w : ℂ) :
    fusedT e Complex.sinh Complex.cosh t L τ i j (w + 2 * (π * Complex.I)) =
      sgn L e * fusedT e Complex.sinh Complex.cosh t L τ i j w := by
  have h1 : ∀ l : ℕ, (w + 2 * (π * Complex.I))/2 + l*(t * Complex.I) = w/2 + l*(t * Complex.I) + π * Complex.I := fun l => by ring
  unfold fusedT
  rw [← (fusedOp_scale (sgn_ne L e) _ _ _ _ i (j-i)).1]
  congr 1
  · exact funext fun l => h_pi e _ l w
  · exact funext fun l => by rw [h1, a_pi]
  · exact funext fun l => by rw [h1, d_pi]
  · exact funext fun l => by rw [h1, h.tau_pi]
end Shift

section Quot
variable {H A B : ℂ → ℂ} {ε c : ℂ}

theorem quot_shift (hε : ε * ε = 1) (hH : ∀ w, H (w + c) = H w) (hA : ∀ w, A (w + c) = ε * A w) (hB : ∀ w, B (w + c) = ε * B w)
    (w : ℂ) : Inv.quot H A B (w + c) = Inv.quot H A B w := by
  unfold Inv.quot
  rw [hH, hA, hB, show ε * A w * (ε * B w) = ε * ε * (A w * B w) by ring, hε, one_mul]

theorem deriv_shift (hA : ∀ w, A (w + c) = ε * A w) (w : ℂ) : deriv A (w + c) = ε * deriv A w := by
  rw [← deriv_comp_add_const, funext hA, deriv_const_mul_field]

theorem wron_shift (hε : ε * ε = 1) (hH : ∀ w, H (w + c) = H w) (hA : ∀ w, A (w + c) = ε * A w) (hB : ∀ w, B (w + c) = ε * B w)
    (w : ℂ) : Inv.wron H A B (w + c) = Inv.wron H A B w := by
  unfold Inv.wron
  rw [hH, hA, hB, deriv_shift hA, deriv_shift hB,
    show ε * A w * (ε * deriv B w) - ε * deriv A w * (ε * B w) = ε * ε * (A w * deriv B w - deriv A w * B w) by ring, hε, one_mul]

/-- A function with the period 2πi at the arguments w = ζ + iφ - Dη for the phases φ and φ + 2πk. -/
theorem shiftD_phase {G : ℂ → ℂ} (hG : ∀ w, G (w + 2 * (π * Complex.I)) = G w) {t φ φ' : ℝ} {k : ℤ}
    (hφ : φ' = φ + k * (2*π)) (D : ℕ) (ζ : ℂ) : G (shiftD t φ' D ζ) = G (shiftD t φ D ζ) := by
  have h1 : shiftD t φ' D ζ = shiftD t φ D ζ + k * (2 * (π * Complex.I)) := by
    unfold shiftD
    rw [hφ]; push_cast; ring
  rw [h1]
  exact (show Function.Periodic G (2 * (π * Complex.I)) from hG).int_mul k _
end Quot

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  {e : Ends} {M : ∀ L, Ω L → ℕ} {τ : ∀ L, Ω L → ℂ → ℂ} {q : ∀ L ω, Fin (M L ω + 1) → ℂ} {t φ φ' T : ℝ} {E : Set ℝ} {D : ℕ} {k : ℤ}

/-- (P1) for the phase φ_D + 2πk follows from (P1) for φ_D. -/
theorem estP_phase (hQ : ∀ L ω, Solves e Complex.sinh Complex.cosh (t * Complex.I) L (τ L ω) (q L ω)) (hφ : φ' = φ + k * (2*π))
    (h : EstP P t φ T E (fun L => e.h Complex.sinh Complex.cosh (t * Complex.I) L)
      (fun L ω => fusedT e Complex.sinh Complex.cosh t L (τ L ω)) D) :
    EstP P t φ' T E (fun L => e.h Complex.sinh Complex.cosh (t * Complex.I) L)
      (fun L ω => fusedT e Complex.sinh Complex.cosh t L (τ L ω)) D := by
  intro K hK hKU ε hε
  refine (h K hK hKU ε hε).congr fun L => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  refine exists_congr fun ζ => and_congr_right fun _ => ?_
  rw [shiftD_phase (quot_shift (sgn_sq L e) (hh_pi e _ D) ((hQ L ω).fused_pi 0 D) ((hQ L ω).fused_pi 1 (D+1))) hφ]

/-- (P2) for the phase φ_D + 2πk follows from (P2) for φ_D. -/
theorem estDer_phase (hQ : ∀ L ω, Solves e Complex.sinh Complex.cosh (t * Complex.I) L (τ L ω) (q L ω)) (hφ : φ' = φ + k * (2*π))
    {N : ℕ → ℕ} {d : ℂ → ℂ} (h : EstDer P t φ T E (fun L => e.h Complex.sinh Complex.cosh (t * Complex.I) L)
      (fun L ω => fusedT e Complex.sinh Complex.cosh t L (τ L ω)) D N d) :
    EstDer P t φ' T E (fun L => e.h Complex.sinh Complex.cosh (t * Complex.I) L)
      (fun L ω => fusedT e Complex.sinh Complex.cosh t L (τ L ω)) D N d := by
  intro K hK hKU
  refine (h K hK hKU).congr fun L => ?_
  refine iSup_congr fun ζ => iSup_congr fun _ => lintegral_congr fun ω => ?_
  dsimp only
  rw [shiftD_phase (quot_shift (sgn_sq L e) (hh_pi e _ D) ((hQ L ω).fused_pi 0 D) ((hQ L ω).fused_pi 1 (D+1))) hφ,
    shiftD_phase (wron_shift (sgn_sq L e) (hh_pi e _ D) ((hQ L ω).fused_pi 0 D) ((hQ L ω).fused_pi 1 (D+1))) hφ]

#print axioms Solves.tau_pi
#print axioms Solves.fused_pi
#print axioms estP_phase
#print axioms estDer_phase

end XXZ.AnnalsGibbs.TBA.Bax
end
