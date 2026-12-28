import XXZ.PhaseThreeOrbitAverage
import XXZ.PhaseThreeAvoidFactors

/-! The actual center coordinate of a solution of (9). No choices of
distinct roots are needed in changing representatives. -/
noncomputable section
open Polynomial
namespace XXZ.Step61.Orbit
open Auxiliary

variable {d p b : ℕ} {B V : ℂ[X]} {a : ℂ}

def canonical (d p : ℕ) (B V : ℂ[X]) :=
  C (-(-1:ℂ)^d) * (V - C (V.coeff p) * B)

theorem canonical_zero (hB : B.Monic) (hp : B.natDegree = p) (d : ℕ) (V : ℂ[X]) :
    (canonical d p B V).coeff p = 0 := by
  rw [canonical,coeff_C_mul,coeff_sub,coeff_C_mul,←hp,coeff_natDegree,
    hB.leadingCoeff,mul_one,sub_self,mul_zero]

theorem canonical_bound (h : p ≤ b) (hp : B.natDegree = p) (hv : V.natDegree ≤ b) :
    (canonical d p B V).natDegree ≤ b :=
  (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
    (max_le hv ((natDegree_C_mul_le _ _).trans (hp.le.trans h))))

theorem canonical_lead (h : p < b) (hp : B.natDegree = p)
    (hv : (↑b - ↑p : ℂ) * V.coeff b = (-1:ℂ)^d) :
    (canonical d p B V).coeff b = leadS ordinary p b := by
  rw [canonical,coeff_C_mul,coeff_sub,coeff_C_mul (p := B),
    coeff_eq_zero_of_natDegree_lt (hp.trans_lt h),mul_zero,sub_zero,leadS,ordinary]
  have he : (p:ℂ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne)
  rw [←one_div,eq_div_iff he]
  have hh : ((-1:ℂ)^d)^2 = 1 := by rw [←pow_mul,mul_comm d 2,pow_mul];norm_num
  linear_combination (-1:ℂ)^d * hv + hh

def coord (p b : ℕ) (a : ℂ) (B S : ℂ[X]) : Idx p b → ℂ :=
  Sum.elim (fun j => B.coeff j.val) (fun j => if j.val = p then a else S.coeff j.val)

theorem coord_first (hB : B.Monic) (hp : B.natDegree = p)
    (a : ℂ) (b : ℕ) (S : ℂ[X]) : first (coord p b a B S) = B := by
  ext i
  rw [first_coeff]
  rcases lt_trichotomy i p with h|h|h
  · simp [P,h,coord]
  · rw [h,←hp,coeff_natDegree,hB.leadingCoeff]
    simp [P]
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)]
    simp [P,h.ne',show ¬i<p by omega]

theorem coord_second (h : p ≤ b) (B : ℂ[X]) (a : ℂ)
    (hv : V.natDegree ≤ b) (hp : V.coeff p = 0)
    (hh : p < b → V.coeff b = leadS ordinary p b) :
    second ordinary (coord p b a B V) = V := by
  ext i
  rw [second_coeff]
  by_cases hi : i = p
  · simp [S,hi,hp]
  rcases lt_trichotomy i b with hu|hu|hu
  · simp [S,hi,hu,coord]
  · subst i
    simp [S,hi,hh (by omega)]
  · simp [S,hi,hu.ne',show ¬i<b by omega,coeff_eq_zero_of_natDegree_lt (hv.trans_lt hu)]

theorem coord_scalar (h : p ≤ b) (B V : ℂ[X]) (ha : p = b → a = 1) :
    scalar (coord p b a B V) = a := by
  rcases h.eq_or_lt with h|h
  · simp [scalar,A,h,ha h]
  · simp [scalar,A,h,coord]

theorem coord_eq (h : p ≤ b) (hB : B.Monic) (hp : B.natDegree = p)
    (hv : V.natDegree ≤ b) (ha : p = b → a = 1)
    (hh : p < b → (↑b - ↑p : ℂ) * V.coeff b = (-1:ℂ)^d) :
    centerPolynomial (coord p b a B (canonical d p B V)) = rhs d a B V := by
  rw [centerPolynomial,coord_scalar h _ _ ha,coord_first hB hp,
    coord_second h _ _ (canonical_bound h hp hv) (canonical_zero hB hp _ _)
      (fun h' => canonical_lead h' hp (hh h'))]
  simp only [canonical,rhs,wronskian,derivative_C_mul,derivative_sub]
  rw [map_neg]
  ring

theorem coord_top (h : p ≤ b) {x : Idx p b → ℂ} :
    (centerPolynomial x).Monic ∧ (centerPolynomial x).natDegree = p+b := by
  have hu : (centerPolynomial x).natDegree ≤ p+b :=
    natDegree_le_iff_coeff_eq_zero.mpr (Limit.center_high h x)
  have he := Limit.center_top h x
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hu he,
    natDegree_eq_of_le_of_coeff_ne_zero hu (he.trans_ne one_ne_zero)⟩

end XXZ.Step61.Orbit

