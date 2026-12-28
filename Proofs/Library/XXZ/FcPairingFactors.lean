import XXZ.FcBetheEquation

/-! The nonzero scalar factors in the mixed scalar product of finite.tex.
For the two signs we use a single definition, evaluated at η and at -η.
The two evaluations of (F) are used before taking derivatives. -/

noncomputable section
open Polynomial Complex
namespace XXZ.Step37.FcPairing
open FcWronskian

variable {n : ℕ}

/-- Bulk eigenvalue in the normalization before removing scalar factors. -/
def bulk (θ : Fin (2*n) → ℂ) (η u : ℂ) : ℂ :=
  ∏ i, sinh (u - θ i - η/2)

def siteValue (P : ℂ[X]) (η : ℂ) (v : Fin n → ℂ) (j : Fin n) : ℂ :=
  P.eval (s (v j + η/2))

/-- Coefficient of T(z_j) in C(s_{j,+}) + T(z_j) A_j = 0. -/
def factor (η : ℂ) (v : Fin n → ℂ) (j : Fin n) : ℂ :=
  cosh (v j + η/2)^2 * ∏ k ∈ Finset.univ.erase j, (s (v j + η) - s (v k))

/-- Y at the positive rapidity. Replacing η by -η gives Y at the
negative rapidity, by evenness of cosh and s. -/
def Y (P : ℂ[X]) (η : ℂ) (v : Fin n → ℂ) (j : Fin n) : ℂ :=
  -(siteValue P η v j * factor (-η) v j)

def values (x : Index n → ℂ) (v : Fin n → ℂ) (j : Fin n) :=
  (T n x).eval (s (v j))

/-- Factorization, site identity and excluded zeros in the finite proof. -/
structure Regular (η : ℂ) (θ : Fin (2*n) → ℂ) (x : Index n → ℂ) (v : Fin n → ℂ) : Prop where
  site_eq : site n (cosh η) x = ∏ i, (X - C (s (θ i)))
  roots : Q n x = ∏ i, (X - C (s (v i)))
  simple : Function.Injective (fun i => s (v i))
  eta : sinh η ≠ 0
  middle : ∀ i, sinh (2*v i) ≠ 0
  value : ∀ i, values x v i ≠ 0
  shifted : ∀ e : ℂ, e = η ∨ e = -η → ∀ i,
    sinh (2*v i + e) ≠ 0 ∧ 1 + s (v i + e/2) ≠ 0 ∧ (Q n x).eval (s (v i + e)) ≠ 0

theorem Y_plus (P : ℂ[X]) (η : ℂ) (v : Fin n → ℂ) (j : Fin n) :
    Y P η v j = -(P.eval (s (v j + η/2)) * cosh (v j - η/2)^2 *
      ∏ k ∈ Finset.univ.erase j, (s (v j - η) - s (v k))) := by
  simp only [Y, siteValue, factor, neg_div, sub_eq_add_neg, mul_assoc]

/-- The sign-reversed argument is obtained by reversing η. -/
theorem Y_minus (P : ℂ[X]) (η : ℂ) (v : Fin n → ℂ) (j : Fin n) :
    Y P (-η) v j = -(P.eval (s (-v j + η/2)) * cosh (-v j - η/2)^2 *
      ∏ k ∈ Finset.univ.erase j, (s (-v j - η) - s (v k))) := by
  have hs (u : ℂ) : s (-u) = s u := by simp [s]
  rw [show -v j + η/2 = -(v j + -η/2) by ring, show -v j - η/2 = -(v j + η/2) by ring,
    show -v j - η = -(v j + η) by ring]
  simp only [hs, cosh_neg, Y, siteValue, factor, neg_neg, mul_assoc]

namespace Regular
variable {η : ℂ} {θ : Fin (2*n) → ℂ} {x : Index n → ℂ} {v : Fin n → ℂ}
variable (h : Regular η θ x v)
include h

theorem Q_eval (j : Fin n) (u : ℂ) :
    (Q n x).eval (s u) =
      (s u - s (v j)) * ∏ k ∈ Finset.univ.erase j, (s u - s (v k)) := by
  rw [h.roots, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

theorem factor_ne {e : ℂ} (he : e = η ∨ e = -η) (j : Fin n) : factor e v j ≠ 0 := by
  obtain ⟨_,hc,hq⟩ := h.shifted e he j
  rw [h.Q_eval j] at hq
  rw [factor, cosh_sq, add_comm]
  exact mul_ne_zero hc (right_ne_zero_of_mul hq)

theorem site_eval {e : ℂ} (he : e = η ∨ e = -η) (j : Fin n) :
    siteValue (site n (cosh η) x) e v j = -(values x v j * factor e v j) := by
  have hz : cosh η = cosh e := by rcases he with rfl | rfl <;> simp
  have hq := (h.shifted e he j).2.2
  rw [h.Q_eval j] at hq
  have hne := left_ne_zero_of_mul hq
  have hr : (Q n x).eval (s (v j)) = 0 := by rw [h.Q_eval j, sub_self, zero_mul]
  rw [siteValue, hz, site_plus _ _ _ _ hr (sub_ne_zero.mp hne), h.Q_eval j,
    values, factor, cosh_sq, add_comm _ (1 : ℂ)]
  unfold s at *
  field_simp

theorem site_ne {e : ℂ} (he : e = η ∨ e = -η) (j : Fin n) :
    siteValue (site n (cosh η) x) e v j ≠ 0 := by
  rw [h.site_eval he]
  exact neg_ne_zero.mpr (mul_ne_zero (h.value _) (h.factor_ne he _))

theorem Y_ne {e : ℂ} (he : e = η ∨ e = -η) (j : Fin n) :
    Y (site n (cosh η) x) e v j ≠ 0 := by
  have he' : -e = η ∨ -e = -η := by rcases he with rfl | rfl <;> simp
  exact neg_ne_zero.mpr (mul_ne_zero (h.site_ne he _) (h.factor_ne he' _))

theorem Y_eq (j : Fin n) :
    Y (site n (cosh η) x) (-η) v j = Y (site n (cosh η) x) η v j := by
  rw [Y, Y, h.site_eval (Or.inr rfl), h.site_eval (Or.inl rfl), neg_neg]
  ring

theorem bulk_ne (j : Fin n) (u : ℂ) (hu : u = v j ∨ u = -v j) : bulk θ η u ≠ 0 := by
  have hn : (site n (cosh η) x).eval (s (u - η/2)) ≠ 0 := by
    rcases hu with rfl | rfl
    · simpa only [siteValue, neg_div, sub_eq_add_neg] using h.site_ne (Or.inr rfl) j
    · rw [show -v j - η/2 = -(v j + η/2) by ring, show s (-(v j + η/2)) = s (v j + η/2) by simp only [s, sinh_neg, neg_sq]]
      exact h.site_ne (Or.inl rfl) j
  rw [h.site_eq, eval_prod] at hn
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have ht := Finset.prod_ne_zero_iff.mp hn i hi
  rw [eval_sub, eval_X, eval_C, s_sub] at ht
  rw [show u - θ i - η/2 = u - η/2 - θ i by ring]
  exact left_ne_zero_of_mul ht

theorem two_root (i j : Fin n) (hne : i ≠ j) :
    sinh (v i - v j) ≠ 0 ∧ sinh (v i + v j) ≠ 0 := by
  have h0 : s (v i) - s (v j) ≠ 0 := sub_ne_zero.mpr (h.simple.ne hne)
  rw [s_sub] at h0
  exact ⟨left_ne_zero_of_mul h0, right_ne_zero_of_mul h0⟩

theorem two_root_shift {e : ℂ} (he : e = η ∨ e = -η) (i j : Fin n) :
    sinh (v i + e - v j) ≠ 0 ∧ sinh (v i + e + v j) ≠ 0 := by
  have h0 := (h.shifted e he i).2.2
  rw [h.Q_eval j, s_sub] at h0
  have ht := left_ne_zero_of_mul h0
  exact ⟨left_ne_zero_of_mul ht, right_ne_zero_of_mul ht⟩

end Regular
end XXZ.Step37.FcPairing
