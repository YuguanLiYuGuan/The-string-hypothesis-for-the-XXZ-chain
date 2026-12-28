import AnnalsGibbs.QTQ

/-! Lemma 2.1. Conjugation for the homogeneous periodic and open
coefficients. The scalar identities for the transfer eigenvalue
remain explicit assumptions. -/
noncomputable section
open scoped ComplexConjugate
namespace XXZ.AnnalsGibbs.Q

structure Functions (s c : ℂ → ℂ) (η : ℂ) : Prop where
  imaginary : conj η = -η
  real_s : ∀ u, s (conj u) = conj (s u)
  real_c : ∀ u, c (conj u) = conj (c u)
  odd_s : ∀ u, s (-u) = -s u
  even_c : ∀ u, c (-u) = c u

def periodic (L M : ℕ) (s c τ : ℂ → ℂ) (η z : ℂ) : Equation (Fin (M+1)) where
  η := η
  τ := τ
  a u := s (u + η) ^ L
  d u := z * s u ^ L
  P w j := s (w/2) ^ j.val * c (w/2) ^ (M - j.val)

def boundary (s c : ℂ → ℂ) (η : ℂ) (g : ℝ) (u : ℂ) :=
  c u - 2 * (g : ℂ) * s u / s η

def ends (s c : ℂ → ℂ) (η : ℂ) (g h : ℝ) (u : ℂ) :=
  boundary s c η g u * boundary s c η h u

/-- All three terms are multiplied by s(2u+η), including at its zeros. -/
def openEnds (L M : ℕ) (s c τ : ℂ → ℂ) (η : ℂ) (g h : ℝ) :
    Equation (Fin (M+1)) where
  η := η
  τ u := s (2*u + η) * τ u
  a u := s (2*u + 2*η) * ends s c η g h u * s (u + η) ^ (2*L)
  d u := s (2*u) * ends s c η g h (-u - η) * s u ^ (2*L)
  P w j := (s (w/2)^2) ^ j.val

variable {s c τ : ℂ → ℂ} {η z : ℂ}

theorem conjugate_two : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]

theorem periodic_physical (f : Functions s c η) (L M : ℕ)
    (hz : conj z = z⁻¹) (hn : z ≠ 0)
    (ht : ∀ u, conj (τ (conj u - η)) = z⁻¹ * τ u) :
    Physical (periodic L M s c τ η z) := by
  refine ⟨f.imaginary,?_,?_⟩
  · intro w j
    simp only [periodic,map_mul,map_pow,← f.real_s,← f.real_c,map_div₀,conjugate_two]
  · intro u
    refine ⟨z⁻¹,inv_ne_zero hn,ht u,?_,?_⟩
    · simp only [periodic,sub_add_cancel,map_pow,← f.real_s,starRingEnd_self_apply]
      rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
    · simp only [periodic,map_mul,hz,map_pow,← f.real_s,map_sub,
        starRingEnd_self_apply,f.imaginary,sub_neg_eq_add]

theorem ends_reflect (f : Functions s c η) (g h : ℝ) (u : ℂ) :
    conj (ends s c η g h u) = ends s c η g h (-conj u) := by
  have hb (k : ℝ) : conj (boundary s c η k u) = boundary s c η k (-conj u) := by
    simp only [boundary,map_sub,map_div₀,map_mul,conjugate_two,Complex.conj_ofReal,
      ← f.real_s,← f.real_c,f.imaginary,f.odd_s,f.even_c,mul_neg,div_neg,neg_div]
  rw [ends,map_mul,hb,hb]
  rfl

theorem open_physical (f : Functions s c η) (L M : ℕ) (g h : ℝ)
    (ht : ∀ u, conj (τ (conj u - η)) = τ u) :
    Physical (openEnds L M s c τ η g h) := by
  refine ⟨f.imaginary,?_,?_⟩
  · intro w j
    simp only [openEnds,map_pow,← f.real_s,map_div₀,conjugate_two]
  · intro u
    have he : conj (conj u - η) = u + η := by
      rw [map_sub,starRingEnd_self_apply,f.imaginary,sub_neg_eq_add]
    have h₀ : conj (2 * (conj u - η) + η) = 2*u + η := by
      rw [map_add,map_mul,conjugate_two,he,f.imaginary]; ring
    have h₁ : conj (2 * (conj u - η) + 2 * η) = 2*u := by
      rw [map_add,map_mul,map_mul,conjugate_two,he,f.imaginary]; ring
    have h₂ : conj (2 * (conj u - η)) = 2*u + 2*η := by
      rw [map_mul,conjugate_two,he,mul_add]
    have h₃ : -conj (-(conj u - η) - η) = u := by
      rw [map_sub,map_neg,he,f.imaginary]; ring
    refine ⟨1,one_ne_zero,?_,?_,?_⟩
    · simp only [openEnds,map_mul,← f.real_s,h₀,ht,one_mul]
    · simp only [openEnds,map_mul,← f.real_s,h₁,ends_reflect f,he,neg_add,
        map_pow,sub_add_cancel,starRingEnd_self_apply,one_mul]
      rw [sub_eq_add_neg (-u)]
    · simp only [openEnds,map_mul,← f.real_s,h₂,ends_reflect f,h₃,map_pow,he,one_mul]

end XXZ.AnnalsGibbs.Q
