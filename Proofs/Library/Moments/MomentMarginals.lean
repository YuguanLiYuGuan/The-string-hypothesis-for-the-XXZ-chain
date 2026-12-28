import Mathlib
import XXZ.Step34MomentProjector

/-! At both added endpoints the product of the site expressions vanishes,
as does the bond expression. Hence the full grid identity applies to
the physical sum over the L-1 bonds. -/
noncomputable section
namespace XXZ.Step34
open Step33 Modes Finset Real
variable {n : ℕ}

private lemma site_ends (p : Pairing n) (w : Word n) :
    site p w 0 = 0 ∧ site p w (2*n+1) = 0 := by
  have total : (∑ i, doubleSign p w i) = 0 := by
    unfold doubleSign
    rw [sum_sub_distrib,bit_sum]
    simp
  have e (i : Fin n) : waveCos (fun _ => 0) i (2*n+1) = 1 := by
    have hs : sin (((2*n+1:ℕ):ℝ)*angle i) = 0 := phase_sin _ _ (by omega)
    unfold waveCos
    rw [add_zero,mul_assoc,cos_two_mul]
    have he := sin_sq_add_cos_sq (((2*n+1:ℕ):ℝ)*angle i)
    rw [hs] at he
    linarith
  constructor
  · simp [site,waveSum,waveCos,total]
  · simp [site,waveSum,e,total]

private lemma bond_ends (p : Pairing n) (w : Word n) :
    bond p w 0 = 0 ∧ bond p w (2*n) = 0 := by
  have he (i : ℕ) : wave (2*n+1) i (2*n+1) = 0 := by
    rw [wave,phase_sin _ _ (by omega),mul_zero]
  constructor
  · simp [bond_eq,occupied,wave]
  · simp [bond_eq,occupied,he]

private lemma extend (hn : 1 ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) (he : f (2*n) = 0) :
    (∑ r ∈ range (2*n+1), f r) = ∑ j ∈ range (2*n-1), f (j+1) := by
  rw [sum_range_succ,he,add_zero]
  have h := sum_range_succ' f (2*n-1)
  rw [show 2*n-1+1 = 2*n by omega,h0,add_zero] at h
  exact h

/-- The diagonal expectation in a determinant, in terms of its occupied
one-particle projector. The sums below run over precisely the open bonds. -/
def diagonalExpectation (p : Pairing n) (w : Word n) : ℝ :=
  (2*(n:ℝ)-1)/2 -
    (∑ j ∈ range (2*n-1), (1-2*occupied p w (j+1) (j+1)) *
      (1-2*occupied p w (j+2) (j+2)))/2 +
    2*(∑ j ∈ range (2*n-1), (occupied p w (j+1) (j+2))^2)

theorem diagonal_reduction (hn : 1 ≤ n) (p : Pairing n) (w : Word n) :
    diagonalExpectation p w = center p (cosine n) w + n := by
  have hs := site_ends p w
  have hb := bond_ends p w
  have he := extended_diagonal p w
  rw [extend hn (fun r => site p w r * site p w (r+1))
        (by simp [hs.1]) (by simp [hs.2]),
      extend hn (fun r => (bond p w r)^2) (by simp [hb.1]) (by simp [hb.2])] at he
  have eq : (∑ j ∈ range (2*n-1), site p w (j+1) * site p w (j+1+1)) =
      ∑ j ∈ range (2*n-1), (1-2*occupied p w (j+1) (j+1)) *
        (1-2*occupied p w (j+2) (j+2)) := by
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [site_eq p w (j+1) (by omega) (by omega),site_eq p w (j+1+1) (by omega) (by omega)]
  simp only [eq,bond_eq] at he
  exact he

end XXZ.Step34
