import XXZ.PhaseThreeFreeSlope
import XXZ.PhaseThreeFreeRatio

/-! Step 60, free point §§5–6. A table for one fixed set B, over all
signs, after a complex embedding. The 2n slots for the vacuum factors
allow a + 2|B| factors and padding by ones. Each such factor is squared
as in H_G of (8). The determinant bound d! ≤ d^d suffices here. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step60.Free

def height (n : ℕ) : ℝ := 2*(n:ℝ)+1

structure Block (n C : ℕ) where
  a : ℕ
  m : ℕ
  d : ℕ
  size : a + m = n
  w : Fin a → ℂ
  v : Fin m → ℂ
  nodes : Nodes (height n) (fun j => v j ^ 2)
  ell : Fin d → Fin m → ℂ
  eqn : ∀ k, SlopeEquations (fun j => v j ^ 2) (ell k)
  I : Fin d → Finset (Fin m)
  distinct : Function.Injective I
  vacuum : (Fin a → Bool) → Fin (2*n) → ℂ
  offset : (Fin a → Bool) → Fin m → ℂ
  coeff : Fin m → ℂ
  hVac : ∀ s i, ‖vacuum s i‖ ≤ height n ^ C
  hOff : ∀ s i, ‖offset s i‖ ≤ height n ^ C
  hCoeff : ∀ i, ‖coeff i‖ ≤ height n ^ C

namespace Block
variable {n C : ℕ} (G : Block n C)

def small (s : Fin G.a → Bool) : Matrix (Fin G.d) (Fin G.d) ℂ :=
  Matrix.of fun i k =>
    (∏ j, G.vacuum s j)^2 *
    (∏ j ∈ G.I i, (G.offset s j + G.coeff j * G.ell k j))

def table (s : Fin G.a → Bool) : Matrix (Fin G.d) (Fin G.d) ℂ :=
  Matrix.of fun i k => rowFactor G.w G.v (G.I i) s * G.small s i k

def value := ∏ s, (G.table s).det^2
def count := G.d * Fintype.card (Fin G.a → Bool)

private theorem hpos (hn : 1 ≤ n) : 2 ≤ height n := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold height
  linarith

private theorem prod_bound {ι : Type*} (S : Finset ι) (f : ι → ℂ) {e N : ℕ}
    (hH : 1 ≤ height n) (hS : S.card ≤ N)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ height n ^ e) : ‖∏ i ∈ S, f i‖ ≤ height n ^ (e*N) := by
  rw [norm_prod,pow_mul]
  have h := prod_le_prod₀ (s := S) (fun i _ => norm_nonneg (f i)) hf
  rw [prod_const] at h
  exact h.trans (pow_le_pow_right₀ (one_le_pow₀ hH) hS)

theorem small_le (hn : 1 ≤ n) (s : Fin G.a → Bool) (i k : Fin G.d) :
    ‖G.small s i k‖ ≤ height n ^ ((5*C+6)*n) := by
  have hH : 1 ≤ height n := le_trans (by norm_num) (hpos hn)
  have hm : G.m ≤ n := by have := G.size; omega
  have hI : (G.I i).card ≤ n := (card_le_univ _).trans (by simpa using hm)
  have h₁ := prod_bound univ (G.vacuum s) hH (N := 2*n) (by simp) (fun j _ => G.hVac s j)
  have h₂ := prod_bound (G.I i) (fun j => G.offset s j + G.coeff j * G.ell k j)
    hH hI (fun j _ => affine_bound (hpos hn) G.nodes (G.eqn k) j (G.hOff s j) (G.hCoeff j))
  rw [small, Matrix.of_apply,norm_mul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) h₂ (norm_nonneg _) (sq_nonneg _)).trans ?_
  rw [←pow_mul,←pow_add,show C*(2*n)*2 + (C+6)*n = (5*C+6)*n by ring]

theorem d_le (hn : 1 ≤ n) : (G.d:ℝ) ≤ height n ^ n := by
  have h := Fintype.card_le_of_injective _ G.distinct
  rw [Fintype.card_fin, Fintype.card_finset,Fintype.card_fin] at h
  have hm : G.m ≤ n := by have := G.size; omega
  calc
    _ ≤ (2:ℝ)^G.m := by exact_mod_cast h
    _ ≤ (2:ℝ)^n := pow_le_pow_right₀ (by norm_num) hm
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (hpos hn) _

theorem det_le (hn : 1 ≤ n) (s : Fin G.a → Bool) :
    ‖(G.small s).det‖ ≤ height n ^ (((5*C+7)*n)*G.d) := by
  have hH : 0 ≤ height n := le_trans (by norm_num) (hpos hn)
  have h : ‖(G.small s).det‖ ≤ (Fintype.card (Fin G.d)).factorial •
      (height n ^ ((5*C+6)*n)) ^ Fintype.card (Fin G.d) :=
    Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) (G.small_le hn s)
  rw [Fintype.card_fin,nsmul_eq_mul] at h
  refine h.trans ?_
  have hd : (G.d.factorial : ℝ) ≤ (height n ^ n)^G.d :=
    le_trans (by exact_mod_cast Nat.factorial_le_pow G.d)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (G.d_le hn) _)
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
  rw [← mul_pow, ← pow_add, ←pow_mul, show (n + (5*C+6)*n)*G.d = ((5*C+7)*n)*G.d by ring]

theorem value_le (hn : 1 ≤ n) :
    ‖G.value‖ ≤ height n ^ (((5*C+7)*(2*n))*G.count) := by
  have hH : 0 ≤ height n := le_trans (by norm_num) (hpos hn)
  have hr : ‖∏ s, ∏ i, rowFactor G.w G.v (G.I i) s‖ ≤ 1 := by
    rw [prod_comm,norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => rowFactor_le _ _ _
  have hdet := prod_le_prod₀ (s := univ) (fun s _ => norm_nonneg (G.small s).det)
    (fun s _ => G.det_le hn s)
  rw [prod_const,card_univ,← norm_prod] at hdet
  have hv : ‖∏ s, (G.table s).det‖ ≤
      (height n ^ (((5*C+7)*n)*G.d)) ^ Fintype.card (Fin G.a → Bool) := by
    simp only [table, Matrix.det_mul_column]
    rw [prod_mul_distrib,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans hdet
  rw [value,prod_pow,norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_
  rw [←pow_mul, ←pow_mul, count]
  exact le_of_eq (congrArg (fun k : ℕ => height n ^ k) (by ring))

end Block
end XXZ.Step60.Free
