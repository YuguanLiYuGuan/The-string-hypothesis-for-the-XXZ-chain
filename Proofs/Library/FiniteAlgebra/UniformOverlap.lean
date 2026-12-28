import XXZ.PhaseThreeUniformTest
import XXZ.PhaseThreeUniformInput
import XXZ.PhaseThreeSamples

/-! For a single integer family, the Chebyshev projection bound is
uniform in every real specialization |X| ≥ 1. -/

noncomputable section
open Matrix Finset Filter Real
namespace XXZ.Step61.Fixed.Uniform
open Step33 Step34 Step37

variable {n : ℕ}

private theorem node_factor (n : ℕ) :
    2 * (m n:ℝ) + 1 ≤ exp (n:ℝ) := by
  have hm : (m n:ℝ) ≤ η^2 * (n:ℝ)^2 := Nat.floor_le (by positivity)
  unfold η at hm
  have he := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ((n:ℝ)/2)) 2
  rw [sq (exp _),← Real.exp_add,add_halves] at he
  exact le_trans (by linarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n]) he

private theorem normalized {v : Word n → ℝ} {x E : ℝ} (hx : x ≠ 0)
    (h : (hopping n + (x/2) • W n) *ᵥ v = E • v) :
    chain n (scale n*x⁻¹) (1/(2*x⁻¹)) *ᵥ v = (scale n * (E/x)) • v := by
  rw [chain, show 1/(2*x⁻¹) = x/2 by field_simp,smul_mulVec,h,smul_smul]
  congr 1
  ring

theorem small_of_nodes (hn : 2 ≤ n) {v e : Word n → ℝ}
    {y : Nodes n → ℝ} (nz : ∀ i, y i ≠ 0)
    (hint : ∀ P : Polynomial ℝ, P.natDegree ≤ m n → ∀ B : ℝ, 0 ≤ B →
      (∀ i, |P.eval (y i)| ≤ B) → ∀ t : ℝ, |t| ≤ 1 → |P.eval t| ≤ (2*(m n:ℝ)+1)*B)
    (hb : ∀ i, |test v e (y i)| ≤ exp (2*n))
    {x E : ℝ} (hx : 1 ≤ |x|) (hE : 0.499 * n ≤ |E/x|)
    (h : (hopping n + (x/2) • W n) *ᵥ v = E • v) :
    |v ⬝ᵥ e| ≤ exp (-γ * n ^ 2 + 4 * n) := by
  have hx0 := abs_pos.mp (zero_lt_one.trans_le hx)
  have hi : |x⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hx
  obtain ⟨P,hP,ht⟩ := test_poly v e
  have he := hint P hP (exp (2*n)) (exp_pos _).le (by
    intro i
    rw [ht _ (nz i)]
    exact hb i) _ hi
  rw [ht _ (inv_ne_zero hx0),test_eigen (normalized hx0 h),abs_mul] at he
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 499 / 498 ≤ |scale n * (E/x)| := by
    have hp : 0 < (0.498:ℝ)*n := by linarith
    rw [abs_mul,scale,abs_of_pos (inv_pos.mpr hp), le_inv_mul_iff₀ hp]
    linarith
  apply le_of_mul_le_mul_left _ (exp_pos (γ * n ^ 2 - 2))
  refine (((mul_le_mul_of_nonneg_right (cheb_ge n hs) (abs_nonneg _)).trans he).trans
    (mul_le_mul_of_nonneg_right (node_factor n) (exp_pos _).le)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem selection :
    ∀ᶠ n : ℕ in atTop, ∀ {b : ℕ} {ι : Type} [Fintype ι] (w : ι ↪ Word n),
      (∀ i, initial (w i)) →
      |(b : ℝ) - n / 4| ≤ (n : ℝ) ^ ((2 : ℝ) / 3) →
      Fintype.card ι = b.centralBinom →
      ∃ (k : ℕ) (e : Fin k → ι → ℤ),
        (1 - relativeLoss n) * b.centralBinom ≤ (k : ℝ) ∧
        LinearIndependent ℝ (fun i => realVector (e i)) ∧
        ∀ i, UniformInput (combination w (e i)) := by
  classical
  filter_upwards [eventually_ge_atTop 2,total_card,eventually_smallFamily] with n hn hc hf
  intro b ι _ w hw hb hd
  obtain ⟨y,hy,nz,hint⟩ := real_samples (m n)
  obtain ⟨k,e,hk,he⟩ := hf (projections w hw y) hb hd (hc y hy nz) (projections_le w hw y)
  refine ⟨k,e,hk,he.independent,fun i => ⟨?_,?_⟩⟩
  · intro s
    by_cases hs : ∃ l, w l = s
    · obtain ⟨l,rfl⟩ := hs
      have ha := he.entries i l
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with ha | ha | ha <;> simp [combination,realVector,ha]
    · push Not at hs
      simp [combination,hs]
  · intro x hx E v hE hv h
    exact small_of_nodes hn nz hint (node_bound (by omega) hy nz he i v hv) hx hE h

end XXZ.Step61.Fixed.Uniform
