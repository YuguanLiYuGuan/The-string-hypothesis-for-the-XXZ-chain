import AnnalsGibbs.Fusion
import StringsIX.GridIXApplication

/-! Reverse the finite sums Fᵢⱼ of the paper about the centre of a block
indexed by 0,…,t. Vertex labels and edge labels differ by one. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

open XXZ.AnnalsGibbs.Inversion
open scoped ComplexConjugate

variable {q h : ℕ → ℂ} {t i j : ℕ} {δ : ℝ}

structure Reflection (q h : ℕ → ℂ) (t : ℕ) : Prop where
  vertex : ∃ u : ℂ, u ≠ 0 ∧ ∀ i ≤ t+1, conj (q i) = u * q (t+1-i)
  edge : ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ i ≤ t, conj (h i) = v * h (t-i)

theorem Reflection.edge_norm (hr : Reflection q h t) (hi : i ≤ t) :
    ‖h i‖ = ‖h (t-i)‖ := by
  obtain ⟨v,hv,he⟩ := hr.edge
  rw [← Complex.norm_conj,he i hi,norm_mul,hv,one_mul]

theorem reverse_interval (g : ℕ → ℂ) (hij : i ≤ j) (hj : j ≤ t+1) :
    (∑ l ∈ Finset.Ico i j, g (t-l)) =
      ∑ l ∈ Finset.Ico (t+1-j) (t+1-i), g l := by
  apply Finset.sum_bij (fun l _ => t-l)
  · intro l hl
    rw [Finset.mem_Ico] at hl ⊢
    omega
  · intro x hx y hy he
    rw [Finset.mem_Ico] at hx hy
    omega
  · intro y hy
    rw [Finset.mem_Ico] at hy
    refine ⟨t-y,Finset.mem_Ico.mpr ?_,?_⟩ <;> omega
  intro _ _
  rfl

theorem Reflection.reversal (hr : Reflection q h t) (hij : i ≤ j) (hj : j ≤ t+1) :
    ‖F q h i j‖ = ‖F q h (t+1-j) (t+1-i)‖ := by
  obtain ⟨u,hu,hq⟩ := hr.vertex
  obtain ⟨v,hv,he⟩ := hr.edge
  have hs : conj (F q h i j) = v * F q h (t+1-j) (t+1-i) := by
    unfold F
    rw [map_mul,map_mul,hq i (hij.trans hj),hq j hj,map_sum,
      ← reverse_interval (fun l => h l / (q l * q (l+1))) hij hj]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_Ico] at hl
    rw [map_div₀,map_mul,hq l (by omega),hq (l+1) (by omega),he l (by omega),
      show t+1-l = t-l+1 by omega,show t+1-(l+1) = t-l by omega]
    rw [show u * q (t-l+1) * (u * q (t-l)) = u^2 * (q (t-l) * q (t-l+1)) by ring,
      ← mul_div_assoc,
      show u * q (t+1-i) * (u * q (t+1-j)) * (v * h (t-l)) =
        u^2 * (v * (q (t+1-j) * q (t+1-i)) * h (t-l)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hu)]
    ring
  rw [← Complex.norm_conj,hs,norm_mul,hv,one_mul]

def midProduct (q h : ℕ → ℂ) (i j : ℕ) :=
  F q h i j * F q h (i+1) (j+1) / (h i * h j)

theorem translate (q h : ℕ → ℂ) (k i j : ℕ) :
    F (fun s => q (k+s)) (fun s => h (k+s)) i j = F q h (k+i) (k+j) := by
  unfold F
  congr 1
  apply Finset.sum_bij (fun l _ => k+l)
  · intro l hl
    rw [Finset.mem_Ico] at hl ⊢
    omega
  · intro x _ y _ he
    omega
  · intro y hy
    rw [Finset.mem_Ico] at hy
    refine ⟨y-k,Finset.mem_Ico.mpr ?_,?_⟩ <;> omega
  intro l _
  simp only [Nat.add_assoc]

theorem midProduct_eq (q h : ℕ → ℂ) (hij : i ≤ j) :
    midProduct q h i j = normalized (fun s => q (i+s)) (fun s => h (i+s)) (j-i) := by
  simp only [normalized,midProduct,translate,Nat.add_zero,← Nat.add_assoc,Nat.add_sub_of_le hij]

theorem Reflection.mid (hr : Reflection q h (i+j)) (hij : i ≤ j) :
    ‖midProduct q h i j‖ = ‖F q h i j‖ ^ 2 / ‖h j‖ ^ 2 := by
  have hf := hr.reversal hij (by omega)
  rw [show i+j+1-j = i+1 by omega,show i+j+1-i = j+1 by omega] at hf
  have he := hr.edge_norm (show i ≤ i+j by omega)
  rw [Nat.add_sub_cancel_left] at he
  rw [midProduct,norm_div,norm_mul,norm_mul,← hf,he,sq,sq]

theorem Reflection.log_error (hr : Reflection q h (i+j)) (hij : i ≤ j)
    (hc : ‖midProduct q h i j - 1‖ ≤ δ) (hd : δ ≤ 1/2) :
    F q h i j ≠ 0 ∧ h j ≠ 0 ∧ |Real.log ‖F q h i j‖ - Real.log ‖h j‖| ≤ δ := by
  have hu : |‖midProduct q h i j‖ - 1| ≤ δ := by
    simpa using (abs_norm_sub_norm_le (midProduct q h i j) 1).trans hc
  rw [hr.mid hij] at hu
  have hp : 0 < ‖F q h i j‖ ^ 2 / ‖h j‖ ^ 2 := by linarith only [(abs_le.mp hu).1,hd]
  have hm : ‖F q h i j‖ ≠ 0 := by
    intro he
    simp [he] at hp
  have hn : ‖h j‖ ≠ 0 := by
    intro he
    simp [he] at hp
  have ht := log_near_one hu hd
  rw [Real.log_div (pow_ne_zero 2 hm) (pow_ne_zero 2 hn),Real.log_pow,Real.log_pow,
    ← mul_sub,abs_mul] at ht
  norm_num at ht
  exact ⟨norm_ne_zero_iff.mp hm,norm_ne_zero_iff.mp hn,by linarith only [ht]⟩

#print axioms XXZ.StringsIX.GridIX.Reflection.edge_norm
#print axioms XXZ.StringsIX.GridIX.reverse_interval
#print axioms XXZ.StringsIX.GridIX.Reflection.reversal
#print axioms XXZ.StringsIX.GridIX.translate
#print axioms XXZ.StringsIX.GridIX.midProduct_eq
#print axioms XXZ.StringsIX.GridIX.Reflection.mid
#print axioms XXZ.StringsIX.GridIX.Reflection.log_error
end XXZ.StringsIX.GridIX
end
