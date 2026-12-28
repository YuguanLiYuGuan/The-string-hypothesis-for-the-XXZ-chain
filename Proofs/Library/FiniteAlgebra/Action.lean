import XXZ.PhaseThreePrepend
import XXZ.PhaseThreeFiltered

/-! A homogeneous expression of weight d gives a matrix of displacement
at most d whose top entries can be reproduced at every real parameter. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed.Alternant
open Step33 Step34 Step36 Step37
variable {n : ℕ}

def nodes (p : Pairing n) (w : Word n) := (singles p w).image (node p)

theorem nodes_zero (p : Pairing n) (w : Word n) : 0 ∉ nodes p w := by
  intro h
  obtain ⟨a,_,ha⟩ := mem_image.mp h
  exact node_ne_zero p a ha

theorem series_nodes (p : Pairing n) (w : Word n) :
    series (nodes p w) = nodeSeries p w := by
  rw [series,nodes,prod_image (node_injective p).injOn]
  rfl

theorem Hom.action {d : ℕ} {f : Func} (hf : Hom d f) (p : Pairing n) :
    ∃ T ∈ shifted n d, T * slaterMatrix p =
      slaterMatrix p * diagonal (fun w => f (nodes p w)) := by
  induction hf with
  | unit =>
    exact ⟨1, shifted_one n, by rw [one_mul,diagonal_one,mul_one]⟩
  | zero d =>
    exact ⟨0,zero_mem _,by rw [zero_mul,diagonal_zero,mul_zero]⟩
  | add _ _ ih ig =>
    obtain ⟨T,hT,ht⟩ := ih
    obtain ⟨U,hU,hu⟩ := ig
    refine ⟨T+U,add_mem hT hU,?_⟩
    rw [add_mul,ht,hu,← mul_add,← diagonal_add]
  | scale c _ ih =>
    obtain ⟨T,hT,ht⟩ := ih
    refine ⟨c • T,Submodule.smul_mem _ _ hT,?_⟩
    rw [Matrix.smul_mul,ht,← Matrix.mul_smul,← diagonal_smul]
    rfl
  | step i _ ih =>
    obtain ⟨T,hT,ht⟩ := ih
    obtain ⟨U,hU,hu⟩ := nodeSeries_action p i
    refine ⟨U*T,shifted_mul (shifted_coeff_span n i hU) hT,?_⟩
    rw [mul_assoc,ht,← mul_assoc,hu,mul_assoc,diagonal_mul_diagonal]
    simp only [coef,series_nodes]
  | congr _ he ih =>
    exact ih.imp fun _ ⟨ht,he'⟩ => ⟨ht,by rw [he',funext (fun w => he _ (nodes_zero p w))]⟩

end XXZ.Step61.Fixed.Alternant

