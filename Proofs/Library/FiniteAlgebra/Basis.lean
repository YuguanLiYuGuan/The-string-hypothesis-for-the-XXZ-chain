import XXZ.PhaseThreeSign
import XXZ.PhaseThreeAlternant
import XXZ.PhaseThreeAction
import XXZ.PhaseThreeInputColumn

/-! Step 61 rank, §3. Diagonal action in mode coordinates, before
passing to the input and output matrices of the window. -/
noncomputable section
open Finset Matrix
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36 Step37 Alternant
variable {n a : ℕ}

structure Operator (p : Pairing n) (q : Sign.Index n a) where
  F : Func
  T : Mat n
  mem : T ∈ shifted n (∑ i, Sign.degree q i)
  left : (slaterMatrix p)ᵀ * T =
    diagonal (fun w => F (nodes p w)) * (slaterMatrix p)ᵀ
  low : ∀ s : Finset ℝ, s.card+2 ≤ a → F s = 0
  top : ∀ x : Fin a → ℝ, Function.Injective x → F (univ.image x) =
    factor x * (Matrix.of fun i j => x i ^ Sign.degree q j).det

theorem operator_exists (p : Pairing n) (q : Sign.Index n a) : Nonempty (Operator p q) := by
  obtain ⟨f,hf,hz,ha⟩ := construct _ _ (Sign.degree_zero_last q)
  obtain ⟨T,hT,ht⟩ := hf.action p
  refine ⟨⟨f,T,hT,?_,hz,ha⟩⟩
  have h := slater_orthogonal p
  have hu := mul_eq_one_comm.mp h
  calc
    _ = ((slaterMatrix p)ᵀ*T) * (slaterMatrix p * (slaterMatrix p)ᵀ) := by rw [hu,mul_one]
    _ = _ := by rw [←mul_assoc, mul_assoc _ T, ht, ←mul_assoc, h, one_mul]

def op (p : Pairing n) (q : Sign.Index n a) := Classical.choice (operator_exists p q)

def Wcol (c : Input.Column n) := Input.W n c.1.val (Input.block_le c.1) c.2.2

def basis (p : Pairing n) : Matrix (Word n) (Input.Column n) ℝ :=
  Matrix.of fun s c => (op p c.2.1).T s (Wcol c)

def modes (p : Pairing n) : Matrix (Word n) (Input.Column n) ℝ :=
  Matrix.of fun w c => (op p c.2.1).F (nodes p w) * slaterMatrix p (Wcol c) w

theorem basis_modes (p : Pairing n) : (slaterMatrix p)ᵀ * basis p = modes p := by
  ext w c
  have e := congrArg (fun M : Mat n => M w (Wcol c)) (op p c.2.1).left
  rw [Matrix.diagonal_mul,Matrix.transpose_apply] at e
  exact e

theorem modes_tri (p : Pairing n) (w : Word n) (c : Input.Column n)
    (h : c.1.val < (doubles p w).card) : modes p w c = 0 := by
  have hs : (nodes p w).card + 2 ≤ n-2*c.1.val := by
    rw [nodes,card_image_of_injective _ (node_injective p)]
    have := card_decomp p w
    omega
  rw [modes,Matrix.of_apply,(op p c.2.1).low _ hs,zero_mul]

theorem basis_degree (p : Pairing n) (s : Word n) (c : Input.Column n)
    (h : Input.colDegree c < posSum s) : basis p s c = 0 :=
  (op p c.2.1).mem.1 s (Wcol c) h

end XXZ.Step61.Fixed

