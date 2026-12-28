import AnnalsGibbs.NormQuot

/-! Operator norm for a pass. Test the auxiliary matrix against a vector
depending on the input word. This includes entangled physical inputs.
The contraction is performed at the final site, before taking a trace.
Uses Mathlib Data/Fin/Tuple/Basic and Data/Matrix/Mul (Apache 2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

abbrev Mat (I : Type) := Matrix I I ℂ
def sn (x : Bits n) (a : Bool) : Bits (n+1) := Fin.snoc x a

theorem sn_sum {F : Type} [AddCommMonoid F] (f : Bits (n+1) → F) :
    ∑ x, f x = ∑ y : Bits n, ∑ a, f (sn y a) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (n+1) => Bool), Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

theorem word_sn (m : ℕ) (η v : ℂ) (x y : Bits n) (a b : Bool) :
    word m η v (sn x a) (sn y b) = site m η v a b ∘ₗ word m η v x y := by
  induction n with
  | zero => simp [word,sn]; rfl
  | succ n ih =>
    obtain ⟨⟨i,x⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective x
    obtain ⟨⟨j,y⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective y
    change word m η v (sn (Fin.cons i x) a) (sn (Fin.cons j y) b) =
      site m η v a b ∘ₗ word m η v (Fin.cons i x : Bits (n+1)) (Fin.cons j y)
    unfold sn
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons, word_cons, word_cons]
    rw [show word m η v (Fin.snoc x a : Bits (n+1)) (Fin.snoc y b) = _ from ih x y]
    rfl

def K (η v : ℂ) (a b : Bool) (G : EndSpace m) :=
  (scalar m η v)⁻¹ • localAction η v G a b

theorem action_sn (x y : Bits n) (a b : Bool) (G : EndSpace m) :
    action m η v (sn x a) (sn y b) G = K η v a b (action m η v x y G) := by
  unfold action
  rw [word_sn,LinearMap.comp_apply,pow_succ,_root_.mul_inv_rev,← smul_smul,←map_smul]
  rfl

def val (A : Mat I) (x y : I → ℂ) : ℂ := star x ⬝ᵥ A *ᵥ y
def stepVec (W : Bool → Bool → Mat I) (x : Bool → I → ℂ) (d : Bool) :=
  ∑ b, (W b d)ᴴ *ᵥ x b

omit [DecidableEq I] in
theorem step_id (W : Bool → Bool → Mat I) (A : Mat I) (x y : Bool → I → ℂ) :
    ∑ b, ∑ c, val (∑ d, W b d * A * (W c d)ᴴ) (x b) (y c) =
    ∑ d, val A (stepVec W x d) (stepVec W y d) := by
  simp only [val,stepVec,star_sum,sum_dotProduct,sum_mulVec,mulVec_sum,dotProduct_sum]
  conv_rhs => arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm (f:=fun d b => ∑ c, star ((W b d)ᴴ *ᵥ x b) ⬝ᵥ A *ᵥ ((W c d)ᴴ *ᵥ y c))]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
  rw [star_mulVec,conjTranspose_conjTranspose,←dotProduct_mulVec,mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

theorem step_energy {W : Bool → Bool → Mat I}
    (hu : ∀ b c, ∑ d, W b d * (W c d)ᴴ = if b=c then 1 else 0) (x : Bool → I → ℂ) :
    ∑ d, (val 1 (stepVec W x d) (stepVec W x d)).re = ∑ b, (val 1 (x b) (x b)).re := by
  rw [← Complex.re_sum, ← step_id]
  simp only [Matrix.mul_one,hu]
  simp [val]

#print axioms action_sn
#print axioms step_id
#print axioms step_energy
end XXZ.AnnalsGibbs.Product.PassNorm
end
