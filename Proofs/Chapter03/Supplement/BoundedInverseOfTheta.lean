import FnEndCuts

/- Annals final 3.1(iii). Reverse the comparison in
AnnalsGibbs/GibbsWeight.factor_bound, using the actual products. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Growth
open Matrix Product Gibbs Gibbs.Bond
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1050000
variable {N : ℕ}

/-- Exponent of the intervals, including the case of a single site. -/
inductive Pieces (b z Δ : ℝ) : (n k : ℕ) → Physical n → Prop
  | whole (n : ℕ) : Pieces b z Δ n 0 (freeExponent b z Δ n)
  | cut {n d k l : ℕ} {A : Physical n} {B : Physical d} (o : Bool)
      (left : Pieces b z Δ n k A) (right : Pieces b z Δ d l B) :
      Pieces b z Δ (n+d) (1+(k+l)) (splitExponent o A B)

theorem pieces_exp {b z Δ : ℝ} {k : ℕ} {X : Physical N} (h : Pieces b z Δ N k X) :
    IsSelfAdjoint X ∧ FreePieces b z Δ false N k (NormedSpace.exp X) := by
  induction h with
  | whole n => exact ⟨free_self _ _ _ _,.whole _⟩
  | @cut n d k l A B o _ _ ha hb =>
    rw [exp_split]
    refine ⟨?_,.cut o ha.2 hb.2⟩
    have h1 : Aᴴ = A := ha.1
    have h2 : Bᴴ = B := hb.1
    change (splitExponent o A B)ᴴ = _
    simp only [splitExponent,conjTranspose_add,join_adjoint,conjTranspose_one,h1,h2]

theorem half_norm_of_order {H K : Physical N} (hh : IsSelfAdjoint H) (hk : IsSelfAdjoint K)
    {c : ℝ} (hc : 0 ≤ c) (h : NormedSpace.exp H ≤ (c:ℂ) • NormedSpace.exp K) :
    ‖half (-K) * half H‖ ≤ Real.sqrt c := by
  have he : half (-K) * half K = 1 := by simpa only [neg_neg] using half_inv (-K)
  have ht := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same (half (-K))
  rw [← half_sq hh,← half_sq hk] at ht
  have ht' : half (-K) * (half H * (half H)ᴴ) * (half (-K))ᴴ ≤
      half (-K) * ((c:ℂ) • (half K * (half K)ᴴ)) * (half (-K))ᴴ := by
    rw [Matrix.le_iff]
    simpa only [Matrix.mul_sub,Matrix.sub_mul] using ht
  have ht'' : half (-K) * half H * (half (-K) * half H)ᴴ ≤ c • (1 : Physical N) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (half H),
      ← Matrix.mul_assoc]
    refine ht'.trans_eq ?_
    rw [mul_smul_comm,smul_mul_assoc,← Matrix.mul_assoc,he,Matrix.one_mul,
      ← conjTranspose_mul,he,conjTranspose_one,Complex.coe_smul]
  rw [← Matrix.star_eq_conjTranspose, ← Algebra.algebraMap_eq_smul_one,
    ← CStarAlgebra.norm_le_iff_le_algebraMap _ hc (mul_star_self_nonneg _),
    CStarRing.norm_self_mul_star, ← sq] at ht''
  exact Real.le_sqrt_of_sq_le ht''

theorem theta_many (B : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b z Δ gL gR φ : ℝ, bound b z Δ gL gR ≤ B →
      ∀ (periodic : Bool) (n k : ℕ) (X : Physical n), Pieces b z Δ n k X →
        let H := exponent b z Δ gL gR φ periodic n
        let W := half (-X) * half H
        let Z := half (-H) * half X
        W * Z = 1 ∧ Z * W = 1 ∧ ‖W‖ ≤ Real.sqrt (c*C^k) ∧ ‖Z‖ ≤ Real.sqrt (c*C^k) := by
  obtain ⟨c,C,hc,hC,h⟩ := many_cuts B false
  refine ⟨c,C,hc,hC,?_⟩
  intro b z Δ gL gR φ hb periodic n k X hX H W Z
  obtain ⟨hk,hf⟩ := pieces_exp hX
  obtain ⟨h1,h2⟩ := h b z Δ gL gR φ hb periodic n k _ hf
  have hh : IsSelfAdjoint H := exponent_self _ _ _ _ _ _ _ _
  have ha (U V : Physical n) : half (-U) * half V * (half (-V) * half U) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (half V),half_inv,Matrix.one_mul]
    simpa only [neg_neg] using half_inv (-U)
  exact ⟨ha _ _,ha _ _,half_norm_of_order hh hk (by positivity) h1,
    half_norm_of_order hk hh (by positivity) h2⟩

#print axioms theta_many
end XXZ.AnnalsGibbs.Original.Growth
end
