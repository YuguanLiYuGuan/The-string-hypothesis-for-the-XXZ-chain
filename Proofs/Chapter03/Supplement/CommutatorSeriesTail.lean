import AFWords

/- annals_final, thermal/03_gibbs.tex, eq:comm-tail.
   The power series bounds come from FnCountSeries. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Growth
open Finset Gibbs Product NormedSpace
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 1300000
variable {N : ℕ} {a b s : Finset ℤ} {T : ℤ → Physical N} {V : Physical N}
variable {J : ℝ} {d M : ℕ}

theorem deleted_layer (hb : b ⊆ a) (hJ : 0 ≤ J) (ht : ∀ i ∈ a, ‖T i‖ ≤ J)
    (hd : s.card ≤ d) (hm : (outer s).card ≤ M) (u : ℝ) (l : ℕ) :
    ‖layer a T s V u l - layer b T s V u l‖ ≤ row d M (2*J*|u|) ‖V‖ l := by
  have ha : Summable (coefficient a T s V u l) :=
    Summable.of_norm_bounded (sum_order d M _ _ l).summable (norm_coefficient hJ ht hd hm u l)
  have hc : Summable (coefficient b T s V u l) :=
    Summable.of_norm_bounded (sum_order d M _ _ l).summable
      (norm_coefficient hJ (fun i hi => ht i (hb hi)) hd hm u l)
  unfold layer
  rw [← ha.tsum_sub hc]
  apply tsum_of_norm_bounded (sum_order d M (2*J*|u|) ‖V‖ l)
  intro n
  simp only [coefficient, ← smul_sub, norm_smul, Real.norm_eq_abs,abs_div,abs_pow,Nat.abs_cast]
  have h : (countWords a T n l s V : ℝ) ≤ (number d M n l : ℝ) := by
    exact_mod_cast count_le hd hm n l (T := T) (a := a) (V := V)
  refine (mul_le_mul_of_nonneg_left (norm_deleted hb hJ ht n l) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ (2*J)^n * ‖V‖)) (by positivity : 0 ≤ |u|^n / (n.factorial : ℝ))).trans ?_
  rw [termBound,mul_pow (2*J)]
  apply le_of_eq
  simp only [div_eq_mul_inv]
  ac_rfl

theorem deleted_sum (hb : b ⊆ a) {ℓ : ℕ} (hk : keeps a b s ℓ)
    (h : localOn a T s V) (hr : separated a T)
    (hJ : 0 ≤ J) (ht : ∀ i ∈ a, ‖T i‖ ≤ J) (hd : s.card ≤ d) (hm : (outer s).card ≤ M)
    (u : ℝ) :
    ‖conjugate (∑ i ∈ a, T i) V u - conjugate (∑ i ∈ b, T i) V u‖ ≤
      remainderBound d M (2*J*|u|) ‖V‖ (ℓ+1) := by
  have hc : localOn b T s V := fun i hi => h i (hb hi)
  have hv : separated b T := fun i hi j hj => hr i (hb hi) j (hb hj)
  have hs := (hasSum_nat_add_iff' (ℓ+1)).mpr
    ((regroup h hr hJ ht u).sub (regroup hc hv hJ (fun i hi => ht i (hb hi)) u))
  have hz : ∑ l ∈ range (ℓ+1), (layer a T s V u l - layer b T s V u l) = 0 := by
    refine sum_eq_zero fun l hl => sub_eq_zero.mpr ?_
    have hl' := mem_range.mp hl
    have h1 : keeps a b s l := by
      rintro i hi ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
      exact hk i hi ⟨x,hx,by omega⟩ ⟨y,hy,by omega⟩
    apply tsum_congr
    intro n
    simp only [coefficient,retained hb h1]
  rw [hz,sub_zero] at hs
  have hg := (summable_nat_add_iff (ℓ+1)).mpr
    (sum_extensions d M (2*J*|u|) ‖V‖).summable
  exact hs.norm_le_of_bounded hg.hasSum (fun l => deleted_layer hb hJ ht hd hm u (l+(ℓ+1)))


def factorialSum (k d ℓ : ℕ) (x y : ℝ) : ℝ :=
  y * Real.exp (d*x) * ∑' i : ℕ,
    ((2*k:ℝ)*x*Real.exp x)^(i+ℓ) / ((i+ℓ).factorial : ℝ)

theorem sum_form (k d ℓ : ℕ) (x y : ℝ) :
    remainderBound d (2*k) x y ℓ = factorialSum k d ℓ x y := by
  rw [factorialSum, ← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [row,add_mul,Real.exp_add,Real.exp_nat_mul x (i+ℓ)]
  push_cast
  simp only [mul_pow,div_eq_mul_inv]
  ring

/-- Lemma 3.1(ii). Complex time is included in the local summands.
The deleted words start with ℓ+1 enlargements, with no extra factor two. -/
theorem comm_tail (k : ℕ) (f g : ℕ → ℤ)
    (hs : s = (range k).biUnion fun i => Icc (f i) (g i))
    (hb : b ⊆ a) {ℓ : ℕ} (hk : keeps a b s ℓ)
    (h : localOn a T s V) (hr : separated a T)
    (hJ : 0 ≤ J) (ht : ∀ i ∈ a, ‖T i‖ ≤ J) (τ : ℂ) :
    let d := ∑ i ∈ range k, (g i + 1 - f i).toNat
    let U := fun c : Finset ℤ =>
      exp (τ • ∑ i ∈ c, T i) * V * exp ((-τ) • ∑ i ∈ c, T i)
    ‖U a - U b‖ ≤ factorialSum k d (ℓ+1) (2*J*‖τ‖) ‖V‖ ∧
    ‖U a‖ ≤ factorialSum k d 0 (2*J*‖τ‖) ‖V‖ := by
  intro d U
  have hd : s.card ≤ d := hs.symm ▸ (intervals k f g).1
  have hm : (outer s).card ≤ 2*k := hs.symm ▸ (intervals k f g).2
  let S := fun i => τ • T i
  have hS : localOn a S s V := fun i hi hi' => (h i hi hi').smul_right τ
  have hT : separated a S := fun i hi j hj he => ((hr i hi j hj he).smul_left τ).smul_right τ
  have hj : 0 ≤ ‖τ‖*J := by positivity
  have ht' : ∀ i ∈ a, ‖S i‖ ≤ ‖τ‖*J := by
    intro i hi
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (ht i hi) (norm_nonneg τ))
  have hu (c : Finset ℤ) : U c = conjugate (∑ i ∈ c, S i) V (-1) := by
    simp only [U,S, ← Finset.smul_sum,conjugate,neg_smul,one_smul,neg_neg]
  have eq : 2*(‖τ‖*J)*|(-1:ℝ)| = 2*J*‖τ‖ := by rw [abs_neg,abs_one]; ring
  rw [hu,hu,← sum_form,← sum_form,← eq]
  refine ⟨deleted_sum hb hk hS hT hj ht' hd hm _,?_⟩
  rw [remainderBound]
  simp only [Nat.add_zero, (sum_extensions d (2*k) _ _).tsum_eq]
  exact norm_conjugate hS hT hj ht' hd hm _

#print axioms comm_tail
end XXZ.AnnalsGibbs.Original.Growth
end
