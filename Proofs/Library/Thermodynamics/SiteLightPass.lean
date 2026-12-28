import XXZ.PhaseFourSiteLightHS

/-! Step 68, roots §2 and step 69 §7. A fixed physical pair
allows at most one outgoing auxiliary index. Consequently the
weighted Hilbert–Schmidt estimate iterates without a dimension
factor at each site. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step61.Site.Fusion.Spin.Pass
namespace Weight
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Process (ι : Type) := ∀ n, Word n → Word n → Matrix ι ι ℂ

def Sparse (A : Matrix ι ι ℂ) :=
  ∀ k, ∃ j, ∀ l, l≠j → A l k = 0

def mass {n : ℕ} (D : ι → ℝ) (S : Word n → Word n → Matrix ι ι ℂ) (k : ι) :=
  ∑ x, ∑ y, ∑ j, D j * ‖S x y j k‖^2

omit [DecidableEq ι] in
theorem mass_step {n : ℕ} (D : ι → ℝ) (S : Word n → Word n → Matrix ι ι ℂ)
    {A : Matrix ι ι ℂ} (h : Sparse A) (k : ι) :
    mass D (fun x y => S x y * A) k = ∑ i, mass D S i * ‖A i k‖^2 := by
  obtain ⟨i,hi⟩ := h k
  rw [Finset.sum_eq_single i]
  · simp only [mass,Finset.sum_mul]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply,Finset.sum_eq_single i]
    · rw [norm_mul,mul_pow,mul_assoc]
    · exact fun l _ hl => by rw [hi l hl,mul_zero]
    · simp
  · exact fun l _ hl => by simp [hi l hl]
  · simp

omit [DecidableEq ι] in
theorem mass_cons (D : ι → ℝ) (S : Process ι)
    {A : Bool → Bool → Matrix ι ι ℂ} (h : ∀ a b, Sparse (A a b))
    (hs : ∀ n (x y : Word n) (a b : Bool),
      S (n+1) (Fin.cons a x) (Fin.cons b y) = S n x y * A a b)
    (n : ℕ) (k : ι) :
    mass D (S (n+1)) k = ∑ a : Bool, ∑ b : Bool, ∑ i, mass D (S n) i * ‖A a b i k‖^2 := by
  have he (x : Word (n+1)) :
      (∑ y : Word (n+1), ∑ j, D j * ‖S (n+1) x y j k‖^2) =
      ∑ b : Bool, ∑ y : Word n, ∑ j, D j * ‖S (n+1) x (Fin.cons b y) j k‖^2 := by
    rw [←Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),Fintype.sum_prod_type]
    rfl
  unfold mass
  simp_rw [he]
  rw [←Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [Fin.consEquiv_apply,hs]
  exact mass_step D (S n) (h a b) k

theorem bound (D : ι → ℝ) (S : Process ι)
    {A : Bool → Bool → Matrix ι ι ℂ} (h : ∀ a b, Sparse (A a b))
    (h₀ : ∀ x y, S 0 x y = 1)
    (hs : ∀ n (x y : Word n) (a b : Bool),
      S (n+1) (Fin.cons a x) (Fin.cons b y) = S n x y * A a b)
    {R : ℝ} (hr : 0 ≤ R)
    (ht : ∀ k, (∑ a : Bool, ∑ b : Bool, ∑ i, D i * ‖A a b i k‖^2) ≤ R * D k)
    (n : ℕ) (k : ι) :
    mass D (S n) k ≤ R^n * D k := by
  induction n generalizing k with
  | zero => simp [mass,h₀,Matrix.one_apply,apply_ite]
  | succ n ih =>
    rw [mass_cons D S h hs,pow_succ,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht k) (pow_nonneg hr n))
    simp only [Finset.mul_sum,←mul_assoc]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (ih i) (sq_nonneg _)

omit [DecidableEq ι] in
theorem entry {n : ℕ} {D : ι → ℝ} (hd : ∀ i, 0 < D i)
    (S : Word n → Word n → Matrix ι ι ℂ) (j k : ι)
    {R : ℝ} (h : mass D S k ≤ R * D k) :
    square (Matrix.of (fun x y => S x y j k)) ≤ R * (D k / D j) := by
  rw [←mul_div_assoc,le_div_iff₀ (hd j),mul_comm]
  unfold square
  simp only [Matrix.of_apply,Finset.mul_sum]
  refine le_trans ?_ h
  unfold mass
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  exact single_le_sum (fun i _ => mul_nonneg (hd i).le (sq_nonneg ‖S x y i k‖)) (mem_univ j)

end Weight
end XXZ.Step61.Site.Fusion.Spin.Pass
end

