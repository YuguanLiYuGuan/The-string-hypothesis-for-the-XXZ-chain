import XXZ.PhaseFourSiteFusionIdentity

/-! Step65_station §1.1, diagonal boundary factors in formula
(5). Only the product of the two diagonal entries is bounded.
Along a contributing spin path the two auxiliary indices differ
by at most the physical length L. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion
variable {M k l L : ℕ} {c : ℕ → ℂ} {K : ℝ}

def leftD (c : ℕ → ℂ) (M l : ℕ) := ∏ j ∈ range l, c j / c (M-1-j)
def rightD (c : ℕ → ℂ) (M k : ℕ) := ∏ j ∈ range k, c (M-j) / c (j+1)

theorem leftD_succ (c : ℕ → ℂ) (M l : ℕ) :
    leftD c M (l+1) = leftD c M l * (c l / c (M-1-l)) := prod_range_succ _ _

theorem rightD_succ (c : ℕ → ℂ) (M k : ℕ) :
    rightD c M (k+1) = rightD c M k * (c (M-k) / c (k+1)) := prod_range_succ _ _

theorem diagonalD (hc : ∀ j ≤ M, c j ≠ 0) (hk : k ≤ M) :
    leftD c M k * rightD c M k = c 0*c M/(c k*c (M-k)) := by
  induction k with
  | zero => simp [leftD,rightD,hc 0 (by omega),hc M le_rfl]
  | succ k ih =>
    have h := hc k (by omega)
    have g := hc (M-k) (by omega)
    have h' := hc (k+1) hk
    have g' := hc (M-(k+1)) (by omega)
    rw [leftD_succ,rightD_succ,mul_mul_mul_comm,ih (by omega),
      show M-1-k = M-(k+1) by omega]
    field_simp

structure Ratios (c : ℕ → ℂ) (M : ℕ) (K : ℝ) : Prop where
  pos : 1 ≤ K
  regular : ∀ j ≤ M, c j ≠ 0
  bound : ∀ i ≤ M, ∀ j ≤ M, ‖c i / c j‖ ≤ K

theorem Ratios.same (h : Ratios c M K) (hk : k ≤ M) :
    ‖leftD c M k * rightD c M k‖ ≤ K^2 := by
  rw [diagonalD h.regular hk,mul_div_mul_comm,norm_mul,pow_two]
  exact mul_le_mul (h.bound _ (by omega) _ hk) (h.bound M le_rfl _ (by omega))
    (norm_nonneg _) (zero_le_one.trans h.pos)

theorem Ratios.up (h : Ratios c M K) (hk : k ≤ M) (a : ℕ) (ha : k+a ≤ M) :
    ‖leftD c M (k+a) * rightD c M k‖ ≤ K^(2+a) ∧
    ‖leftD c M k * rightD c M (k+a)‖ ≤ K^(2+a) := by
  induction a with
  | zero => exact ⟨h.same hk,h.same hk⟩
  | succ a ih =>
    have hi := ih (by omega)
    rw [←Nat.add_assoc,←Nat.add_assoc,leftD_succ,rightD_succ,
      mul_right_comm (leftD _ _ (k+a)),←mul_assoc (leftD _ _ k),norm_mul (leftD _ _ (k+a) * rightD _ _ k),norm_mul (leftD _ _ k * rightD _ _ (k+a)),pow_succ]
    exact ⟨mul_le_mul hi.1 (h.bound _ (by omega) _ (by omega)) (norm_nonneg _)
      (pow_nonneg (zero_le_one.trans h.pos) _),
      mul_le_mul hi.2 (h.bound _ (by omega) _ (by omega)) (norm_nonneg _)
      (pow_nonneg (zero_le_one.trans h.pos) _)⟩

theorem Ratios.product (h : Ratios c M K) (hk : k ≤ M) (hl : l ≤ M)
    (h₁ : k ≤ l+L) (h₂ : l ≤ k+L) :
    ‖leftD c M l * rightD c M k‖ ≤ K^(2+L) := by
  rcases le_total k l with hkl|hlk
  · have he := (h.up hk (l-k) (by omega)).1
    rw [Nat.add_sub_of_le hkl] at he
    exact he.trans (pow_le_pow_right₀ h.pos (by omega))
  have he := (h.up hl (k-l) (by omega)).2
  rw [Nat.add_sub_of_le hlk] at he
  exact he.trans (pow_le_pow_right₀ h.pos (by omega))

end XXZ.Step61.Site.Fusion

end

/-! Step60_literature (4) and step65_station §1.1. The auxiliary
coordinate is the number of down spins in the symmetric tensor.
After cancelling the common scalar factors, only two incoming
amplitudes can contribute at each local gate. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion
open Bethe

abbrev Aux (I : Type) := ℕ → SpinAmplitudes I

variable {I : Type} [DecidableEq I] {M k L : ℕ} {η : ℂ} {v : I → ℂ}
  {f : Aux I} {K B : ℝ}

def gate (M : ℕ) (η a : ℂ) (i : I) (f : Aux I) : Aux I := fun l y =>
  if y i then
    sinh (a+l*η) * f l y +
      if l < M then sinh ((M-l:ℕ)*η) * f (l+1) (Function.update y i false) else 0
  else
    sinh (a+(M-l:ℕ)*η) * f l y +
      if 0 < l then sinh (l*η) * f (l-1) (Function.update y i true) else 0

def pass (M : ℕ) (η : ℂ) (v : I → ℂ) : List I → Aux I → Aux I
  | [], f => f
  | i::is, f => gate M η (v i) i (pass M η v is f)

def Control (M : ℕ) (f : Aux I) (B : ℝ) :=
  ∀ l ≤ M, ∀ y, ‖f l y‖ ≤ B

def Supported (M k L : ℕ) (f : Aux I) :=
  ∀ l ≤ M, ∀ y, f l y ≠ 0 → l ≤ k+L ∧ k ≤ l+L

structure Weights (M : ℕ) (η : ℂ) (v : I → ℂ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  on : ∀ i, ∀ j ≤ M, ‖sinh (v i+j*η)‖ ≤ K
  off : ∀ j ≤ M, ‖sinh (j*η)‖ ≤ K

theorem gate_bound (h : Weights M η v K) (hf : Control M f B) (hb : 0 ≤ B) (i : I) :
    Control M (gate M η (v i) i f) (2*K*B) := by
  intro l hl y
  have h₁ (a b : ℂ) (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ B) : ‖a*b‖ ≤ K*B := by
    rw [norm_mul]
    exact mul_le_mul ha hb (norm_nonneg _) h.nonneg
  have h₂ (a b : ℂ) (ha : ‖a‖ ≤ K*B) (hb : ‖b‖ ≤ K*B) : ‖a+b‖ ≤ 2*K*B :=
    (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  unfold gate
  split
  · apply h₂ _ _ (h₁ _ _ (h.on i l hl) (hf l hl y))
    split
    · exact h₁ _ _ (h.off _ (by omega)) (hf _ (by omega) _)
    simpa using mul_nonneg h.nonneg hb
  apply h₂ _ _ (h₁ _ _ (h.on i _ (by omega)) (hf l hl y))
  split
  · exact h₁ _ _ (h.off _ hl) (hf _ (by omega) _)
  simpa using mul_nonneg h.nonneg hb

theorem pass_bound (h : Weights M η v K) (hf : Control M f B) (hb : 0 ≤ B) (is : List I) :
    Control M (pass M η v is f) ((2*K)^is.length*B) := by
  induction is with
  | nil => simpa [pass] using hf
  | cons i is ih =>
    rw [pass,List.length_cons,pow_succ',mul_assoc]
    exact gate_bound h ih (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) h.nonneg) _) hb) i

theorem gate_support (hf : Supported M k L f) (η a : ℂ) (i : I) :
    Supported M k (L+1) (gate M η a i f) := by
  intro l hl y h
  by_contra hn
  have h₀ (j : ℕ) (hj : j ≤ M) (h₁ : j ≤ l+1) (h₂ : l ≤ j+1) (x) : f j x = 0 := by
    by_contra he
    have := hf j hj x he
    omega
  unfold gate at h
  rw [h₀ l hl (by omega) (by omega) y] at h
  split_ifs at h <;> simp only [mul_zero,zero_add,ne_eq,not_true_eq_false] at h
  · exact h (by rw [h₀ (l+1) (by omega) (by omega) (by omega),mul_zero])
  · exact h (by rw [h₀ (l-1) (by omega) (by omega) (by omega),mul_zero])

theorem pass_support (hf : Supported M k 0 f) (η : ℂ) (v : I → ℂ) (is : List I) :
    Supported M k is.length (pass M η v is f) := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact gate_support ih η _ i

end XXZ.Step61.Site.Fusion

end

/-! Step65_station §1.1, double row in formula (5). The first pass
acts with shifts +θᵢ, in the opposite order to the final pass with
shifts −θᵢ, as in inhomogeneousSpinRow. Since the auxiliary end
index equals the initial one, move its diagonal entry inside the
return pass before applying the estimate for the boundary product. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion
open Bethe Step37 Step33

variable {n M k : ℕ} {η u : ℂ} {θ : FcSite n} {K : ℝ}

def ket (k : ℕ) (t : Word n) : Aux (Fin (2*n)) :=
  fun l x => if l = k then basisAmplitude t x else 0

theorem ket_bound (k M : ℕ) (t : Word n) : Control M (ket k t) 1 := by
  intro l _ x
  unfold ket basisAmplitude
  split_ifs <;> simp

theorem ket_support (k M : ℕ) (t : Word n) : Supported M k 0 (ket k t) := by
  intro l _ x hx
  by_cases e : l = k
  · simp [e]
  simp [ket,e] at hx

def order (L : ℕ) := List.ofFn (id : Fin L → Fin L)
def cshift (η u : ℂ) (j : ℕ) := cosh (shift η u j)
def middle (M : ℕ) (η u : ℂ) (θ : FcSite n) (k : ℕ) (t : Word n) : Aux (Fin (2*n)) :=
  fun l y => leftD (cshift η u) M l * rightD (cshift η u) M k *
    pass M η (fun i => u+θ i) (order (2*n)).reverse (ket k t) l y

def auxTrace (M : ℕ) (η u : ℂ) (θ : FcSite n) : FcMat n :=
  fun s t => ∑ k : Fin (M+1),
    pass M η (fun i => u-θ i) (order (2*n)) (middle M η u θ k t) k (sectorBits s)

def amplitude (M : ℕ) (η u : ℂ) (θ : FcSite n) : FcMat n :=
  (weight η u * (sinh (2*u+M*η) * cosh u / (sinh (2*u) * cshift η u M))) • auxTrace M η u θ

theorem middle_bound (h : Ratios (cshift η u) M K)
    (h₁ : Weights M η (fun i => u+θ i) K) (hk : k ≤ M) (t : Word n) :
    Control M (middle M η u θ k t) (K^(2+2*n)*((2*K)^(2*n)*1)) := by
  intro l hl y
  have hp := pass_bound h₁ (ket_bound k M t) (by norm_num) (order (2*n)).reverse l hl y
  have hq := pass_support (ket_support k M t) η (fun i => u+θ i) (order (2*n)).reverse l hl y
  rw [List.length_reverse,show (order (2*n)).length = 2*n by simp [order]] at hp hq
  unfold middle
  rw [norm_mul]
  by_cases hf : pass M η (fun i => u+θ i) (order (2*n)).reverse (ket k t) l y = 0
  · rw [hf,norm_zero,mul_zero]
    have := h₁.nonneg
    positivity
  exact mul_le_mul (h.product hk hl (hq hf).2 (hq hf).1) hp (norm_nonneg _)
    (pow_nonneg h₁.nonneg _)

theorem trace_bound (h : Ratios (cshift η u) M K)
    (h₁ : Weights M η (fun i => u+θ i) K) (h₂ : Weights M η (fun i => u-θ i) K)
    (s t : Word n) :
    ‖auxTrace M η u θ s t‖ ≤ (M+1:ℝ) * ((2*K)^(2*n)*(K^(2+2*n)*((2*K)^(2*n)*1))) := by
  have := h₁.nonneg
  unfold auxTrace
  apply (norm_sum_le _ _).trans
  have he : (M+1:ℝ) * ((2*K)^(2*n)*(K^(2+2*n)*((2*K)^(2*n)*1))) =
      ∑ _k : Fin (M+1), (2*K)^(2*n)*(K^(2+2*n)*((2*K)^(2*n)*1)) := by simp
  rw [he]
  refine sum_le_sum ?_
  intro k _
  have hk : k.val ≤ M := Nat.le_of_lt_succ k.isLt
  have hp := pass_bound h₂ (middle_bound h h₁ hk t) (by positivity)
    (order (2*n)) k hk (sectorBits s)
  rw [show (order (2*n)).length = 2*n by simp [order]] at hp
  exact hp

end XXZ.Step61.Site.Fusion

end

