import XXZ.Paper93BHSGaudin

/-! The zero weight words and the rectangular raising and lowering matrices. -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace XXZ.Paper93B.HS
open Step61.Site.Fusion.Spin.Pass

def sign (x : Bool) : ℂ := if x then 1 else -1

abbrev Words (ρ : Type) [Fintype ρ] :=
  {x : ρ → Bool // ∑ i, sign (x i) = 0}

variable {ρ : Type} [Fintype ρ]

private def reverseWords : Equiv.Perm (Words ρ) :=
  let f : Words ρ → Words ρ := fun x => ⟨fun i => !(x.val i), by
    have h (i : ρ) : sign (!x.val i) = -sign (x.val i) := by cases x.val i <;> simp [sign]
    simp only [h,sum_neg_distrib,x.property,neg_zero]⟩
  have hf : Function.Involutive f := fun x => Subtype.ext (by funext i; simp [f])
  ⟨f,f,hf,hf⟩

variable [DecidableEq ρ]

private theorem half (i : ρ) (b : Bool) (c : ℂ) :
    (∑ x : Words ρ, ‖if x.val i = b then c else (0:ℂ)‖^2) =
      (Fintype.card (Words ρ):ℝ)*‖c‖^2/2 := by
  let f (x : Words ρ) := ‖if x.val i = b then c else (0:ℂ)‖^2
  have e := Equiv.sum_comp reverseWords f
  have h (x : Words ρ) : f (reverseWords x) + f x = ‖c‖^2 := by
    change ‖if (!x.val i) = b then c else (0:ℂ)‖^2 + ‖if x.val i = b then c else (0:ℂ)‖^2 = _
    cases b <;> cases x.val i <;> simp
  have he := sum_congr (s₁:=univ) rfl (fun x _ => h x)
  rw [sum_add_distrib,e,sum_const,card_univ,nsmul_eq_mul] at he
  change (∑ x, f x) = _
  linarith

def toggle (x : ρ → Bool) (i j : ρ) : Bool := if j = i then !(x i) else x j

omit [Fintype ρ] in
theorem toggle_inj (x : ρ → Bool) : Function.Injective (toggle x) := by
  intro i j h
  by_contra hij
  have e := congrFun h i
  simp [toggle,hij] at e

def flip (b : Bool) (c : ρ → ℂ) : Matrix (ρ → Bool) (Words ρ) ℂ :=
  Matrix.of fun t x => ∑ i, if t = toggle x.val i then
    (if x.val i = b then c i else 0) else 0

private theorem flip_column (b : Bool) (c : ρ → ℂ) (x : Words ρ) :
    (∑ t, ‖flip b c t x‖^2) = ∑ i, ‖if x.val i = b then c i else (0:ℂ)‖^2 := by
  have h := toggle_inj x.val
  rw [← sum_subset (subset_univ (univ.image (toggle x.val))) ?_,sum_image h.injOn]
  · exact sum_congr rfl fun i _ => by simp [flip,h.eq_iff]
  intro t _ ht
  have hn (i : ρ) : t ≠ toggle x.val i := fun he => ht (mem_image.mpr ⟨i,mem_univ _,he.symm⟩)
  simp [flip,hn]

theorem flip_square (b : Bool) (c : ρ → ℂ) :
    square (flip b c) = (Fintype.card (Words ρ):ℝ)*(∑ i, ‖c i‖^2)/2 := by
  rw [square,sum_comm]
  simp only [flip_column]
  rw [sum_comm]
  rw [mul_sum,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun i _ => (half i b (c i)).trans (div_eq_mul_inv _ _)

theorem transpose_flip_square (b : Bool) (c : ρ → ℂ) :
    square (flip b c)ᵀ = (Fintype.card (Words ρ):ℝ)*(∑ i, ‖c i‖^2)/2 := by
  rw [← flip_square b c]
  exact sum_comm

def spin (c : ρ → ℂ) : Operators (Words ρ) (ρ → Bool) where
  H := diagonal fun x => (∑ i, c i * sign (x.val i)) / 2
  EL := (flip true c)ᵀ
  ER := flip false c
  FL := (flip false c)ᵀ
  FR := flip true c
  E := flip false (fun _ => 1)

theorem spin_bounds (c : ρ → ℂ) {k : ℕ} (hn : Fintype.card ρ = 2*k)
    (hh : square (spin c).H ≤ (Fintype.card (Words ρ):ℝ)*(∑ i, ‖c i‖^2)/2) :
    Bounds (spin c) k (∑ i, ‖c i‖^2) := by
  refine ⟨hh,(transpose_flip_square true c).le,(flip_square false c).le,
    (transpose_flip_square false c).le,(flip_square true c).le,?_⟩
  rw [spin,flip_square]
  simp [hn]
  linarith

end XXZ.Paper93B.HS
end
