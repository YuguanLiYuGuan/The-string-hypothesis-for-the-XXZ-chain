import XXZ.PhaseThreeInput
import XXZ.Step37Alternant

/-! Step 61 rank, §§3–4. The input Eν has two consecutive degrees for
each repeated row of ν. We list the degrees from largest to smallest,
and put pairs (z,-z) before the fixed single nodes. -/
noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step61.Fixed.Double
open Step33 Step36 Step37

variable {n b : ℕ}

def d (hb : 2*b ≤ n) (v : Fin b.centralBinom) (i : Fin n) : ℕ :=
  (Input.site hb v i.rev).val

def points (hb : 2*b ≤ n) (y : Fin (n-2*b) → ℝ) (z : Fin b → ℝ) (i : Fin n) : ℝ :=
  if h : i.val < 2*b then
    (if i.val % 2 = 0 then 1 else -1) * z ⟨i.val / 2, by omega⟩
  else y ⟨i.val - 2*b, by omega⟩

def alt (r : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j : Fin n => (Chebyshev.S ℝ (r j : ℤ)).eval (x i)).det

def plus (hb : 2*b ≤ n) (i : Fin b) : Fin n := ⟨2*i.val, by omega⟩
def minus (hb : 2*b ≤ n) (i : Fin b) : Fin n := ⟨2*i.val+1, by omega⟩
def single (hb : 2*b ≤ n) (i : Fin (n-2*b)) : Fin n := ⟨2*b+i.val, by omega⟩

variable (hb : 2*b ≤ n) (y : Fin (n-2*b) → ℝ)

@[simp] theorem points_plus (z : Fin b → ℝ) (i : Fin b) :
    points hb y z (plus hb i) = z i := by
  rw [points, dite_eq_left (show (plus hb i).val < 2*b by simp only [plus]; omega)]
  have he : (⟨(plus hb i).val / 2, by simp only [plus]; omega⟩ : Fin b) = i := by
    apply Fin.ext; simp only [plus]; omega
  rw [he, ite_eq_left (show (plus hb i).val % 2 = 0 by simp only [plus]; omega), one_mul]

@[simp] theorem points_minus (z : Fin b → ℝ) (i : Fin b) :
    points hb y z (minus hb i) = -z i := by
  rw [points, dite_eq_left (show (minus hb i).val < 2*b by simp only [minus]; omega)]
  have he : (⟨(minus hb i).val / 2, by simp only [minus]; omega⟩ : Fin b) = i := by
    apply Fin.ext; simp only [minus]; omega
  rw [he, ite_eq_right (show (minus hb i).val % 2 ≠ 0 by simp only [minus]; omega), neg_one_mul]

@[simp] theorem points_single (z : Fin b → ℝ) (i : Fin (n-2*b)) :
    points hb y z (single hb i) = y i := by
  rw [points, dite_eq_right (show ¬ (single hb i).val < 2*b by simp only [single]; omega)]
  congr 1
  apply Fin.ext
  simp only [single]
  omega

theorem indices (j : Fin n) : (∃ i, j = plus hb i) ∨ (∃ i, j = minus hb i) ∨
    (∃ i, j = single hb i) := by
  by_cases hj : j.val < 2*b
  · by_cases he : j.val % 2 = 0
    · exact .inl ⟨⟨j.val / 2, by omega⟩, Fin.ext (by simp only [plus]; omega)⟩
    · exact .inr (.inl ⟨⟨j.val / 2, by omega⟩, Fin.ext (by simp only [minus]; omega)⟩)
  · exact .inr (.inr ⟨⟨j.val-2*b, by omega⟩, Fin.ext (by simp only [single]; omega)⟩)

theorem points_injective (Z : Finset ℝ) (hy : Function.Injective y)
    (_hyp : ∀ i j, y i ≠ -y j) (hZp : ∀ r ∈ Z, ∀ t ∈ Z, r ≠ -t)
    (hdis : ∀ r ∈ Z, ∀ i, y i ≠ r ∧ y i ≠ -r)
    (z : Fin b → ℝ) (hz : Function.Injective z) (hz' : ∀ i, z i ∈ Z) :
    Function.Injective (points hb y z) := by
  intro i j hij
  rcases indices hb i with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩ <;>
    rcases indices hb j with ⟨l,rfl⟩ | ⟨l,rfl⟩ | ⟨l,rfl⟩ <;>
    simp only [points_plus,points_minus,points_single,neg_inj] at hij
  · exact congrArg _ (hz hij)
  · exact (hZp _ (hz' k) _ (hz' l) hij).elim
  · exact ((hdis _ (hz' k) l).1 hij.symm).elim
  · exact (hZp _ (hz' l) _ (hz' k) hij.symm).elim
  · exact congrArg _ (hz hij)
  · exact ((hdis _ (hz' k) l).2 hij.symm).elim
  · exact ((hdis _ (hz' l) k).1 hij).elim
  · exact ((hdis _ (hz' l) k).2 hij).elim
  · exact congrArg _ (hy hij)

theorem d_lt (v : Fin b.centralBinom) (i : Fin n) : d hb v i < n+b := by
  unfold d Input.site
  split_ifs <;> dsimp <;> omega

theorem d_injective : Function.Injective (d hb) := by
  intro v w he
  have hs : Input.site hb v = Input.site hb w := by
    funext i
    apply Fin.ext
    simpa only [d,Fin.rev_rev] using congrFun he i.rev
  apply Input.W_injective hb
  exact Subtype.ext (congrArg (fun f : Fin n → Fin (2*n) => univ.image f) hs)

structure Degrees (b : ℕ) (r : Fin n → ℕ) : Prop where
  anti : StrictAnti r
  pair : ∀ i j : Fin n, i.val < 2*b → i.val % 2 = 0 → j.val = i.val + 1 → r i = r j + 1
  tail : ∀ i : Fin n, 2*b ≤ i.val → r i + i.val + 1 = n

theorem d_degrees (v : Fin b.centralBinom) : Degrees b (d hb v) := by
  refine ⟨fun _ _ h => Input.site_strictMono hb v (Fin.rev_lt_rev.mpr h), ?_, ?_⟩
  · intro i j hi he hj
    let k : Fin b := ⟨b - 1 - i.val/2, by omega⟩
    have hi' : i.rev = Input.pairIndex hb k 1 := by
      apply Fin.ext
      simp only [Fin.val_rev,Input.pairIndex,k,Fin.val_one]
      omega
    have hj' : j.rev = Input.pairIndex hb k 0 := by
      apply Fin.ext
      simp only [Fin.val_rev,Input.pairIndex,k,Fin.val_zero]
      omega
    rw [d, d, hi', hj', Input.site_pair, Input.site_pair]
    simp
  · intro i hi
    have hi' : i.rev.val < n - 2*b := by rw [Fin.val_rev]; omega
    rw [d, Input.site, dite_eq_left hi']
    simp only [Fin.val_rev]
    omega

end XXZ.Step61.Fixed.Double
