import XXZ.PhaseThreeAnchorGap
import XXZ.PhaseThreeAnchorBound
import XXZ.PhaseThreeGridRead

/-! Real readings required for the upper bound in step 60 values (1).
Only limits on one common sequence are needed. No count of columns with
a prescribed shape, determinant or non-vanishing of a test is an input. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor
open Step33 Step37 Comparison

def gridSize {L : ℕ} (m : Shape L) (j : Fin L) := m j + 2 * H m j
def evenRow {L : ℕ} (j : Fin L) : Bool := decide ((j.val + 1) % 2 = 0)

theorem size_le {L : ℕ} {m : Shape L} (hm : mass m = L) (j : Fin L) :
    gridSize m j ≤ 2*L ∧ H m j ≤ L := by
  have he : m j ≤ col m j := by
    simpa only [le_refl,ite_true,col] using
      single_le_sum (f := fun i => if j ≤ i then m i else 0) (fun i _ => Nat.zero_le _)
        (mem_univ j)
  have ha : col m j + H m j ≤ mass m := by
    rw [mass,← add_sum_erase _ _ (mem_univ j),H,← add_sum_erase _ _ (mem_univ j)]
    simp only [lt_self_iff_false,ite_false,zero_add]
    apply Nat.add_le_add_left
    exact sum_le_sum fun i _ => by split <;> simp
  unfold gridSize
  omega

variable {n : ℕ}
local notation "I" => Word n
local notation "J" => Fin (2*n)

structure Labels (n : ℕ) where
  m : Word n → Shape (2*n)
  total : ∀ a, mass (m a) = 2*n
  parity : ∀ b j, evenRow j = true → 2 ∣ H (m b) j
  O : Word n → Fin (2*n) → Multiset ℂ
  B : Word n → Fin (2*n) → Polynomial ℂ
  card : ∀ a j, (O a j).card = m a j
  row : ∀ a j, 0 < m a j → Row (gridSize (m a) j) (evenRow j) (O a j) (B a j)
  const : ∀ a j, 0 < m a j → (occ (O a j)).eval 0 = 1
  even : ∀ a j, -1 ∈ O a j → evenRow j = true
  root : Word n → Fin (2*n) → ℂ
  square : ∀ a j, -1 ∈ O a j → (root a j)^2 = (B a j).eval (-1)/2
  bit : Word n → ℂ
  bit_sq : ∀ a, (bit a)^2 = ((4:ℂ)^n)^2
  separate : ∀ a b, m a = m b → O a = O b → (∀ j, -1 ∈ O a j → root a j = root b j) →
    bit a = bit b → a = b

def width (A : Labels n) (j : J) (a : I) := (H (A.m a) j:ℤ)
def half (A : Labels n) (j : J) (a : I) := ((H (A.m a) j / 2:ℕ):ℤ)

structure Readings (n : ℕ) extends Labels n where
  p : ℕ → Frame n
  small : Tendsto (fun k => (p k).q) atTop (𝓝 0)
  transfer : Fin (2*n) → Word n → Fin (4*(2*n)+1) → ℂ
  lifted : ∀ j i, Reads p (width toLabels j) (fun a => transfer j a i)
  values : ∀ j a, 0 < m a j → ∀ i, transfer j a i =
    Fused.shifted (B a j) (H (m a) j) ((i.val:ℤ)-↑(2*n:ℕ))
  signed : ∀ j, evenRow j = true → Reads p (half toLabels j) (fun b => root b j)
  globalSign : Reads p 0 bit

namespace Readings
variable (A : Readings n)

def point (a : I) (j : J) (y : ℂ) (b : I) :=
  ∑ i, readCoeff (2*n) (H (A.m a) j) y i * A.transfer j b i

theorem point_eq (a b : I) (j : J) (y : ℂ) (he : A.m b = A.m a) (hj : 0 < A.m a j) :
    A.point a j y b = (A.B b j).eval y := by
  have hb : 0 < A.m b j := by rwa [he]
  obtain ⟨hd,hH⟩ := size_le (A.total b) j
  have hB := (A.row b j hb).degree
  unfold point
  rw [← he]
  simp_rw [A.values j b hb]
  have := j.isLt
  exact sum_readCoeff y hH (by omega)

theorem point_test (a : I) (j : J) {y : ℂ} (hy : IsIntegral ℤ y) :
    Test A.p (width A.toLabels j) (A.point a j y) := by
  let f (i : Fin (4*(2*n)+1)) := readCoeff (2*n) (H (A.m a) j) y i • (fun b => A.transfer j b i)
  have hf (i) : Test A.p (width A.toLabels j) (f i) :=
    Lift.mul (readCoeff_integral _ _ hy i) (Lift.basic (A.lifted j i))
  have hs (s : Finset (Fin (4*(2*n)+1))) :
      Test A.p (width A.toLabels j) (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      have h0 : IsIntegral ℤ (0 : ℂ) := isIntegral_zero
      simpa using Lift.mul h0 (hf 0)
    | @insert i s hi ih => rw [sum_insert hi];exact Lift.add (hf i) ih
  convert hs univ using 1
  funext b
  simp [point,Finset.sum_apply,f]

end Readings
end XXZ.Step61.Fixed.Anchor

