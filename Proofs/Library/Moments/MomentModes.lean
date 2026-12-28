import Mathlib
import XXZ.Step34MomentMoves

/-! Independence of the compression from the choice of basis inside
each degenerate energy eigenspace. Equal energies are compared exactly,
including coincidences between different mode occupation patterns. -/
noncomputable section
open Finset
namespace XXZ.Step34
open Step33
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def retain (E : ι → ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if E i = E j then A i j else 0

private lemma zero_unless_equal {E F : ι → ℝ} {U : Matrix ι ι ℝ}
    (hD : Matrix.diagonal E * U = U * Matrix.diagonal F) {i j : ι}
    (hne : E i ≠ F j) : U i j = 0 := by
  have h := congrArg (fun A => A i j) hD
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at h
  exact (mul_eq_zero.mp (show (E i - F j)*U i j = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hne)

theorem retain_intertwine {E F : ι → ℝ} {A B U : Matrix ι ι ℝ}
    (hD : Matrix.diagonal E * U = U * Matrix.diagonal F)
    (hA : A * U = U * B) : retain E A * U = U * retain F B := by
  ext i j
  calc
    _ = if E i = F j then (A * U) i j else 0 := by
      simp only [Matrix.mul_apply,retain,Matrix.of_apply]
      split
      · rename_i eq
        apply sum_congr rfl
        intro k _
        by_cases h : E k = F j
        · simp [eq,h]
        · rw [zero_unless_equal hD h,mul_zero,mul_zero]
      · rename_i ne
        apply sum_eq_zero
        intro k _
        by_cases h : E k = F j
        · simp [h,ne]
        · rw [zero_unless_equal hD h,mul_zero]
    _ = if E i = F j then (U * B) i j else 0 := by rw [hA]
    _ = _ := by
      symm
      simp only [Matrix.mul_apply,retain,Matrix.of_apply]
      split
      · rename_i eq
        apply sum_congr rfl
        intro k _
        by_cases h : E i = F k
        · simp [← h,eq]
        · rw [zero_unless_equal hD h,zero_mul,zero_mul]
      · rename_i ne
        apply sum_eq_zero
        intro k _
        by_cases h : E i = F k
        · simp [← h,ne]
        · rw [zero_unless_equal hD h,zero_mul]

private lemma change_frame {K W U V : Matrix ι ι ℝ} {E F : ι → ℝ}
    (hv : V.transpose * V = 1) (hu : U.transpose * U = 1)
    (kv : K * V = V * Matrix.diagonal E) (ku : K * U = U * Matrix.diagonal F) :
    retain E (V.transpose * W * V) * (V.transpose * U) =
      (V.transpose * U) * retain F (U.transpose * W * U) := by
  have hv' : V * V.transpose = 1 := mul_eq_one_comm.mp hv
  have hu' : U * U.transpose = 1 := mul_eq_one_comm.mp hu
  have back : Matrix.diagonal E * V.transpose = V.transpose * K := by
    calc
      _ = V.transpose * (V * Matrix.diagonal E) * V.transpose := by
        rw [← Matrix.mul_assoc V.transpose V,hv,one_mul]
      _ = _ := by rw [← kv,Matrix.mul_assoc,Matrix.mul_assoc K,hv',mul_one]
  apply retain_intertwine
  · rw [← Matrix.mul_assoc,back,Matrix.mul_assoc,ku,Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V V.transpose,hv',one_mul,
      ← Matrix.mul_assoc U U.transpose,hu',one_mul]

variable {n : ℕ} {b : LocalFamily n}

/-- Finite matrix input. In a free eigenbasis indexed by occupied pairs
and singles, the equal-energy matrix elements of W have the displayed
diagonal and exchange entries. This includes accidental degeneracies. -/
def FreeModes (K : Matrix (Word n) (Word n) ℝ) : Prop :=
  ∃ p : Pairing n, ∃ V : Matrix (Word n) (Word n) ℝ,
    V.transpose * V = 1 ∧ K * V = V * Matrix.diagonal (modeEnergy p) ∧
    ∀ i j, modeEnergy p i = modeEnergy p j →
      (V.transpose * Matrix.diagonal (fun w : Word n => (domainWallCount w : ℝ)) * V) i j =
        compression p (cosine n) i j + (if i = j then (n:ℝ) else 0)

theorem single_change (K : Matrix (Word n) (Word n) ℝ) (hm : FreeModes K) :
    ∃ p : Pairing n, ∀ (y : Word n → ℝ) (E : Word n → ℝ) (U : Matrix (Word n) (Word n) ℝ),
      U.transpose * U = 1 → K * U = U * Matrix.diagonal E →
      (∀ i j, E i = E j →
        (U.transpose * Matrix.diagonal (fun w : Word n => (domainWallCount w : ℝ)) * U) i j =
          if i = j then y j else 0) →
      ∃ X Z : Matrix (Word n) (Word n) ℝ, Z * X = 1 ∧ X * Z = 1 ∧
        Matrix.diagonal (fun w => y w - n) = X * compression p (cosine n) * Z := by
  obtain ⟨p,V,hv,kv,ev⟩ := hm
  refine ⟨p,?_⟩
  intro y E U hu ku eu
  have hv' : V * V.transpose = 1 := mul_eq_one_comm.mp hv
  have hu' : U * U.transpose = 1 := mul_eq_one_comm.mp hu
  let W := Matrix.diagonal (fun w : Word n => (domainWallCount w : ℝ))
  let D : Matrix (Word n) (Word n) ℝ := Matrix.diagonal (fun _ => (n:ℝ))
  let Y : Matrix (Word n) (Word n) ℝ := Matrix.diagonal y
  have me : retain (modeEnergy p) (V.transpose * W * V) = compression p (cosine n) + D := by
    ext i j
    by_cases h : modeEnergy p i = modeEnergy p j
    · simpa [retain,h,W,D,Matrix.diagonal] using ev i j h
    · have ne : i ≠ j := fun eq => h (congrArg _ eq)
      simp [retain,h,compression_zero h,D,Matrix.diagonal,ne]
  have us : retain E (U.transpose * W * U) = Y := by
    ext i j
    by_cases h : E i = E j
    · by_cases eq : i = j
      · subst i
        simpa [retain,W,Y] using eu j j rfl
      · simpa [retain,h,W,Y,Matrix.diagonal,eq] using eu i j h
    · have ne : i ≠ j := fun eq => h (congrArg _ eq)
      simp [retain,h,Y,Matrix.diagonal,ne]
  have eq := change_frame (W := W) hv hu kv ku
  rw [me,us] at eq
  let X := V.transpose * U
  let Z := U.transpose * V
  have zx : Z * X = 1 := by
    dsimp [Z,X]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc V V.transpose,hv',one_mul,hu]
  have xz : X * Z = 1 := mul_eq_one_comm.mp zx
  have dx : D * X = X * D := by
    ext i j
    unfold D
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
  have main : compression p (cosine n) * X = X * (Y - D) := by
    rw [mul_sub,← dx,eq_sub_iff_add_eq,← add_mul]
    exact eq
  refine ⟨Z,X,xz,zx,?_⟩
  rw [Matrix.mul_assoc,main,← Matrix.mul_assoc,zx,one_mul]
  ext i j
  by_cases h : i=j <;> simp [Y,D,h,Matrix.diagonal]

theorem free_of_frames (d : RealData n b) (K : Matrix (Word n) (Word n) ℝ)
    (hm : FreeModes K)
    (hs : ∀ side : Bool, ∃ e : Word n → ℝ, ∃ U : Matrix (Word n) (Word n) ℝ,
      U.transpose * U = 1 ∧ K * U = U * Matrix.diagonal e ∧
      ∀ i j, e i = e j →
        (U.transpose * Matrix.diagonal (fun w : Word n => (domainWallCount w : ℝ)) * U) i j =
          if i = j then d.slope (side,j) 0 else 0) : FreeSpectrum d := by
  obtain ⟨p,h⟩ := single_change K hm
  refine ⟨p,fun side => ?_⟩
  obtain ⟨E,U,hu,ku,eu⟩ := hs side
  exact h _ E U hu ku eu

end XXZ.Step34
