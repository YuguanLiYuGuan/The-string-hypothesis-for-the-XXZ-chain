import Mathlib
import XXZ.Step34MomentSigns
import Mathlib.LinearAlgebra.Matrix.Trace

/-! A bound for the free slopes conditional only on their identification
with the eigenvalues of the explicit compression matrix. The words here
specify occupied sine modes. The pairing puts mode j opposite h-j. -/
noncomputable section
open Finset
namespace XXZ.Step34
open Step33
variable {n : ℕ}

def nonsingletons (e : Pairing n) (w : Word n) : Finset (Fin n) :=
  univ.filter fun j => (e (j,true) ∈ w.val ↔ e (j,false) ∈ w.val)

/-- The diagonal element after subtraction of the mean wall number n. -/
def center (e : Pairing n) (x : Fin n → ℝ) (w : Word n) : ℝ :=
  -1/2 + 2/(2*(n:ℝ)+1) *
  ((signedSum e x univ w)^2 - (∑ j ∈ nonsingletons e w, (x j)^2) + (n:ℝ)/2)

private lemma sum_sq_bound (x : Fin n → ℝ) (hx : ∀ j, |x j| ≤ 1)
    (s : Finset (Fin n)) : (∑ j ∈ s, (x j)^2) ≤ (n:ℝ) := by
  calc
    _ ≤ ∑ _j ∈ s, (1:ℝ) := sum_le_sum (fun j _ => by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hx j) 2)
    _ ≤ (n:ℝ) := by
      have h := card_le_univ s
      simp only [Fintype.card_fin] at h
      simpa using (Nat.cast_le (α := ℝ) |>.mpr h)

private lemma center_estimate (N a S : ℝ) (hp : 0 < N) (lo : 0 ≤ S) (hi : S ≤ N) :
    (-1/2 + 2/(2*N+1) * (a^2 - S + N/2))^2 ≤ 2 + 2*a^4/N^2 := by
  have b : |-1/2 + 2/(2*N+1) * (a^2 - S + N/2)| ≤ 1 + a^2/N := by
    rw [abs_le]
    constructor
    · field_simp
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hi),mul_nonneg hp.le (sq_nonneg a)]
    · field_simp
      nlinarith [mul_nonneg hp.le lo]
  have h := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at h
  apply h.trans
  field_simp
  nlinarith [sq_nonneg (N-a^2)]

theorem center_sum (e : Pairing n) (x : Fin n → ℝ) (hn : 1 ≤ n)
    (hx : ∀ j, |x j| ≤ 1) : (∑ w, (center e x w)^2) ≤ 8 * dimR n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h4 := (signed_moments e x hx univ).2
  rw [card_univ,Fintype.card_fin] at h4
  calc
    _ ≤ ∑ w, (2 + 2*(signedSum e x univ w)^4 / (n:ℝ)^2) :=
      sum_le_sum (fun w _ => center_estimate _ _ _ hp
        (sum_nonneg fun j _ => sq_nonneg _) (sum_sq_bound x hx _))
    _ ≤ _ := by
      rw [sum_add_distrib,word_sum_const,← sum_div,← mul_sum]
      have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4
        (show (0:ℝ) ≤ 2 by norm_num)) (sq_nonneg (n:ℝ))
      apply le_trans (add_le_add le_rfl h)
      field_simp
      exact le_of_eq (by ring)

/-- Move a double pair from i to j. The conditions in Moves ensure that
both removals and both additions change the occupation. -/
def target (e : Pairing n) (w : Word n) (ij : Fin n × Fin n) : Finset (Fin (2*n)) :=
  insert (e (ij.2,false)) (insert (e (ij.2,true))
    ((w.val.erase (e (ij.1,true))).erase (e (ij.1,false))))

def Moves (e : Pairing n) (w v : Word n) (ij : Fin n × Fin n) : Prop :=
  (∀ b, e (ij.1,b) ∈ w.val) ∧ (∀ b, e (ij.2,b) ∉ w.val) ∧ v.val = target e w ij

def Neighbor (e : Pairing n) (w v : Word n) : Prop := ∃ ij, Moves e w v ij

open Classical in
def exchange (e : Pairing n) (x : Fin n → ℝ) (w v : Word n) : ℝ :=
  if h : Neighbor e w v then
    -(8/(2*(n:ℝ)+1)) * (x h.choose.1 * x h.choose.2)
  else 0

def compression (e : Pairing n) (x : Fin n → ℝ) : Matrix (Word n) (Word n) ℝ :=
  Matrix.of fun w v => if w = v then center e x w else exchange e x w v

open Classical in
private lemma neighbor_count (e : Pairing n) (w : Word n) :
    (univ.filter (Neighbor e w)).card ≤ n^2 := by
  classical
  let f (v : Word n) := v.val
  have hi : Function.Injective f := fun _ _ h => Subtype.ext h
  let g := target e w
  calc
    _ ≤ (univ.image g).card := by
      apply card_le_card_of_injOn f _ hi.injOn
      intro v hv
      obtain ⟨ij,hij⟩ := (mem_filter.mp hv).2
      exact mem_image.mpr ⟨ij,mem_univ _,hij.2.2.symm⟩
    _ ≤ _ := by simpa [sq] using card_image_le (s := univ) (f := g)

private lemma exchange_bound (e : Pairing n) (x : Fin n → ℝ) (hn : 1 ≤ n)
    (hx : ∀ j, |x j| ≤ 1) (w v : Word n) : |exchange e x w v| ≤ 4/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold exchange
  split
  · rename_i h
    rw [abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 8/(2*(n:ℝ)+1)),abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hx _) (hx _) (abs_nonneg _) zero_le_one) (by positivity))
    field_simp
    linarith
  · rw [abs_zero]
    positivity

private lemma exchange_row (e : Pairing n) (x : Fin n → ℝ) (hn : 1 ≤ n)
    (hx : ∀ j, |x j| ≤ 1) (w : Word n) :
    (∑ v, exchange e x w v * exchange e x v w) ≤ 16 := by
  classical
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ ∑ v, (if Neighbor e w v then (4/(n:ℝ))^2 else 0) := by
      apply sum_le_sum
      intro v _
      split
      · apply le_trans (le_abs_self _)
        rw [abs_mul,sq]
        exact mul_le_mul (exchange_bound e x hn hx _ _) (exchange_bound e x hn hx _ _)
          (abs_nonneg _) (by positivity)
      · rename_i h
        simp [exchange,h]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have hc : ((univ.filter (Neighbor e w)).card : ℝ) ≤ (n:ℝ)^2 := by
        exact_mod_cast neighbor_count e w
      apply le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      field_simp
      norm_num

theorem compression_trace (e : Pairing n) (x : Fin n → ℝ) (hn : 1 ≤ n)
    (hx : ∀ j, |x j| ≤ 1) :
    (compression e x * compression e x).trace ≤ 24 * dimR n := by
  simp only [Matrix.trace, Matrix.diag_apply]
  calc
    _ ≤ ∑ w, ((center e x w)^2 + 16) := by
      apply sum_le_sum
      intro w _
      rw [Matrix.mul_apply]
      apply le_trans _ (add_le_add le_rfl (exchange_row e x hn hx w))
      have ee : (center e x w)^2 = ∑ v : Word n, if w = v then (center e x w)^2 else 0 := by simp
      rw [ee]
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro v _
      by_cases h : w = v
      · subst v
        simp [compression,sq]
        exact mul_self_nonneg _
      · simp [compression,h,Ne.symm h]
    _ ≤ _ := by
      rw [sum_add_distrib,word_sum_const]
      linarith [center_sum e x hn hx]

def cosine (n : ℕ) (i : Fin n) : ℝ :=
  Real.cos (Real.pi * (i.val + 1) / (2*(n:ℝ)+1))

variable {b : LocalFamily n}

/-- Exact spectral identification required at z = 0. For each half-axis
the labelled slopes, with multiplicity, diagonalize the same centered
compression. Its identification in the sine basis and the perturbation
argument giving the slopes are separate mathematical inputs. -/
def FreeSpectrum (d : RealData n b) : Prop :=
  ∃ e : Pairing n, ∀ side : Bool,
    ∃ U V : Matrix (Word n) (Word n) ℝ, V * U = 1 ∧ U * V = 1 ∧
      Matrix.diagonal (fun w => d.slope (side,w) 0 - n) =
        U * compression e (cosine n) * V

theorem one_moment (hn : 1 ≤ n) (e : Pairing n) (g : Word n → ℝ)
    (h : ∃ U V : Matrix (Word n) (Word n) ℝ, V * U = 1 ∧ U * V = 1 ∧
      Matrix.diagonal (fun w => g w - n) = U * compression e (cosine n) * V) :
    (∑ w, (g w - n)^2) ≤ 24 * dimR n := by
    obtain ⟨U,V,vu,_,hd⟩ := h
    let A := compression e (cosine n)
    let y (w : Word n) := g w - n
    have eq : Matrix.diagonal y * Matrix.diagonal y = U * (A * A) * V := by
      rw [hd,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ V U,vu,
        Matrix.mul_one,Matrix.mul_assoc U]
    have ht := congrArg Matrix.trace eq
    rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Matrix.trace_mul_cycle,vu,
      Matrix.one_mul] at ht
    have hh : Matrix.trace (A * A) ≤ 24 * dimR n :=
      compression_trace e (cosine n) hn (fun _ => Real.abs_cos_le_one _)
    rw [← ht] at hh
    simpa [sq,y] using hh

theorem moment_of_free (d : RealData n b) (hn : 1 ≤ n) (h : FreeSpectrum d) :
    Moment d 24 := by
  obtain ⟨e,he⟩ := h
  have one (side : Bool) : (∑ w, (d.slope (side,w) 0 - n)^2) ≤ 24 * dimR n := by
    exact one_moment hn e (fun w => d.slope (side,w) 0) (he side)
  unfold Moment
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  linarith [one true,one false]

end XXZ.Step34
