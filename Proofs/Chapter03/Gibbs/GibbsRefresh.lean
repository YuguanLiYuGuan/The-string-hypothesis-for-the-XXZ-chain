import AnnalsGibbs.GibbsMiddle

/-! Section 3. The trace norm of the difference of the averaged and
original states controls every squared observable. We count exactly
L-d+1 intervals when d ≤ L. Mathlib4 v4.36.0 (Apache 2.0),
CFC.posPart_add_negPart and CFC.posPart_sub_negPart. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n d k : ℕ}

def traceNorm (X : Physical n) : ℝ := (CFC.abs X).trace.re

theorem traceNorm_nonneg (X : Physical n) : 0 ≤ traceNorm X :=
  (Complex.nonneg_iff.mp (CFC.abs_nonneg X).posSemidef.trace_nonneg).1

theorem trace_bound {X : Physical n} (hx : IsSelfAdjoint X) (A : Physical n) :
    (X * (Aᴴ * A)).trace.re ≤ traceNorm X * ‖A‖^2 := by
  have hp := trace_pos_mul (CFC.posPart_nonneg X) (sub_nonneg.mpr (star_bound A))
  have hm := trace_pos_mul (CFC.negPart_nonneg X) (posSemidef_conjTranspose_mul_self A).nonneg
  have ht := (Complex.nonneg_iff.mp (CFC.negPart_nonneg X).posSemidef.trace_nonneg).1
  have he : (X * (Aᴴ * A)).trace.re =
      (X⁺ * (Aᴴ * A)).trace.re - (X⁻ * (Aᴴ * A)).trace.re := by
    rw [← Complex.sub_re, ← trace_sub, ← Matrix.sub_mul, CFC.posPart_sub_negPart X hx]
  rw [he, traceNorm, ← CFC.posPart_add_negPart X hx, trace_add, Complex.add_re]
  simp only [Matrix.mul_sub, mul_smul_comm, Matrix.mul_one, trace_sub, trace_smul,
    Complex.real_smul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hp
  linarith [mul_nonneg ht (sq_nonneg ‖A‖)]

def interval (S : Product.State) (r : Bool) (d n : ℕ) (l : Fin (n-d+1)) : Physical n :=
  if h : l.val+d+(n-(l.val+d)) = n then
    h ▸ replaced S r l.val d (n-(l.val+d))
  else S n

theorem interval_bound (S A : Product.State) (r : Bool) (d : ℕ) {B : ℝ}
    (hb : ∀ l k, weighted (replaced S r l d k) (A (l+d+k)) ≤ B)
    (hn : d ≤ n) (l : Fin (n-d+1)) : weighted (interval S r d n l) (A n) ≤ B := by
  have he : l.val+d+(n-(l.val+d)) = n := by omega
  rw [interval, dite_eq_left he]
  have transport (a b : ℕ) (h : a = b) (X : Physical a) :
      weighted (h ▸ X) (A b) = weighted X (A a) := by subst b; rfl
  rw [transport _ _ he]
  exact hb _ _

def average (S : Product.State) (r : Bool) (d n : ℕ) : Physical n :=
  (((n-d+1 : ℕ):ℂ))⁻¹ • ∑ l : Fin (n-d+1),
    interval S r d n l * (interval S r d n l)ᴴ

def difference (S : Product.State) (r : Bool) (d n : ℕ) : Physical n :=
  S n * (S n)ᴴ - average S r d n

theorem difference_sa (S : Product.State) (r : Bool) (d n : ℕ) :
    IsSelfAdjoint (difference S r d n) := by
  simp [IsSelfAdjoint, difference, average, Matrix.star_eq_conjTranspose]

theorem average_bound (S A : Product.State) (r : Bool) (d : ℕ) {B : ℝ}
    (hb : ∀ l k, weighted (replaced S r l d k) (A (l+d+k)) ≤ B)
    (hn : d ≤ n) : (average S r d n * ((A n)ᴴ * A n)).trace.re ≤ B := by
  have hp : 0 < ((n-d+1 : ℕ) : ℝ) := by positivity
  have hu := sum_le_sum (s:=univ) (fun l _ => interval_bound S A r d hb hn l)
  simp only [weighted_trace, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  rw [average, smul_mul_assoc, trace_smul, smul_eq_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.ofReal_re, Finset.sum_mul, trace_sum, Complex.re_sum, inv_mul_le_iff₀ hp]
  exact hu

def deviation (S : Product.State) (d n : ℕ) :=
  max (traceNorm (difference S false d n)) (traceNorm (difference S true d n))

theorem refresh (S : Product.State) : Refresh S (replaced S) (deviation S) := by
  intro r A d _ B hb n hn
  have h := trace_bound (difference_sa S r d n) (A n)
  have he : traceNorm (difference S r d n) ≤ deviation S d n := by
    cases r
    · exact le_max_left _ _
    exact le_max_right _ _
  have hu := h.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  simp only [difference, Matrix.sub_mul, trace_sub, Complex.sub_re] at hu
  rw [weighted_trace]
  exact (sub_le_iff_le_add.mp hu).trans (add_le_add_right (average_bound S A r d hb hn) _)

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
  {ρ : Z → Product.State} {C : ℝ}

omit [CompactSpace Z] in
theorem free_of_traceNorm
    (hρ : ∀ n, Continuous fun z => ρ z n * (ρ z n)ᴴ)
    (hs : ∀ z n, (ρ z n * (ρ z n)ᴴ).trace.re = 1)
    (hC : 0 < C)
    (hcut : ∀ z r n d, ρ z (n+d) * (ρ z (n+d))ᴴ ≤
      (C:ℂ) • join r (ρ z n * (ρ z n)ᴴ) (ρ z d * (ρ z d)ᴴ))
    (ht : ∀ z r d, 0 < d → Tendsto (fun n => traceNorm (difference (ρ z) r d n))
      atTop (𝓝 0)) :
    Inversion.Reorder.Free ρ C := by
  refine ⟨hρ, hC, fun z => cut_of_order (hcut z), fun z =>
    ⟨_, _, middle (hs z), refresh _, ?_, fun d n =>
      (traceNorm_nonneg _).trans (le_max_left _ _)⟩⟩
  intro d hd
  unfold deviation
  simpa only [max_self] using (ht z false d hd).max (ht z true d hd)

#print axioms traceNorm_nonneg
#print axioms trace_bound
#print axioms interval_bound
#print axioms difference_sa
#print axioms average_bound
#print axioms refresh
#print axioms free_of_traceNorm
end XXZ.AnnalsGibbs.Gibbs
end
