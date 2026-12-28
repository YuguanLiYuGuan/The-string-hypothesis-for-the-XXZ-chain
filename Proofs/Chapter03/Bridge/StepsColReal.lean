import Bridge.StepsColGap

/-!
The traces Tr W^L at zero displacements are real and positive (05_column.tex:47): "Continue both logarithms from their real
values at zero displacement."

`LogTrace` of `StepsColGap` continues log Λ and log Tr W^L from their principal values at zero displacements.  Λ(0) = 2cosh(z/2)
is real.  Here Tr W^L is proved to be real at zero displacements for L ≥ 1, so that it is positive and g_L(0) is its real
logarithm for L ≥ L₀ (`LogTrace.value`):

* `value_thermal`: n temperature pairs, where Tr W^L is the trace of e^{z(N-L/2)};
* `value_extra`: n temperature pairs and one extra pair with the centre u = x + iφ, if s(v - iφ) = εs(v) for all v with a sign ε.
  This holds for every weight if u is real (`value_real`) and for Δ = cos t if φ ∈ {0, π} (`value_sinh`); `value_rows` is the
  case of the rows of the table.

For the extra pair, conj [v + kη] = ε[v + (m+1-k)η] for v = (u - (m+1)η)/2 and 0 ≤ k ≤ m+1, [·] = s, because η is imaginary.
Complex conjugation therefore exchanges the two auxiliary spaces A and B of the local matrix K(0) at equal spins, with reversed
heights and signs (-ε)^{i+k} (`local_conj`).  The diagonal entries of the operator P_{D,L}(0; u) are traces of products of these
matrices and are real.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter Set
open scoped Topology Real Matrix ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open StringsIX StringsIX.QtmClose.Expansion StringsIX.Resonance
open Distinct.ColumnTrace Distinct.ColumnTrace.Charge.Grid
open AxPass
open Step61.Site.Fusion.Spin (depth opposite Pass.pair)
open Step61.Site.Fusion.Spin.MetricForm (Line.phase)
variable {W : Q.Weights} {n m : ℕ} {z : ℝ} {u v w ε : ℂ}

/-- The complex conjugate of the blocks of the L-operator of spin m/2, if conj [v + kη] = ε[w + (m-k)η] for 0 ≤ k ≤ m, ε = ±1: the
transposed block in the spin 1/2, with reversed heights and the sign ε(-ε)^{i+j}. -/
theorem block_conj (hε : ε * ε = 1) (hc : ∀ k ≤ m, conj (W.s (v + (k:ℂ)*W.η)) = ε * W.s (w + ((m-k:ℕ):ℂ)*W.η)) (a c : Bool)
    (i j : Fin (m+1)) : conj (blockF W.s m W.η v a c i j) =
      ε * ((-ε)^i.val * (-ε)^j.val) * blockF W.s m W.η w c a i.rev j.rev := by
  have h2 : ∀ k : ℕ, (-ε)^k * (-ε)^k = 1 := fun k => by rw [← mul_pow, neg_mul_neg, hε, one_pow]
  have h4 : ∀ k : ℕ, conj (W.s ((k:ℂ)*W.η)) = -W.s ((k:ℂ)*W.η) := fun k => by
    rw [← W.symm.real_s, map_mul, Complex.conj_natCast, W.symm.imaginary, mul_neg, W.symm.odd_s]
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have D : ∀ (k k' : ℕ) (P Q : Prop) [Decidable P] [Decidable Q], (P → i = j) → (P ↔ Q) → k ≤ m → k' = m-k →
      conj (W.s (v + (k:ℂ)*W.η)) * conj (if P then (1:ℂ) else 0) =
        ε * ((-ε)^i * (-ε)^j) * (W.s (w + (k':ℂ)*W.η) * if Q then 1 else 0) := by
    rintro k k' P Q _ _ h h' hk rfl
    by_cases hP : P
    · rw [ite_eq_left hP, ite_eq_left (h'.1 hP), h hP, h2, hc k hk, map_one, mul_one, mul_one, mul_one]
    · rw [ite_eq_right hP, ite_eq_right (h'.not.1 hP), map_zero, mul_zero, mul_zero, mul_zero]
  have O : ∀ (k k' : ℕ) (P Q : Prop) [Decidable P] [Decidable Q], (k ≠ 0 → P → i = j+1 ∨ j = i+1) → (k ≠ 0 → (P ↔ Q)) →
      k' = k → conj (W.s ((k:ℂ)*W.η)) * conj (if P then (1:ℂ) else 0) =
        ε * ((-ε)^i * (-ε)^j) * (W.s ((k':ℂ)*W.η) * if Q then 1 else 0) := by
    rintro k k' P Q _ _ h h' rfl
    rcases eq_or_ne k' 0 with rfl | hk
    · rw [Nat.cast_zero, zero_mul, W.zero, map_zero, zero_mul, zero_mul, mul_zero]
    by_cases hP : P
    · rw [ite_eq_left hP, ite_eq_left ((h' hk).1 hP), h4, map_one]
      rcases h hk hP with rfl | rfl
      · linear_combination W.s (k'*W.η) * ε * ε * h2 j + W.s (k'*W.η) * hε
      · linear_combination W.s (k'*W.η) * ε * ε * h2 i + W.s (k'*W.η) * hε
    · rw [ite_eq_right hP, ite_eq_right ((h' hk).not.1 hP), map_zero, mul_zero, mul_zero, mul_zero]
  cases a <;> cases c <;> simp only [blockF, locF, Matrix.of_apply, depth, opposite, Fin.rev, Prod.mk.injEq, Fin.mk.injEq,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_true, and_false, mul_zero, zero_add, add_zero, map_mul]
  · exact D _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  · exact O _ _ _ _ (by omega) (by omega) (by omega)
  · exact O _ _ _ _ (by omega) (by omega) (by omega)
  · exact D _ _ _ _ (by omega) (by omega) (by omega) (by omega)

/-- The complex conjugate of the local matrix K(0) at equal spins, if conj [v + kη] = ε[v + (m+1-k)η] for 0 ≤ k ≤ m+1: the two
auxiliary spaces are exchanged. -/
theorem local_conj (hε : ε * ε = 1) (hc : ∀ k ≤ m+1, conj (W.s (v + (k:ℂ)*W.η)) = ε * W.s (v + ((m+1-k:ℕ):ℂ)*W.η)) (a : Bool)
    (p q : Opp.Aux m) : conj (localF W.s m W.η v (a, a) 0 p q) = ((-ε)^p.1.val * (-ε)^p.2.val) * ((-ε)^q.1.val * (-ε)^q.2.val) *
      localF W.s m W.η v (a, a) 0 (p.2.rev, p.1.rev) (q.2.rev, q.1.rev) := by
  have h1 := block_conj (m := m) (v := v+W.η) (w := v) hε (fun k hk => by
    have h := hc (k+1) (by omega)
    rw [show m+1-(k+1) = m-k by omega] at h
    rw [← h]; congr 2; push_cast; ring) a
  have h2 := fun c => block_conj (m := m) (v := v) (w := v+W.η) hε (fun k hk => by
    rw [hc k (by omega), show m+1-k = (m-k)+1 by omega]; congr 2; push_cast; ring) c a
  have h3 : conj (scalarF W.s m W.η v) = scalarF W.s m W.η v := by
    have h4 := hc 0 (by omega)
    have h5 := hc (m+1) le_rfl
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.sub_zero, Nat.sub_self] at h4 h5
    rw [scalarF, map_mul, h4, h5]
    linear_combination W.s v * W.s (v + ((m+1:ℕ):ℂ)*W.η) * hε
  simp only [localF, Matrix.smul_apply, Matrix.sum_apply, Pass.pair, Matrix.of_apply, smul_eq_mul, map_mul, map_inv₀, map_sum,
    zero_div, add_zero, sub_zero, h1, h2, h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  linear_combination ((scalarF W.s m W.η v)⁻¹ * (-ε)^p.1.val * (-ε)^p.2.val * (-ε)^q.1.val * (-ε)^q.2.val *
    blockF W.s m W.η v c a p.1.rev q.1.rev * blockF W.s m W.η (v+W.η) a c p.2.rev q.2.rev) * hε

/-- The trace of a product of matrices with conj A(p,q) = d_p d_q A(σp, σq), d² = 1, σ a permutation, is real. -/
theorem sym_prod {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℂ} (σ : Equiv.Perm ι) (hd : ∀ p, d p * d p = 1)
    (l : List (Matrix ι ι ℂ)) (h : ∀ A ∈ l, ∀ p q, conj (A p q) = d p * d q * A (σ p) (σ q)) : (Matrix.trace l.prod).im = 0 := by
  have h1 : ∀ p q, conj (l.prod p q) = d p * d q * l.prod (σ p) (σ q) := by
    induction l with
    | nil =>
      intro p q
      rcases eq_or_ne p q with rfl | hpq
      · simp [hd]
      · simp [Matrix.one_apply_ne hpq, hpq]
    | cons A l ih =>
      intro p q
      rw [List.prod_cons, Matrix.mul_apply, Matrix.mul_apply, map_sum, Finset.mul_sum,
        ← Equiv.sum_comp σ fun r => d p * d q * (A (σ p) r * l.prod r (σ q))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, h A List.mem_cons_self, ih fun B hB => h B (List.mem_cons_of_mem _ hB)]
      linear_combination (d p * d q * A (σ p) (σ r) * l.prod (σ r) (σ q)) * hd r
  rw [← Complex.conj_eq_iff_im, Matrix.trace, map_sum, ← Equiv.sum_comp σ l.prod.diag]
  exact Finset.sum_congr rfl fun p _ => by rw [Matrix.diag_apply, h1, hd, one_mul]; rfl

/-- Tr(e^{z(N-L/2)} P) is real if the diagonal entries of P are real. -/
theorem weight_real {L : ℕ} {P : Matrix (Fin L → Bool) (Fin L → Bool) ℂ} (h : ∀ x, (P x x).im = 0) :
    (Matrix.trace (weightN L z * P)).im = 0 := by
  rw [weightN, Matrix.trace, Complex.im_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  have e : Complex.exp (z * (∑ j, ((x j).toNat : ℂ) - L/2)) = (Real.exp (z * (∑ j, ((x j).toNat : ℝ) - L/2)) : ℝ) := by
    push_cast; rfl
  rw [Matrix.diag_apply, Matrix.diagonal_mul, e, Complex.im_ofReal_mul, h, mul_zero]

/-- The diagonal entries of P_{m+1,L}(0; u) are real for a centre u with s(v - i Im u) = εs(v), ε = ±1. -/
theorem passP_real (hε : ε * ε = 1) (hu : ∀ x, W.s (x - u.im * Complex.I) = ε * W.s x) (L : ℕ) (x : Fin L → Bool) :
    (passP W m L u 0 x x).im = 0 := by
  have hc : ∀ k ≤ m+1, conj (W.s (AxisPair.par W m u + (k:ℂ)*W.η)) =
      ε * W.s (AxisPair.par W m u + ((m+1-k:ℕ):ℂ)*W.η) := fun k hk => by
    have h1 : conj u = u - 2 * (u.im * Complex.I) := by apply Complex.ext <;> simp; ring
    rw [← W.symm.real_s, ← hu, AxisPair.par, map_add, map_mul, map_div₀, map_sub, map_mul, Complex.conj_natCast,
      Complex.conj_natCast, W.symm.imaginary, h1, map_ofNat, Nat.cast_sub hk]
    congr 1; ring
  rw [passP_apply, back]
  refine sym_prod (d := fun p : Opp.Aux m => (-ε)^p.1.val * (-ε)^p.2.val)
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr Fin.revPerm Fin.revPerm)) (fun p => ?_) _ fun A hA p q => ?_
  · rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, neg_mul_neg, hε, one_pow, one_pow, one_mul]
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA
    exact local_conj hε hc (x j) p q

section value
variable {U : Set (Variables n)} {V : Set (Variables (n+1))} {γ : ℝ} {L₀ L : ℕ} {f : ℕ → Variables n → ℂ}
  {g : ℕ → Variables (n+1) → ℂ}

/-- **Real values at zero displacements for n temperature pairs** (05_column.tex:47): Tr W^L > 0, and the logarithm of Tr W^L in
`log_trace_thermal` has the real value log Tr W^L at β = 0. -/
theorem value_thermal (hW : Physical W) (hw : W.s W.η ≠ 0) {Λ : Variables n → ℂ}
    (H : LogTrace (fun β : Variables n => colM W (fun _ : Fin n => 1) z (fun _ => 0) fun i => 2 * W.s W.η * β i) Λ U γ L₀ f)
    (hL : L₀ ≤ L) : ∃ t : ℝ, 0 < t ∧ Matrix.trace
      (colM W (fun _ : Fin n => 1) z (fun _ => 0) (fun i => 2 * W.s W.η * (0 : Variables n) i) ^ L) = t ∧ f L 0 = Real.log t := by
  refine H.value hL ?_
  rw [← column_trace_thermal]
  simp only [Pi.zero_apply, mul_zero, passP_zero hW hw (H.first.trans hL), List.map_const', List.prod_replicate, one_pow]
  exact weight_real fun x => by rw [Matrix.one_apply_eq, Complex.one_im]

/-- **Real values at zero displacements for n temperature pairs and one extra pair** (05_column.tex:47) with a centre u such that
s(v - i Im u) = εs(v) for all v, ε = ±1: Tr W^L > 0, and the logarithm of Tr W^L in `log_trace_extra` has the real value
log Tr W^L at zero displacements. -/
theorem value_extra (hW : Physical W) (hw : W.s W.η ≠ 0) (hε : ε * ε = 1) (hu : ∀ x, W.s (x - u.im * Complex.I) = ε * W.s x)
    {Λ : Variables (n+1) → ℂ} (H : LogTrace (colM W (Extra.size n m) z (Extra.center n u)) Λ V γ L₀ g) (hL : L₀ ≤ L) :
    ∃ t : ℝ, 0 < t ∧ Matrix.trace (colM W (Extra.size n m) z (Extra.center n u) 0 ^ L) = t ∧ g L 0 = Real.log t := by
  refine H.value hL ?_
  have h := column_trace_extra W (z := z) (n := n) (m := m) 0 u 0 L
  rw [show ((0:ℂ), (0 : Fin n → ℂ)) = 0 from rfl, PairAxis.shiftG_zero] at h
  rw [← h]
  simp only [Pi.zero_apply, mul_zero, passP_zero hW hw (H.first.trans hL), List.map_const', List.prod_replicate, one_pow, one_mul]
  exact weight_real (passP_real hε hu L)

/-- **The same for a real centre** of the extra pair and every weight. -/
theorem value_real (hW : Physical W) (hw : W.s W.η ≠ 0) (hu : u.im = 0) {Λ : Variables (n+1) → ℂ}
    (H : LogTrace (colM W (Extra.size n m) z (Extra.center n u)) Λ V γ L₀ g) (hL : L₀ ≤ L) :
    ∃ t : ℝ, 0 < t ∧ Matrix.trace (colM W (Extra.size n m) z (Extra.center n u) 0 ^ L) = t ∧ g L 0 = Real.log t :=
  value_extra hW hw (one_mul 1) (fun x => by rw [hu, Complex.ofReal_zero, zero_mul, sub_zero, one_mul]) H hL

/-- **The same for Δ = cos t, t real**, sin t ≠ 0, and a centre x + iφ of the extra pair, φ ∈ {0, π}. -/
theorem value_sinh {t : ℝ} (ht : (Q.hyperbolic t).s (Q.hyperbolic t).η ≠ 0) {phaseBit : Bool} (hu : u.im = Line.phase phaseBit)
    {Λ : Variables (n+1) → ℂ} (H : LogTrace (colM (Q.hyperbolic t) (Extra.size n m) z (Extra.center n u)) Λ V γ L₀ g)
    (hL : L₀ ≤ L) :
    ∃ t' : ℝ, 0 < t' ∧ Matrix.trace (colM (Q.hyperbolic t) (Extra.size n m) z (Extra.center n u) 0 ^ L) = t' ∧
      g L 0 = Real.log t' := by
  cases phaseBit
  · exact value_real (Physical.sinh t) ht (hu.trans (by simp [Line.phase])) H hL
  · refine value_extra (ε := -1) (Physical.sinh t) ht (by norm_num) (fun x => ?_) H hL
    rw [hu]
    change Complex.sinh _ = -1 * Complex.sinh _
    simp [Line.phase, Complex.sinh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I]

/-- **The same for the rows of the table**: Δ = cos πα, 0 < α ≤ 1/2, and the centre x₀ + iφ_{D_k} of the extra pair of row k. -/
theorem value_rows {α x₀ : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (k : ℕ) {Λ : Variables (n+1) → ℂ}
    (H : LogTrace (colM (Q.hyperbolic (π*α)) (Extra.size n (Inv.dimR α k - 1)) z
      (Extra.center n (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I))) Λ V γ L₀ g) (hL : L₀ ≤ L) :
    ∃ t : ℝ, 0 < t ∧ Matrix.trace (colM (Q.hyperbolic (π*α)) (Extra.size n (Inv.dimR α k - 1)) z
      (Extra.center n (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I)) 0 ^ L) = t ∧ g L 0 = Real.log t := by
  refine value_sinh (phaseBit := parityD α k) ?_ (by simp) H hL
  change Complex.sinh (Complex.I * ((π*α : ℝ) : ℂ)) ≠ 0
  rw [mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos])).ne') Complex.I_ne_zero
end value

#print axioms value_thermal
#print axioms value_extra
#print axioms value_real
#print axioms value_sinh
#print axioms value_rows

end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
