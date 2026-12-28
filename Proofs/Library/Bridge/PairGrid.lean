import Bridge.ExtraDefs
import StringsIX.FreeIXExchange
import StringsIX.ProjIXHalf
import StringsIX.OppIXCutPass
import StringsIX.OppScalar

/-!
The transfer matrix (3.18) of the column with n temperature pairs and one extra pair, written as a finite grid.

The column is W(δ) = tr_{C²}(Z_z K¹ ⋯ Kⁿ F), Z_z = diag(e^{-z/2}, e^{z/2}), where K^ν is the ordered product of the two gates
of the ν-th temperature pair and F the ordered product of the two gates of the extra pair of dimension m+1, with the scalar
factors of (3.17) divided out.  The extra pair stands last.  `index` numbers the configurations of the vertical lines by the two
heights of the extra pair and the spins of the temperature pairs, and `W_grid` is the identity of W with the matrix `colM`.
`rotatedLast_exchange` evaluates the trace of a power of such a matrix in the other direction, as a trace over the sites of the
chain.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.PairCol
open Distinct.ColumnTrace.Charge.Grid Distinct.ColumnTrace.Charge.Grid.Extra
open Finset Matrix
open scoped Kronecker

section general
variable {n R : ℕ} {I H T 𝕜 : Type} [CommSemiring 𝕜]
variable [Fintype I] [Fintype H] [Fintype T] [DecidableEq I] [DecidableEq H] [DecidableEq T]

/-- The trace tr(zUF) over the auxiliary space, with the extra factor F last. -/
def closeLast (z : I → 𝕜) (F : I → I → Square H 𝕜) (U : Square I 𝕜) : Square H 𝕜 :=
  ∑ x : I × I, (z x.1 * U x.1 x.2) • F x.2 x.1

/-- The physical operator of the extra row, closed with the matrix E. -/
def passE (R : ℕ) (F : I → I → Square H 𝕜) (E : Square H 𝕜) : Square (Fin R → I) 𝕜 :=
  Matrix.of fun x y => Matrix.trace (back (fun j => F (x j) (y j)) * E)

theorem closeLast_back (z : I → 𝕜) (F : I → I → Square H 𝕜) (U : Fin R → Square I 𝕜) (E : Square H 𝕜) :
    Matrix.trace (back (fun j => closeLast z F (U j)) * E) =
      Matrix.trace (Matrix.diagonal (ordinaryWeights R z) * tensor U * passE R F E) := by
  simp only [closeLast]
  rw [back_sum (fun j (x : I × I) => (z x.1 * U j x.1 x.2) • F x.2 x.1),
    Finset.sum_mul, Matrix.trace_sum,
    ← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin R) (fun _ => I) (fun _ => I)).symm,
    Fintype.sum_prod_type]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.diagonal_mul, passE, Matrix.of_apply, tensor, Matrix.of_apply, ordinaryWeights]
  change Matrix.trace (back (fun j => (z (x j) * U j (x j) (y j)) • F (y j) (x j)) * E) = _
  rw [back_smul, prod_mul_distrib, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem closeLast_picked (z : I → 𝕜) (F : I → I → Square H 𝕜) (b : Fin R → Choices n I) (E : Square H 𝕜) :
    Matrix.trace (back (fun j => closeLast z F (direct fun i => unitAt (b j i))) * E) =
      Matrix.trace (Matrix.diagonal (ordinaryWeights R z) *
        (direct fun i => unitAt (collectSites b i)) * passE R F E) := by
  rw [closeLast_back, ← tensor_direct (fun j i => (unitAt (b j i) : Square I 𝕜))]
  simp only [collectSites, Equiv.coe_fn_mk, tensor_unit]

/-- The column with the factors P_1, …, P_n and the extra factor F last, on the space of all vertical labels. -/
def rotatedLast (z : I → 𝕜) (F : I → I → Square H 𝕜) (P : Fin n → Gate I T 𝕜) : Square (H × (Fin n → T)) 𝕜 :=
  ∑ a : Choices n I, closeLast z F (direct (fun i => unitAt (a i))) ⊗ₖ tensor (fun i => P i (a i).1 (a i).2)

theorem rotatedLast_apply (z : I → 𝕜) (F : I → I → Square H 𝕜) (P : Fin n → Gate I T 𝕜)
    (i j : H) (x y : Fin n → T) :
    rotatedLast z F P (i,x) (j,y) =
      closeLast z F (direct (fun k => Matrix.of (fun a d => P k a d (x k) (y k)))) i j := by
  rw [rotatedLast, expand_direct (fun k => Matrix.of (fun a d => P k a d (x k) (y k)))]
  simp only [closeLast, Matrix.sum_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    tensor, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ac_rfl

/-- Exchange of the two orders of the trace: the R-th power of the column against E ⊗ U^{⊗n} is the trace over R sites of the
weights, the n rows cut by U, and the row of the extra factor closed with E. -/
theorem rotatedLast_exchange (U : Square T 𝕜) (R : ℕ) (z : I → 𝕜) (F : I → I → Square H 𝕜)
    (P : Fin n → Gate I T 𝕜) (E : Square H 𝕜) :
    Matrix.trace (rotatedLast z F P ^ R * (E ⊗ₖ tensor (fun _ : Fin n => U))) =
      Matrix.trace (Matrix.diagonal (ordinaryWeights R z) * direct (fun i => openRow U R (P i)) * passE R F E) := by
  rw [← back_const]
  unfold rotatedLast
  rw [back_sum (fun (_ : Fin R) (a : Choices n I) =>
    closeLast z F (direct (fun i => unitAt (a i))) ⊗ₖ tensor (fun i => P i (a i).1 (a i).2)),
    Finset.sum_mul, Matrix.trace_sum, expand_direct (fun i => openRow U R (P i)), Finset.mul_sum, Finset.sum_mul,
    Matrix.trace_sum, ← Equiv.sum_comp collectSites]
  refine sum_congr rfl fun b _ => ?_
  rw [kron (fun j => closeLast z F (direct (fun i => unitAt (b j i))))
    (fun j => tensor (fun i => P i (b j i).1 (b j i).2)), ← mul_kronecker_mul, Matrix.trace_kronecker, closeLast_picked,
    tensor_back (fun j i => P i (b j i).1 (b j i).2), tensor_mul, tensor_trace,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  rfl

end general

section column
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion StringsIX.Resonance
open Distinct.ColumnTrace (Variables Sites pairs ordered)
open Step61.Site.Fusion.Spin (slot)
open Step61.Site.Fusion.Spin.Pass (block)
variable {n m : ℕ}

/-- The labels of the vertical lines: the two heights of the extra pair and the spins of the temperature pairs. -/
abbrev Label (m n : ℕ) := Opp.Aux m × (Fin n → Distinct.ColumnTrace.Charge.Pair)

/-- The number m_j of spins 1/2 on the line j: one for a temperature pair, m for the extra pair. -/
abbrev mult (n m : ℕ) := Expansion.multiplicity (Extra.size n m)

theorem mult_last (b : Bool) : mult n m (Fin.last n, b) = m := by simp [mult, Expansion.multiplicity, Extra.size]

theorem mult_cast (k : Fin n) (b : Bool) : mult n m (k.castSucc, b) = 1 := by
  simp [mult, Expansion.multiplicity, Extra.size, Fin.castSucc_ne_last]

/-- The height on the line j. -/
def indexVal (q : Label m n) (j : Sites (n+1)) : ℕ :=
  Fin.lastCases (motive := fun _ => ℕ) (if j.2 then q.1.2.val else q.1.1.val) (fun k => (q.2 k j.2).toNat) j.1

theorem indexVal_last (q : Label m n) (b : Bool) : indexVal q (Fin.last n, b) = if b then q.1.2.val else q.1.1.val := by
  simp [indexVal]

theorem indexVal_cast (q : Label m n) (k : Fin n) (b : Bool) : indexVal q (k.castSucc, b) = (q.2 k b).toNat := by
  simp [indexVal]

theorem indexVal_lt (q : Label m n) (j : Sites (n+1)) : indexVal q j < mult n m j + 1 := by
  obtain ⟨j, b⟩ := j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [indexVal_last, mult_last]
    split_ifs
    · exact q.1.2.isLt
    · exact q.1.1.isLt
  · rw [indexVal_cast, mult_cast]
    cases q.2 k b <;> simp

/-- The configurations of the column in terms of `Label`. -/
def index : Label m n ≃ Config (mult n m) where
  toFun q j := ⟨indexVal q j, indexVal_lt q j⟩
  invFun c := ((⟨(c (Fin.last n, false)).val, by simpa only [mult_last] using (c (Fin.last n, false)).isLt⟩,
    ⟨(c (Fin.last n, true)).val, by simpa only [mult_last] using (c (Fin.last n, true)).isLt⟩),
    fun k b => decide ((c (k.castSucc, b)).val = 1))
  left_inv q := by
    obtain ⟨⟨i, j⟩, x⟩ := q
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · apply Fin.ext
      change indexVal _ _ = _
      rw [indexVal_last]; rfl
    · apply Fin.ext
      change indexVal _ _ = _
      rw [indexVal_last]; rfl
    · funext k b
      change decide (indexVal _ _ = 1) = _
      rw [indexVal_cast]
      cases h : x k b <;> simp [h]
  right_inv c := by
    funext j
    apply Fin.ext
    change indexVal _ _ = _
    obtain ⟨j, b⟩ := j
    induction j using Fin.lastCases with
    | last => rw [indexVal_last]; cases b <;> rfl
    | cast k =>
      rw [indexVal_cast]
      have h : (c (k.castSucc, b)).val < 1 + 1 := (c (k.castSucc, b)).isLt.trans_eq (by rw [mult_cast])
      change (decide ((c (k.castSucc, b)).val = 1)).toNat = _
      by_cases h1 : (c (k.castSucc, b)).val = 1
      · simp [h1]
      · have h0 : (c (k.castSucc, b)).val = 0 := by omega
        simp [h0]

theorem index_val (q : Label m n) (j : Sites (n+1)) : (index q j).val = indexVal q j := rfl

theorem index_ext {c : Config (mult n m)} {q : Label m n} (h : ∀ j, (c j).val = indexVal q j) : c = index q :=
  funext fun j => Fin.ext (h j)

theorem put_cast (i : Opp.Aux m) (s : Sites n → Bool) (k : Fin n) (e r : Bool) :
    put (mult n m) (index (i, atPair s)) (k.castSucc, e) r.toNat = index (i, atPair (Function.update s (k,e) r)) := by
  have hr : r.toNat ≤ mult n m (k.castSucc, e) := by rw [mult_cast]; cases r <;> simp
  refine index_ext fun j => ?_
  by_cases hj : j = (k.castSucc, e)
  · subst hj
    rw [put_val _ _ _ _ hr, indexVal_cast]
    simp [atPair]
  · rw [put_other _ _ _ _ hj, index_val]
    obtain ⟨j, b⟩ := j
    induction j using Fin.lastCases with
    | last => rw [indexVal_last, indexVal_last]
    | cast l =>
      rw [indexVal_cast, indexVal_cast]
      have h : (l, b) ≠ (k, e) := by
        rintro h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact hj rfl
      simp only [atPair]
      rw [Function.update_of_ne h]

theorem put_last_false (i : Opp.Aux m) (x : Fin n → Distinct.ColumnTrace.Charge.Pair) (l : Fin (m+1)) :
    put (mult n m) (index (i, x)) (Fin.last n, false) l.val = index ((l, i.2), x) := by
  have hr : l.val ≤ mult n m (Fin.last n, false) := by rw [mult_last]; omega
  refine index_ext fun j => ?_
  by_cases hj : j = (Fin.last n, false)
  · subst hj
    rw [put_val _ _ _ _ hr, indexVal_last]; rfl
  · rw [put_other _ _ _ _ hj, index_val]
    obtain ⟨j, b⟩ := j
    induction j using Fin.lastCases with
    | last =>
      cases b
      · exact (hj rfl).elim
      rw [indexVal_last, indexVal_last]; rfl
    | cast l => rw [indexVal_cast, indexVal_cast]

theorem put_last_true (i : Opp.Aux m) (x : Fin n → Distinct.ColumnTrace.Charge.Pair) (l : Fin (m+1)) :
    put (mult n m) (index (i, x)) (Fin.last n, true) l.val = index ((i.1, l), x) := by
  have hr : l.val ≤ mult n m (Fin.last n, true) := by rw [mult_last]; omega
  refine index_ext fun j => ?_
  by_cases hj : j = (Fin.last n, true)
  · subst hj
    rw [put_val _ _ _ _ hr, indexVal_last]; rfl
  · rw [put_other _ _ _ _ hj, index_val]
    obtain ⟨j, b⟩ := j
    induction j using Fin.lastCases with
    | last =>
      cases b
      · rw [indexVal_last, indexVal_last]; rfl
      exact (hj rfl).elim
    | cast l => rw [indexVal_cast, indexVal_cast]

/-- One gate of a temperature pair. -/
theorem gate_thermal (η u : ℂ) (k : Fin n) (e : Bool) (i : Opp.Aux m) (g : Expansion.Joint (mult n m))
    (E : Step61.Site.Fusion.Aux (Sites n)) (h : ∀ (r : Bool) s, E r.toNat s = g r (index (i, atPair s)))
    (b : Bool) (s : Sites n → Bool) :
    Distinct.ColumnTrace.localAction Complex.sinh 1 η u (k,e) E b.toNat s =
      gateAt (mult n m) η u (k.castSucc, e) g b (index (i, atPair s)) := by
  have hf := put_cast i s k e false
  have ht := put_cast i s k e true
  have h0 := h false
  have h1 := h true
  simp only [Bool.toNat_false, Bool.toNat_true] at hf ht h0 h1
  have hv : (index (i, atPair s) (k.castSucc, e)).val = (s (k,e)).toNat := by
    rw [index_val, indexVal_cast]; rfl
  rw [gate_act, hv, show mult n m (k.castSucc, e) = 1 from mult_cast k e]
  have hu : Function.update s (k,e) (s (k,e)) = s := Function.update_eq_self _ _
  cases b <;> cases hs : s (k,e) <;>
    simp [Distinct.ColumnTrace.localAction, Pair.act, hs, h0, h1, hf, ht, Step61.Site.Fusion.Spin.S,
      Step61.Site.Fusion.Spin.p] <;> (rw [hs] at hu; rw [hu]; exact Or.inl rfl)

/-- The product over the temperature pairs is the ordered product of the column of spins. -/
theorem product_thermal (η : ℂ) (v : Sites (n+1) → ℂ) (i : Opp.Aux m) (g : Expansion.Joint (mult n m))
    (E : Step61.Site.Fusion.Aux (Sites n)) (h : ∀ (r : Bool) s, E r.toNat s = g r (index (i, atPair s)))
    (l : List (Sites n)) (b : Bool) (s : Sites n → Bool) :
    ordered Complex.sinh 1 η (fun q => v (q.1.castSucc, q.2)) l E b.toNat s =
      product (mult n m) η v (l.map fun q => (q.1.castSucc, q.2)) g b (index (i, atPair s)) := by
  induction l generalizing b s with
  | nil => exact h b s
  | cons a l ih =>
    obtain ⟨k, e⟩ := a
    exact gate_thermal η (v (k.castSucc, e)) k e i _ _ (fun r s => ih r s) b s

theorem act_block (η u : ℂ) (j : Fin (m+1)) (b : Bool) (f : ℕ → Bool → ℂ) :
    Pair.act m η u j.val b f = ∑ e : Bool, ∑ l : Fin (m+1), block m η u b e j l * f l.val e := by
  have h := Step61.Site.Fusion.Spin.L_apply η u (fun r : Step61.Site.Fusion.Spin.State m => f r.1.val r.2) (j, b)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm] at h
  refine Eq.trans ?_ h.symm
  have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
  cases b
  · simp [Pair.act, Step61.Site.Fusion.Spin.depth, Step61.Site.Fusion.Spin.opposite]
  · simp only [Pair.act, Step61.Site.Fusion.Spin.depth, Step61.Site.Fusion.Spin.opposite, ite_true]
    rw [Nat.sub_sub_self hj]
    by_cases h1 : j.val < m
    · rw [min_eq_left (by omega)]
    · rw [show m - j.val = 0 by omega]
      simp [Step61.Site.Fusion.Spin.p]

theorem four_sums {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (T : A → B → C → D → ℂ) :
    ∑ e, ∑ l, ∑ d, ∑ r, T e l d r = ∑ d, ∑ l, ∑ r, ∑ e, T e l d r := by
  rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun l _ => Finset.sum_comm

/-- The two gates of the extra pair. -/
theorem gate_extra (η v w : ℂ) (g : Expansion.Joint (mult n m)) (b : Bool) (i : Opp.Aux m)
    (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    gateAt (mult n m) η v (Fin.last n, false) (gateAt (mult n m) η w (Fin.last n, true) g) b (index (i, x)) =
      ∑ d : Bool, ∑ j : Opp.Aux m,
        (∑ e, Step61.Site.Fusion.Spin.Pass.pair (block m η v b e) (block m η w e d)) i j * g d (index (j, x)) := by
  have hf : ∀ i : Opp.Aux m, (index (i, x) (Fin.last n, false)).val = i.1.val := fun i => by
    rw [index_val, indexVal_last]; rfl
  have ht : ∀ i : Opp.Aux m, (index (i, x) (Fin.last n, true)).val = i.2.val := fun i => by
    rw [index_val, indexVal_last]; rfl
  rw [gate_act, hf, show mult n m (Fin.last n, false) = m from mult_last false, act_block]
  have h1 : ∀ (l : Fin (m+1)) (e : Bool),
      gateAt (mult n m) η w (Fin.last n, true) g e (put (mult n m) (index (i, x)) (Fin.last n, false) l.val) =
        ∑ d : Bool, ∑ r : Fin (m+1), block m η w e d i.2 r * g d (index ((l, r), x)) := by
    intro l e
    rw [put_last_false, gate_act, ht, show mult n m (Fin.last n, true) = m from mult_last true, act_block]
    simp only [put_last_true]
  simp only [h1, Matrix.sum_apply, Step61.Site.Fusion.Spin.Pass.pair, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum,
    Fintype.sum_prod_type]
  rw [four_sums]
  exact sum_congr rfl fun d _ => sum_congr rfl fun l _ => sum_congr rfl fun r _ => sum_congr rfl fun e _ => by ring

theorem ordered_add (η : ℂ) (v : Sites n → ℂ) (l : List (Sites n)) (e f : Step61.Site.Fusion.Aux (Sites n)) (k : ℕ)
    (s : Sites n → Bool) :
    ordered Complex.sinh 1 η v l (e + f) k s = ordered Complex.sinh 1 η v l e k s + ordered Complex.sinh 1 η v l f k s := by
  induction l generalizing k s with
  | nil => rfl
  | cons i l ih =>
    simp only [ordered, List.foldr_cons] at *
    simp only [Distinct.ColumnTrace.localAction, ih]
    split_ifs <;> ring

theorem half_zero (c : Resonance.Model) (b : Variables n) (d a : Bool) (x : Distinct.ColumnTrace.Singlet.State n) :
    Highest.half c b 0 d a x = 0 := by
  simpa using Highest.add_half c b d a 0 0 x 1

theorem half_expand (c : Resonance.Model) (b : Variables n) (d a : Bool) (w : Distinct.ColumnTrace.Singlet.State n → ℂ)
    (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    Highest.half c b w d a (groups n x) = ∑ y, direct (entries (spins (weights c) b) x y) d a * w (groups n y) := by
  let A : (Distinct.ColumnTrace.Singlet.State n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => Highest.half c b v d a (groups n x)
      map_add' := fun v w => by simpa using Highest.add_half c b d a v w (groups n x) 1
      map_smul' := fun t v => by
        have h := Highest.add_half c b d a 0 v (groups n x) t
        rw [half_zero, zero_add, zero_add] at h
        simpa using h }
  have h : A w = ∑ s, w s * A (Pi.single s 1) := by
    conv => lhs; rw [← Opp.expand_vector w]
    simp only [map_sum, map_smul, smul_eq_mul]
  refine h.trans ?_
  rw [← Equiv.sum_comp (groups n)]
  refine sum_congr rfl fun y _ => ?_
  rw [Highest.bare_half, mul_comm]
  rfl

/-- The product of the gates of the n temperature pairs. -/
theorem thermal_sum (c : Resonance.Model) (β : Variables n) (v : Sites (n+1) → ℂ)
    (hv : ∀ q : Sites n, v (q.1.castSucc, q.2) =
      Distinct.ColumnTrace.shifted (weights c) (Distinct.ColumnTrace.shift (weights c) β) 1 0 q)
    (i : Opp.Aux m) (g : Expansion.Joint (mult n m)) (b : Bool) (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    product (mult n m) (weights c).η v ((pairs n).map fun q => (q.1.castSucc, q.2)) g b (index (i, x)) =
      Highest.normPair c n * ∑ a : Bool, ∑ y, direct (entries (spins (weights c) β) x y) b a * g a (index (i, y)) := by
  let w (a : Bool) (s : Distinct.ColumnTrace.Singlet.State n) := g a (index (i, atPair s))
  let E : Step61.Site.Fusion.Aux (Sites n) := slot 0 (w false) + slot 1 (w true)
  have hE : ∀ (r : Bool) s, E r.toNat s = g r (index (i, atPair s)) := fun r s => by
    cases r <;> simp [E, slot, w]
  have h := product_thermal (weights c).η v i g E hE (pairs n) b (groups n x)
  rw [show atPair (groups n x) = x from rfl] at h
  rw [← h, show (fun q : Sites n => v (q.1.castSucc, q.2)) =
    Distinct.ColumnTrace.shifted (weights c) (Distinct.ColumnTrace.shift (weights c) β) 1 0 from funext hv, ordered_add]
  have hd (a : Bool) : ordered Complex.sinh 1 (weights c).η
      (Distinct.ColumnTrace.shifted (weights c) (Distinct.ColumnTrace.shift (weights c) β) 1 0) (pairs n)
        (slot a.toNat (w a)) b.toNat (groups n x) = Highest.normPair c n * Highest.half c β (w a) b a (groups n x) := by
    rw [Highest.half, mul_div_cancel₀ _ (Highest.normPair_ne c n)]
    rfl
  have h0 := hd false
  have h1 := hd true
  rw [Bool.toNat_false] at h0
  rw [Bool.toNat_true] at h1
  rw [h0, h1, half_expand, half_expand, Fintype.sum_bool, mul_add, add_comm]
  rfl

theorem pairs_last (n : ℕ) : pairs (n+1) =
    ((pairs n).map fun q => (q.1.castSucc, q.2)) ++ [(Fin.last n, false), (Fin.last n, true)] := by
  simp [pairs, List.finRange_succ_last, List.product, List.flatMap_map, List.map_flatMap]

/-- The product over all pairs, the extra pair last, in terms of the grid. -/
theorem product_all (c : Resonance.Model) (β : Variables n) (v : Sites (n+1) → ℂ)
    (hv : ∀ q : Sites n, v (q.1.castSucc, q.2) =
      Distinct.ColumnTrace.shifted (weights c) (Distinct.ColumnTrace.shift (weights c) β) 1 0 q)
    (w : Vector (mult n m)) (a : Bool) (i : Opp.Aux m) (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    product (mult n m) (weights c).η v (pairs (n+1)) (entry (mult n m) a w) a (index (i, x)) =
      Highest.normPair c n * ∑ d : Bool, ∑ y, direct (entries (spins (weights c) β) x y) a d * ∑ j : Opp.Aux m,
        (∑ e, Step61.Site.Fusion.Spin.Pass.pair (block m (weights c).η (v (Fin.last n, false)) d e)
          (block m (weights c).η (v (Fin.last n, true)) e a)) i j * w (index (j, y)) := by
  rw [pairs_last, product, List.foldr_append]
  refine (thermal_sum c β v hv i _ a x).trans ?_
  congr 1
  refine sum_congr rfl fun d _ => sum_congr rfl fun y _ => ?_
  congr 1
  refine (gate_extra (weights c).η _ _ _ d i y).trans ?_
  rw [Finset.sum_eq_single a (fun r _ hr => Finset.sum_eq_zero fun j _ => by simp [entry, hr])
    (fun h => (h (mem_univ a)).elim)]
  exact sum_congr rfl fun j _ => by simp [entry]

/-- The displacements of the n+1 pairs: λ for the extra pair, 2 sinh(η)β_i for the temperature pairs. -/
def shiftT (c : Resonance.Model) (p : ℂ × Variables n) : Variables (n+1) :=
  Fin.lastCases (motive := fun _ => ℂ) p.1 (fun k => displacement (weights c) (p.2 k))

theorem shiftT_last (c : Resonance.Model) (p : ℂ × Variables n) : shiftT c p (Fin.last n) = p.1 := by simp [shiftT]
theorem shiftT_cast (c : Resonance.Model) (p : ℂ × Variables n) (k : Fin n) :
    shiftT c p k.castSucc = displacement (weights c) (p.2 k) := by simp [shiftT]

/-- The column of (3.18) with n temperature pairs and an extra pair of dimension m+1 with the spectral parameter v. -/
def colM (c : Resonance.Model) (m : ℕ) (z : ℝ) (v : ℂ) (p : ℂ × Variables n) : Square (Label m n) ℂ :=
  rotatedLast (spinWeight z)
    (fun d a => Opp.localK m (weights c).η v (Step61.Site.Fusion.Spin.scalar m (weights c).η v) (d, a) p.1)
    (spins (weights c) p.2)

theorem G_thermal (c : Resonance.Model) (u : ℂ) (k : Fin n) :
    G (Extra.size n m) (weights c).η (Extra.center n u) k.castSucc = -((weights c).s (weights c).η ^ 2) := by
  have h1 : Extra.size n m k.castSucc = 1 := by simp [Extra.size, Fin.castSucc_ne_last]
  have h2 : Extra.center n u k.castSucc = 0 := by simp [Extra.center, Fin.castSucc_ne_last]
  rw [G, parameter, h1, h2, Pair.G, Step61.Site.Fusion.Spin.S,
    show (0 - ((1+1:ℕ):ℂ)*(weights c).η)/2 = -(weights c).η by push_cast; ring,
    show -(weights c).η + ((1+1:ℕ):ℂ)*(weights c).η = (weights c).η by push_cast; ring, Complex.sinh_neg]
  change _ = -(Complex.sinh _ ^ 2)
  ring

theorem G_extra (c : Resonance.Model) (u : ℂ) :
    G (Extra.size n m) (weights c).η (Extra.center n u) (Fin.last n) =
      Step61.Site.Fusion.Spin.scalar m (weights c).η ((u - ((m+1:ℕ):ℂ)*(weights c).η)/2) := by
  have h1 : Extra.size n m (Fin.last n) = m := by simp [Extra.size]
  have h2 : Extra.center n u (Fin.last n) = u := by simp [Extra.center]
  rw [G, parameter, h1, h2, Pair.G, Step61.Site.Fusion.Spin.scalar, mul_comm]

theorem denominator_eq (c : Resonance.Model) (u : ℂ) :
    denominator (Extra.size n m) (weights c).η (Extra.center n u) =
      Highest.normPair c n * Step61.Site.Fusion.Spin.scalar m (weights c).η ((u - ((m+1:ℕ):ℂ)*(weights c).η)/2) := by
  rw [denominator, Fin.prod_univ_castSucc, G_extra, Finset.prod_congr rfl fun k _ => G_thermal c u k, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Highest.normPair]

theorem spinWeight_twist (z : ℝ) : spinWeight z false = Distinct.ColumnTrace.twist z 1 ∧
    spinWeight z true = Distinct.ColumnTrace.twist z 1 * Complex.exp z := by
  constructor
  · rw [spinWeight, columnWeight, show (finTwoEquiv.symm false).val = 0 from rfl, pow_zero, mul_one]
  · rw [spinWeight, columnWeight, show (finTwoEquiv.symm true).val = 1 from rfl, pow_one]

theorem swap_sums {A D Y J : Type} [Fintype A] [Fintype D] [Fintype Y] [Fintype J] (T : A → D → Y → J → ℂ) :
    ∑ a, ∑ d, ∑ y, ∑ j, T a d y j = ∑ j, ∑ y, ∑ a, ∑ d, T a d y j := by
  have h : ∑ p : A × D, ∑ r : J × Y, T p.1 p.2 r.2 r.1 = ∑ r : J × Y, ∑ p : A × D, T p.1 p.2 r.2 r.1 := Finset.sum_comm
  simp only [Fintype.sum_prod_type] at h
  rw [← h]
  exact sum_congr rfl fun a _ => sum_congr rfl fun d _ => Finset.sum_comm

/-- **The transfer matrix of (3.18) is the grid**: with the extra pair last, W(δ) at δ = (2 sinh(η)β, λ) is the matrix `colM`
in the coordinates `index`. -/
theorem W_grid (c : Resonance.Model) (z : ℝ) (u : ℂ) (p : ℂ × Variables n) (w : Vector (mult n m)) (q : Label m n) :
    W (Extra.size n m) (weights c).η z (Extra.center n u) (shiftT c p) w (index q) =
      (colM c m z ((u - ((m+1:ℕ):ℂ)*(weights c).η)/2) p *ᵥ fun r => w (index r)) q := by
  obtain ⟨i, x⟩ := q
  set v := (u - ((m+1:ℕ):ℂ)*(weights c).η)/2 with hv
  let o := Expansion.origin (mult n m) (weights c).η (centers (weights c).η (Extra.center n u) (shiftT c p)) 0
  have h1 : Extra.size n m (Fin.last n) = m := by simp [Extra.size]
  have h2 : Extra.center n u (Fin.last n) = u := by simp [Extra.center]
  have ho : ∀ q : Sites n, o (q.1.castSucc, q.2) =
      Distinct.ColumnTrace.shifted (weights c) (Distinct.ColumnTrace.shift (weights c) p.2) 1 0 q := by
    rintro ⟨k, b⟩
    have h3 : Extra.size n m k.castSucc = 1 := by simp [Extra.size, Fin.castSucc_ne_last]
    have h4 : Extra.center n u k.castSucc = 0 := by simp [Extra.center, Fin.castSucc_ne_last]
    cases b
    · refine (first_argument _ _ _ _ _).trans ?_
      rw [parameter, h3, h4, shiftT_cast, displacement]
      simp [Distinct.ColumnTrace.shifted, Distinct.ColumnTrace.shift]
      ring
    · refine (second_argument _ _ _ _ _).trans ?_
      rw [parameter, h3, h4, shiftT_cast, displacement]
      simp [Distinct.ColumnTrace.shifted, Distinct.ColumnTrace.shift]
      ring
  have hf : o (Fin.last n, false) = v + (weights c).η + p.1/4 := by
    refine (first_argument _ _ _ _ _).trans ?_
    rw [parameter, h1, h2, shiftT_last]
  have ht : o (Fin.last n, true) = v - p.1/4 := by
    refine (second_argument _ _ _ _ _).trans ?_
    rw [parameter, h1, h2, shiftT_last]
  have hh := fun a => product_all c p.2 o ho w a i x
  rw [hf, ht] at hh
  let s := Step61.Site.Fusion.Spin.scalar m (weights c).η v
  let F (d a : Bool) : Opp.AuxMat m := ∑ e, Step61.Site.Fusion.Spin.Pass.pair
    (block m (weights c).η (v + (weights c).η + p.1/4) d e) (block m (weights c).η (v - p.1/4) e a)
  let U (a d : Bool) (y : Fin n → Distinct.ColumnTrace.Charge.Pair) := direct (entries (spins (weights c) p.2) x y) a d
  have hl : W (Extra.size n m) (weights c).η z (Extra.center n u) (shiftT c p) w (index (i, x)) =
      ∑ a : Bool, ∑ d : Bool, ∑ y, ∑ j, spinWeight z a * U a d y * (s⁻¹ * F d a i j) * w (index (j, y)) := by
    have h3 : W (Extra.size n m) (weights c).η z (Extra.center n u) (shiftT c p) w (index (i, x)) =
        (denominator (Extra.size n m) (weights c).η (Extra.center n u))⁻¹ * (Distinct.ColumnTrace.twist z 1 *
          (product (mult n m) (weights c).η o (pairs (n+1)) (entry (mult n m) false w) false (index (i, x)) +
            Complex.exp z * product (mult n m) (weights c).η o (pairs (n+1)) (entry (mult n m) true w) true (index (i, x)))) :=
      rfl
    have hN := Highest.normPair_ne c n
    rw [h3, hh false, hh true, denominator_eq, mul_inv]
    have h4 : ∀ A B : ℂ, (Highest.normPair c n)⁻¹ * s⁻¹ * (Distinct.ColumnTrace.twist z 1 *
        (Highest.normPair c n * A + Complex.exp z * (Highest.normPair c n * B))) =
          spinWeight z true * (s⁻¹ * B) + spinWeight z false * (s⁻¹ * A) := by
      intro A B
      rw [(spinWeight_twist z).1, (spinWeight_twist z).2]
      field_simp
      ring
    refine (h4 _ _).trans ?_
    rw [← Fintype.sum_bool (fun a : Bool => spinWeight z a *
      (s⁻¹ * ∑ d : Bool, ∑ y, U a d y * ∑ j, F d a i j * w (index (j, y))))]
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun d _ => sum_congr rfl fun y _ => sum_congr rfl fun j _ => by ring
  have hr : (colM c m z v p *ᵥ fun r => w (index r)) (i, x) =
      ∑ j, ∑ y, colM c m z v p (i, x) (j, y) * w (index (j, y)) := by
    rw [Matrix.mulVec, dotProduct]
    exact Fintype.sum_prod_type _
  rw [hl, swap_sums, hr]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [colM, rotatedLast_apply, closeLast, Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  rfl

end column

#print axioms rotatedLast_exchange
#print axioms product_all
#print axioms W_grid
end XXZ.AnnalsGibbs.TBA.Bridge.PairCol
end
