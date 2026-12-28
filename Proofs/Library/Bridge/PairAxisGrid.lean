import Bridge.PairGrid
import Bridge.AxisPair
import Bridge.AxisDefs

/-!
The transfer matrix (3.18) of the column with n temperature pairs and one extra pair as a finite grid, for every weight of the
model.

The statements are those of `PairGrid` with sinh replaced by the weight s of `W : Q.Weights`.  The column is
tr_{C²}(Z_z K¹ ⋯ Kⁿ F), Z_z = diag(e^{-z/2}, e^{z/2}), with the product K^ν of the two gates of the ν-th temperature pair and the
product F of the two gates of the extra pair, each divided by its scalar (3.17).  `colF_grid` is the identity of `AxisPair.colF`
with the matrix `colG` in the coordinates `PairCol.index`: the two heights of the extra pair and the spins of the temperature
pairs.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.PairAxis
open Distinct.ColumnTrace.Charge.Grid Distinct.ColumnTrace.Charge.Grid.Extra
open Finset Matrix
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion StringsIX.Resonance
open Distinct.ColumnTrace (Variables Sites pairs ordered localAction Physical)
open Step61.Site.Fusion.Spin (slot)
open AxisPair PairCol AxPass
variable {n m : ℕ} {f : ℂ → ℂ}

/-- One gate of a temperature pair. -/
theorem gateF_thermal (h0 : f 0 = 0) (η u : ℂ) (k : Fin n) (e : Bool) (i : Opp.Aux m) (g : Expansion.Joint (mult n m))
    (E : Step61.Site.Fusion.Aux (Sites n)) (h : ∀ (r : Bool) s, E r.toNat s = g r (index (i, atPair s)))
    (b : Bool) (s : Sites n → Bool) :
    localAction f 1 η u (k,e) E b.toNat s = gateF f (mult n m) η u (k.castSucc, e) g b (index (i, atPair s)) := by
  have hf := put_cast i s k e false
  have ht := put_cast i s k e true
  have h1 := h false
  have h2 := h true
  simp only [Bool.toNat_false, Bool.toNat_true] at hf ht h1 h2
  have hv : (index (i, atPair s) (k.castSucc, e)).val = (s (k,e)).toNat := by
    rw [index_val, indexVal_cast]; rfl
  rw [gateF_act _ h0, hv, show mult n m (k.castSucc, e) = 1 from mult_cast k e]
  have hu : Function.update s (k,e) (s (k,e)) = s := Function.update_eq_self _ _
  cases b <;> cases hs : s (k,e) <;>
    simp [localAction, actF, hs, h1, h2, hf, ht, h0] <;> (rw [hs] at hu; rw [hu]; exact Or.inl rfl)

/-- The product over the temperature pairs is the ordered product of the column of spins. -/
theorem productF_thermal (h0 : f 0 = 0) (η : ℂ) (v : Sites (n+1) → ℂ) (i : Opp.Aux m) (g : Expansion.Joint (mult n m))
    (E : Step61.Site.Fusion.Aux (Sites n)) (h : ∀ (r : Bool) s, E r.toNat s = g r (index (i, atPair s)))
    (l : List (Sites n)) (b : Bool) (s : Sites n → Bool) :
    ordered f 1 η (fun q => v (q.1.castSucc, q.2)) l E b.toNat s =
      productF f (mult n m) η v (l.map fun q => (q.1.castSucc, q.2)) g b (index (i, atPair s)) := by
  induction l generalizing b s with
  | nil => exact h b s
  | cons a l ih =>
    obtain ⟨k, e⟩ := a
    exact gateF_thermal h0 η (v (k.castSucc, e)) k e i _ _ (fun r s => ih r s) b s

theorem locF_apply (φ : ℂ → ℂ) (m : ℕ) (η u : ℂ) (G : Step61.Site.Fusion.Spin.State m → ℂ) (q : Step61.Site.Fusion.Spin.State m) :
    ∑ r, locF φ m η u q r * G r =
      φ (u + ((m - Step61.Site.Fusion.Spin.depth q : ℕ):ℂ)*η) * G q +
        φ ((Step61.Site.Fusion.Spin.depth q : ℂ)*η) * G (Step61.Site.Fusion.Spin.opposite q) := by
  simp only [locF, Matrix.of_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ite_mul, one_mul, zero_mul,
    ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The gate on its line and the auxiliary spin as a matrix. -/
theorem actF_block (h0 : f 0 = 0) (η u : ℂ) (j : Fin (m+1)) (b : Bool) (F : ℕ → Bool → ℂ) :
    actF f m η u j.val b F = ∑ e : Bool, ∑ l : Fin (m+1), blockF f m η u b e j l * F l.val e := by
  have h := locF_apply f m η u (fun r => F r.1.val r.2) (j, b)
  rw [Fintype.sum_prod_type, Finset.sum_comm] at h
  refine Eq.trans ?_ h.symm
  have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
  cases b
  · simp [actF, Step61.Site.Fusion.Spin.depth, Step61.Site.Fusion.Spin.opposite]
  · simp only [actF, Step61.Site.Fusion.Spin.depth, Step61.Site.Fusion.Spin.opposite, ite_true]
    rw [Nat.sub_sub_self hj]
    by_cases h1 : j.val < m
    · rw [min_eq_left (by omega)]
    · rw [show m - j.val = 0 by omega]
      simp [h0]

/-- The two gates of the extra pair. -/
theorem gateF_extra (h0 : f 0 = 0) (η v w : ℂ) (g : Expansion.Joint (mult n m)) (b : Bool) (i : Opp.Aux m)
    (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    gateF f (mult n m) η v (Fin.last n, false) (gateF f (mult n m) η w (Fin.last n, true) g) b (index (i, x)) =
      ∑ d : Bool, ∑ j : Opp.Aux m,
        (∑ e, Step61.Site.Fusion.Spin.Pass.pair (blockF f m η v b e) (blockF f m η w e d)) i j * g d (index (j, x)) := by
  have hf : ∀ i : Opp.Aux m, (index (i, x) (Fin.last n, false)).val = i.1.val := fun i => by
    rw [index_val, indexVal_last]; rfl
  have ht : ∀ i : Opp.Aux m, (index (i, x) (Fin.last n, true)).val = i.2.val := fun i => by
    rw [index_val, indexVal_last]; rfl
  rw [gateF_act _ h0, hf, show mult n m (Fin.last n, false) = m from mult_last false, actF_block h0]
  have h1 : ∀ (l : Fin (m+1)) (e : Bool),
      gateF f (mult n m) η w (Fin.last n, true) g e (put (mult n m) (index (i, x)) (Fin.last n, false) l.val) =
        ∑ d : Bool, ∑ r : Fin (m+1), blockF f m η w e d i.2 r * g d (index ((l, r), x)) := by
    intro l e
    rw [put_last_false, gateF_act _ h0, ht, show mult n m (Fin.last n, true) = m from mult_last true, actF_block h0]
    simp only [put_last_true]
  simp only [h1, Matrix.sum_apply, Step61.Site.Fusion.Spin.Pass.pair, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum,
    Fintype.sum_prod_type]
  rw [four_sums]
  exact sum_congr rfl fun d _ => sum_congr rfl fun l _ => sum_congr rfl fun r _ => sum_congr rfl fun e _ => by ring

theorem orderedF_add (f : ℂ → ℂ) (η : ℂ) (v : Sites n → ℂ) (l : List (Sites n)) (e e' : Step61.Site.Fusion.Aux (Sites n)) :
    ordered f 1 η v l (e + e') = ordered f 1 η v l e + ordered f 1 η v l e' := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [ordered, List.foldr_cons] at *
    rw [ih]
    funext k s
    simp only [localAction, Pi.add_apply]
    split_ifs <;> ring

theorem orderedF_smul (f : ℂ → ℂ) (η : ℂ) (v : Sites n → ℂ) (l : List (Sites n)) (t : ℂ) (e : Step61.Site.Fusion.Aux (Sites n)) :
    ordered f 1 η v l (t • e) = t • ordered f 1 η v l e := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [ordered, List.foldr_cons] at *
    rw [ih]
    funext k s
    simp only [localAction, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

/-- The entry of the ordered product over the temperature pairs between two configurations. -/
theorem thermal_entry {W : Q.Weights} (hw : W.s W.η ≠ 0) (β : Variables n) (d a : Bool)
    (x y : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    ordered W.s 1 W.η (Distinct.ColumnTrace.shifted W (Distinct.ColumnTrace.shift W β) 1 0) (pairs n)
        (slot a.toNat (Pi.single (groups n y) 1)) d.toNat (groups n x) =
      (-(W.s W.η^2))^n * direct (entries (spins W β) x y) d a := by
  let r := Distinct.ColumnTrace.shifted W (Distinct.ColumnTrace.shift W β) 1 0
  have ho : outsideList (List.finRange n) (groups n x) (groups n y) := fun i h => False.elim (h (by simp))
  have hh := ordered_factor W 1 r (groups n x) (groups n y) (List.finRange n)
    (List.nodup_finRange n) (finTwoEquiv.symm d) (finTwoEquiv.symm a)
  rw [ite_eq_left ho] at hh
  rw [funext (spin_entries W β x y), rename_direct, funext (bare_packet W 1 0 β x y),
    direct_smul, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Distinct.ColumnTrace.Charge.factor_two, inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero 2 hw)))]
  change _ = parts W 1 r (groups n x) (groups n y) (List.finRange n) (finTwoEquiv.symm d) (finTwoEquiv.symm a)
  rw [← hh]
  cases d <;> cases a <;> rfl

theorem slot_sum (a : ℕ) (w : Distinct.ColumnTrace.Singlet.State n → ℂ) :
    slot a w = ∑ y : Fin n → Distinct.ColumnTrace.Charge.Pair, w (groups n y) • slot a (Pi.single (groups n y) 1) := by
  funext k s
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [slot, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k = a
  · simp only [hk, ite_true]
    rw [Equiv.sum_comp (groups n) (fun t => w t * (Pi.single t 1 : Distinct.ColumnTrace.Singlet.State n → ℂ) s)]
    simp [Pi.single_apply]
  · simp [hk]

theorem orderedF_sum (f : ℂ → ℂ) (η : ℂ) (v : Sites n → ℂ) (l : List (Sites n)) {Y : Type} (S : Finset Y)
    (e : Y → Step61.Site.Fusion.Aux (Sites n)) :
    ordered f 1 η v l (∑ y ∈ S, e y) = ∑ y ∈ S, ordered f 1 η v l (e y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := orderedF_smul f η v l 0 0
    rw [zero_smul, zero_smul] at h
    simpa using h
  | insert y S hy ih => rw [Finset.sum_insert hy, orderedF_add, ih, Finset.sum_insert hy]

theorem thermal_expand {W : Q.Weights} (hw : W.s W.η ≠ 0) (β : Variables n) (d a : Bool)
    (w : Distinct.ColumnTrace.Singlet.State n → ℂ) (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    ordered W.s 1 W.η (Distinct.ColumnTrace.shifted W (Distinct.ColumnTrace.shift W β) 1 0) (pairs n)
        (slot a.toNat w) d.toNat (groups n x) =
      (-(W.s W.η^2))^n * ∑ y, direct (entries (spins W β) x y) d a * w (groups n y) := by
  rw [slot_sum, orderedF_sum, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [orderedF_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, thermal_entry hw]
  ring

/-- The product of the gates of the n temperature pairs. -/
theorem thermalF_sum {W : Q.Weights} (hw : W.s W.η ≠ 0) (β : Variables n) (v : Sites (n+1) → ℂ)
    (hv : ∀ q : Sites n, v (q.1.castSucc, q.2) =
      Distinct.ColumnTrace.shifted W (Distinct.ColumnTrace.shift W β) 1 0 q)
    (i : Opp.Aux m) (g : Expansion.Joint (mult n m)) (b : Bool) (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    productF W.s (mult n m) W.η v ((pairs n).map fun q => (q.1.castSucc, q.2)) g b (index (i, x)) =
      (-(W.s W.η^2))^n * ∑ a : Bool, ∑ y, direct (entries (spins W β) x y) b a * g a (index (i, y)) := by
  let w (a : Bool) (s : Distinct.ColumnTrace.Singlet.State n) := g a (index (i, atPair s))
  let E : Step61.Site.Fusion.Aux (Sites n) := slot 0 (w false) + slot 1 (w true)
  have hE : ∀ (r : Bool) s, E r.toNat s = g r (index (i, atPair s)) := fun r s => by
    cases r <;> simp [E, slot, w]
  have h := productF_thermal W.zero W.η v i g E hE (pairs n) b (groups n x)
  rw [show atPair (groups n x) = x from rfl] at h
  rw [← h, show (fun q : Sites n => v (q.1.castSucc, q.2)) =
    Distinct.ColumnTrace.shifted W (Distinct.ColumnTrace.shift W β) 1 0 from funext hv, orderedF_add]
  have h1 := thermal_expand hw β b false (w false) x
  have h2 := thermal_expand hw β b true (w true) x
  rw [Bool.toNat_false] at h1
  rw [Bool.toNat_true] at h2
  rw [Pi.add_apply, Pi.add_apply, h1, h2, Fintype.sum_bool, mul_add, add_comm]
  rfl

/-- The product over all pairs, the extra pair last, in terms of the grid. -/
theorem productF_all {W : Q.Weights} (hw : W.s W.η ≠ 0) (β : Variables n) (v : Sites (n+1) → ℂ)
    (hv : ∀ q : Sites n, v (q.1.castSucc, q.2) =
      Distinct.ColumnTrace.shifted W (Distinct.ColumnTrace.shift W β) 1 0 q)
    (w : Vector (mult n m)) (a : Bool) (i : Opp.Aux m) (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    productF W.s (mult n m) W.η v (pairs (n+1)) (entry (mult n m) a w) a (index (i, x)) =
      (-(W.s W.η^2))^n * ∑ d : Bool, ∑ y, direct (entries (spins W β) x y) a d * ∑ j : Opp.Aux m,
        (∑ e, Step61.Site.Fusion.Spin.Pass.pair (blockF W.s m W.η (v (Fin.last n, false)) d e)
          (blockF W.s m W.η (v (Fin.last n, true)) e a)) i j * w (index (j, y)) := by
  rw [pairs_last, productF_append]
  refine (thermalF_sum hw β v hv i _ a x).trans ?_
  congr 1
  refine sum_congr rfl fun d _ => sum_congr rfl fun y _ => ?_
  congr 1
  refine (gateF_extra W.zero W.η _ _ _ d i y).trans ?_
  rw [Finset.sum_eq_single a (fun r _ hr => Finset.sum_eq_zero fun j _ => by simp [entry, hr])
    (fun h => (h (mem_univ a)).elim)]
  exact sum_congr rfl fun j _ => by simp [entry]

/-- The displacements of the n+1 pairs: λ for the extra pair, 2 s(η)β_i for the temperature pairs. -/
def shiftG (W : Q.Weights) (p : ℂ × Variables n) : Variables (n+1) :=
  Fin.lastCases (motive := fun _ => ℂ) p.1 (fun k => displacement W (p.2 k))

theorem shiftG_last (W : Q.Weights) (p : ℂ × Variables n) : shiftG W p (Fin.last n) = p.1 := by simp [shiftG]
theorem shiftG_cast (W : Q.Weights) (p : ℂ × Variables n) (k : Fin n) :
    shiftG W p k.castSucc = displacement W (p.2 k) := by simp [shiftG]

/-- The column of (3.18) with n temperature pairs and an extra pair of dimension m+1 with the spectral parameter v. -/
def colG (W : Q.Weights) (m : ℕ) (z : ℝ) (v : ℂ) (p : ℂ × Variables n) : Square (Label m n) ℂ :=
  rotatedLast (spinWeight z) (fun d a => localF W.s m W.η v (d, a) p.1) (spins W p.2)

/-- **The transfer matrix of (3.18) is the grid**: with the extra pair last, W(δ) at δ = (2 s(η)β, λ) is the matrix `colG` in the
coordinates `index`. -/
theorem colF_grid {W : Q.Weights} (hw : W.s W.η ≠ 0) (z : ℝ) (u : ℂ) (p : ℂ × Variables n) (w : Vector (mult n m))
    (q : Label m n) :
    colF W.s (Extra.size n m) W.η z (Extra.center n u) (shiftG W p) w (index q) =
      (colG W m z (AxisPair.par W m u) p *ᵥ fun r => w (index r)) q := by
  obtain ⟨i, x⟩ := q
  set v := AxisPair.par W m u with hv
  let o := Expansion.origin (mult n m) W.η (centers W.η (Extra.center n u) (shiftG W p)) 0
  have h1 : Extra.size n m (Fin.last n) = m := size_last n m
  have h2 : Extra.center n u (Fin.last n) = u := center_last n u
  have ho : ∀ q : Sites n, o (q.1.castSucc, q.2) =
      Distinct.ColumnTrace.shifted W (Distinct.ColumnTrace.shift W p.2) 1 0 q := by
    rintro ⟨k, b⟩
    cases b
    · refine (first_argument _ _ _ _ _).trans ?_
      rw [parameter, size_cast, center_cast, shiftG_cast, displacement]
      simp [Distinct.ColumnTrace.shifted, Distinct.ColumnTrace.shift]
      ring
    · refine (second_argument _ _ _ _ _).trans ?_
      rw [parameter, size_cast, center_cast, shiftG_cast, displacement]
      simp [Distinct.ColumnTrace.shifted, Distinct.ColumnTrace.shift]
      ring
  have hf : o (Fin.last n, false) = v + W.η + p.1/4 := by
    refine (first_argument _ _ _ _ _).trans ?_
    rw [parameter, h1, h2, shiftG_last]
    rfl
  have ht : o (Fin.last n, true) = v - p.1/4 := by
    refine (second_argument _ _ _ _ _).trans ?_
    rw [parameter, h1, h2, shiftG_last]
    rfl
  have hh := fun a => productF_all hw p.2 o ho w a i x
  rw [hf, ht] at hh
  let s := scalarF W.s m W.η v
  let F (d a : Bool) : Opp.AuxMat m := ∑ e, Step61.Site.Fusion.Spin.Pass.pair
    (blockF W.s m W.η (v + W.η + p.1/4) d e) (blockF W.s m W.η (v - p.1/4) e a)
  let U (a d : Bool) (y : Fin n → Distinct.ColumnTrace.Charge.Pair) := direct (entries (spins W p.2) x y) a d
  have hN : (-(W.s W.η^2))^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero 2 hw))
  have hl : colF W.s (Extra.size n m) W.η z (Extra.center n u) (shiftG W p) w (index (i, x)) =
      ∑ a : Bool, ∑ d : Bool, ∑ y, ∑ j, spinWeight z a * U a d y * (s⁻¹ * F d a i j) * w (index (j, y)) := by
    have h3 : colF W.s (Extra.size n m) W.η z (Extra.center n u) (shiftG W p) w (index (i, x)) =
        (denF W.s (Extra.size n m) W.η (Extra.center n u))⁻¹ * (Distinct.ColumnTrace.twist z 1 *
          (productF W.s (mult n m) W.η o (pairs (n+1)) (entry (mult n m) false w) false (index (i, x)) +
            Complex.exp z * productF W.s (mult n m) W.η o (pairs (n+1)) (entry (mult n m) true w) true (index (i, x)))) :=
      rfl
    have hd : denF W.s (Extra.size n m) W.η (Extra.center n u) = (-(W.s W.η^2))^n * s := by
      rw [denF_extra, ← hv, mul_comm (W.s v)]
      rfl
    rw [h3, hh false, hh true, hd, mul_inv]
    have h4 : ∀ A B : ℂ, ((-(W.s W.η^2))^n)⁻¹ * s⁻¹ * (Distinct.ColumnTrace.twist z 1 *
        ((-(W.s W.η^2))^n * A + Complex.exp z * ((-(W.s W.η^2))^n * B))) =
          spinWeight z true * (s⁻¹ * B) + spinWeight z false * (s⁻¹ * A) := by
      intro A B
      rw [(spinWeight_twist z).1, (spinWeight_twist z).2]
      generalize (-(W.s W.η^2))^n = N at hN
      field_simp
      ring
    refine (h4 _ _).trans ?_
    rw [← Fintype.sum_bool (fun a : Bool => spinWeight z a *
      (s⁻¹ * ∑ d : Bool, ∑ y, U a d y * ∑ j, F d a i j * w (index (j, y))))]
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun d _ => sum_congr rfl fun y _ => sum_congr rfl fun j _ => by ring
  have hr : (colG W m z v p *ᵥ fun r => w (index r)) (i, x) =
      ∑ j, ∑ y, colG W m z v p (i, x) (j, y) * w (index (j, y)) := by
    rw [Matrix.mulVec, dotProduct]
    exact Fintype.sum_prod_type _
  rw [hl, swap_sums, hr]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [colG, rotatedLast_apply, closeLast, Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  rfl

#print axioms colF_grid
end XXZ.AnnalsGibbs.TBA.Bridge.PairAxis
end
