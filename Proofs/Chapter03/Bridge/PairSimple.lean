import Bridge.PairPass
import StringsIX.VarIXBulk
import StringsIX.OppStrip

/-!
`ExtraSimple`: at zero displacement the eigenvalue 2cosh(z/2) of the column with an extra pair is simple (05_column.tex:37-43).

At zero displacement every column of the matrix `colM` lies in H ⊗ s^{⊗n} (`colM_range`), where s is the singlet of a temperature
pair and H the space of the extra pair, and on this space the matrix is E_z ⊗ 1 with the matrix E_z = tr_{C²}(Z_z F(0)) of the
extra pair alone (`colM_sings`).  The entries of the L-th power of E_z/(2cosh(z/2)) are the means of the two opposite passes of
length L in the state e^{zN}/(1+e^z)^L (`oneT_pow`).  After removal of the scalar line these passes decay exponentially in L, by
the bound `Caps` for strict dimensions, which has no premise on the infinite chain.  So the powers of the reduced column tend to
zero (`full_decay`), and there is no second vector in the generalized eigenspace.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.PairCol
open Distinct.ColumnTrace.Charge.Grid Distinct.ColumnTrace.Charge.Grid.Extra
open Finset Matrix Filter
open scoped Kronecker Topology
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion StringsIX.Resonance
open Distinct.ColumnTrace (Variables Jets.mixed direction Reduction.rest)
open Step61.Site.Fusion.Spin (scalar)
open Product.ScalarQuotient (Interior)
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge (Spins sing sectionK)
variable {n m R : ℕ} {η v : ℂ}

section vector

theorem wt_amplitude (m : ℕ) (η : ℂ) (j : ℕ) : Step61.Site.Fusion.Spin.wt m η j = Pair.amplitude m η j := by
  induction j with
  | zero => simp [Step61.Site.Fusion.Spin.wt, Pair.amplitude]
  | succ j ih =>
    rw [Step61.Site.Fusion.Spin.wt, ih, Pair.amplitude, Pair.amplitude, Finset.prod_range_succ]
    ring

/-- The scalar line of the extra pair is the vector `Pair.sing` of (3.17). -/
theorem unitLine_sing (i : Opp.Aux m) : Opp.unitLine m η i = Pair.sing m η i.1.val i.2.val := by
  obtain ⟨j, k⟩ := i
  have h : Opp.unitLine m η (j, k) = (1 : Step61.Site.Fusion.Spin.EndSpace m) j k.rev *
    Step61.Site.Fusion.Spin.wt m η k.rev.val := rfl
  have h1 := Nat.le_of_lt_succ j.isLt
  have h2 := Nat.le_of_lt_succ k.isLt
  have h3 : k.rev.val = m - k.val := by rw [Fin.val_rev]; omega
  rw [h, wt_amplitude, Matrix.one_apply, Pair.sing]
  by_cases hj : j = k.rev
  · have h4 : j.val = m - k.val := by rw [hj, h3]
    rw [ite_eq_left hj, one_mul, ite_eq_left (show j.val + k.val = m by omega), hj]
  · rw [ite_eq_right hj, zero_mul, ite_eq_right]
    intro hs
    change j.val + k.val = m at hs
    exact hj (Fin.ext (by rw [h3]; omega))

/-- The product of the singlets of the temperature pairs. -/
def sings (x : Fin n → Distinct.ColumnTrace.Charge.Pair) : ℂ := ∏ k, sing (x k)

/-- The scalar vector e ⊗ s^{⊗n}. -/
def refV (m n : ℕ) (η : ℂ) (q : Label m n) : ℂ := Opp.unitLine m η q.1 * sings q.2

theorem sing_pair (hη : Complex.sinh η ≠ 0) (x : Distinct.ColumnTrace.Charge.Pair) :
    Pair.sing 1 η (x false).toNat (x true).toNat = sing x := by
  have h1 : Step61.Site.Fusion.Spin.p η 1 ≠ 0 := by simpa [Step61.Site.Fusion.Spin.p] using hη
  cases h : x false <;> cases h' : x true <;>
    simp [Pair.sing, Pair.amplitude, sing, Distinct.ColumnTrace.Singlet.sign, h, h', neg_div, div_self h1]

theorem tensor_index (hη : Complex.sinh η ≠ 0) (q : Label m n) :
    tensor (Extra.size n m) η (index q) = refV m n η q := by
  have h1 : Extra.size n m (Fin.last n) = m := by simp [Extra.size]
  have h2 : ∀ k : Fin n, Extra.size n m k.castSucc = 1 := fun k => by simp [Extra.size, Fin.castSucc_ne_last]
  rw [Expansion.tensor, Fin.prod_univ_castSucc, refV, sings, mul_comm, h1, unitLine_sing]
  simp only [index_val, indexVal_last, indexVal_cast, h2, sing_pair hη]
  rfl

/-- The label of the configuration where `tensor` is one. -/
def base (m n : ℕ) : Label m n := ((0, Fin.last m), fun _ b => b)

theorem index_base : index (base m n) = distinguished (Extra.size n m) := by
  symm
  refine index_ext fun j => ?_
  obtain ⟨j, b⟩ := j
  have hv : ∀ j : Distinct.ColumnTrace.Sites (n+1), (distinguished (Extra.size n m) j).val =
      if j.2 then Extra.size n m j.1 else 0 := by
    rintro ⟨j, _ | _⟩ <;> rfl
  rw [hv]
  induction j using Fin.lastCases with
  | last => rw [indexVal_last]; cases b <;> simp [base, Extra.size]
  | cast k => rw [indexVal_cast]; cases b <;> simp [base, Extra.size, Fin.castSucc_ne_last]

theorem sings_base : sings (fun (_ : Fin n) (b : Bool) => b) = 1 :=
  Finset.prod_eq_one fun _ _ => by simp [sing, Distinct.ColumnTrace.Singlet.sign]

theorem unitLine_base : Opp.unitLine m η (0, Fin.last m) = 1 := by
  rw [unitLine_sing]
  exact Pair.sing_zero m η

theorem refV_base : refV m n η (base m n) = 1 := by
  rw [refV, base, unitLine_base, sings_base, one_mul]

end vector

section one
variable (c : Resonance.Model)

/-- The column of the extra pair alone at zero displacement: tr_{C²}(Z_z F(0)). -/
def oneSite (m : ℕ) (z : ℝ) (v : ℂ) : Opp.AuxMat m :=
  closeLast (spinWeight z) (fun d a => Opp.localK m (weights c).η v (scalar m (weights c).η v) (d, a) 0) 1

theorem direct_one : direct (fun _ : Fin n => (1 : Square Bool ℂ)) = 1 := by
  simp [direct]

/-- Entries of the powers of `oneSite` are traces over the chain of the two opposite passes. -/
theorem oneSite_pow (z : ℝ) (v : ℂ) (R : ℕ) (i j : Opp.Aux m) :
    (oneSite c m z v ^ R) i j = Matrix.trace (Highest.tilt R z * Opp.normal m (weights c).η v R i j) := by
  have hE : ∀ A : Opp.AuxMat m, Matrix.trace (A * Matrix.single j i 1) = A i j := fun A => by
    rw [Matrix.trace_mul_single]; simp
  have h := closeLast_back (spinWeight z)
    (fun d a => Opp.localK m (weights c).η v (scalar m (weights c).η v) (d, a) 0) (fun _ : Fin R => (1 : Square Bool ℂ))
    (Matrix.single j i 1)
  rw [back_const, hE, Distinct.ColumnTrace.Charge.Grid.tensor_one, Matrix.mul_one] at h
  refine h.trans ?_
  congr 2
  ext x y
  rw [passE, Matrix.of_apply, back_chain (fun e => Opp.localK m (weights c).η v (scalar m (weights c).η v) e), hE,
    Opp.normal_P, Opp.P_entry]

theorem weight_sum (z : ℝ) : ∑ a, spinWeight z a = character z := by
  rw [Fintype.sum_bool, (spinWeight_twist z).1, (spinWeight_twist z).2, ← twist_character]
  ring

open Gibbs Gibbs.Bond in
theorem tilt_exp (z Δ : ℝ) (R : ℕ) : Highest.tilt R z = NormedSpace.exp (freeExponent 0 z Δ R) := by
  have h := Highest.OpenEnd.tilted z Δ 0 R
  rw [Complex.ofReal_zero, at_time_zero, one_mul] at h
  rw [h]
  simp

theorem tilt_trace (z : ℝ) (R : ℕ) : Matrix.trace (Highest.tilt R z) = character z ^ R := by
  rw [Highest.tilt, tensor_diag, tensor_trace, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Matrix.trace_diagonal,
    weight_sum]

open Gibbs Gibbs.Bond in
/-- (e^{z(N-R/2)}/(2cosh(z/2))^R) is the state at b = 0. -/
theorem trace_mean (z Δ : ℝ) (R : ℕ) (X : Product.Physical R) :
    (character z ^ R)⁻¹ * Matrix.trace (Highest.tilt R z * X) = Centered.mean (freeExponent 0 z Δ R) X := by
  have hk := free_self 0 z Δ R
  have h1 : character z ^ R = (Gibbs.partition (freeExponent 0 z Δ R) : ℂ) := by
    rw [← tilt_trace, tilt_exp z Δ, Cumulant.trace_real hk]
  rw [h1, tilt_exp z Δ, Centered.mean, state, Gibbs.normalized, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  rfl

/-- `oneSite` divided by its eigenvalue 2cosh(z/2). -/
def oneT (m : ℕ) (z : ℝ) (v : ℂ) : Opp.AuxMat m := (character z)⁻¹ • oneSite c m z v

open Gibbs.Bond in
theorem oneT_pow (z Δ : ℝ) (v : ℂ) (R : ℕ) (i j : Opp.Aux m) :
    (oneT c m z v ^ R) i j = Gibbs.Centered.mean (freeExponent 0 z Δ R) (Opp.normal m (weights c).η v R i j) := by
  rw [oneT, smul_pow, Matrix.smul_apply, smul_eq_mul, oneSite_pow, inv_pow, trace_mean z Δ]

theorem mean_add_smul {R : ℕ} (K X Y : Product.Physical R) (a : ℂ) :
    Gibbs.Centered.mean K (X + a • Y) = Gibbs.Centered.mean K X + a * Gibbs.Centered.mean K Y := by
  simp only [Gibbs.Centered.mean, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem oneT_fix (z : ℝ) (hp : Interior m (weights c).η) (hg : scalar m (weights c).η v ≠ 0) :
    oneT c m z v *ᵥ Opp.unitLine m (weights c).η = Opp.unitLine m (weights c).η := by
  funext i
  have h : ∀ j, oneT c m z v i j = Gibbs.Centered.mean (Gibbs.Bond.freeExponent 0 z 0 1) (Opp.normal m (weights c).η v 1 i j) :=
    fun j => by rw [← oneT_pow c z 0 v 1 i j, pow_one]
  have h1 := Opp.normal_unit hp hg 1 i
  have hk := Gibbs.Bond.free_self 0 z 0 1
  rw [Matrix.mulVec, dotProduct]
  simp only [h]
  have h2 : Gibbs.Centered.mean (Gibbs.Bond.freeExponent 0 z 0 1)
      (∑ j, Opp.unitLine m (weights c).η j • Opp.normal m (weights c).η v 1 i j) = Opp.unitLine m (weights c).η i := by
    rw [h1, Gibbs.Centered.mean, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one, Gibbs.Centered.mean_one hk, smul_eq_mul,
      mul_one]
  refine Eq.trans ?_ h2
  simp only [Gibbs.Centered.mean, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  exact sum_congr rfl fun j _ => mul_comm _ _

end one

section decay
variable (c : Resonance.Model)

theorem rest_apply {J : Type} [Fintype J] [DecidableEq J] (x : J) (e : J → ℂ) (A : Matrix J J ℂ) (w : J → ℂ) (i : J) :
    (Reduction.rest x e A *ᵥ w) i = (A *ᵥ w) i - e i * (A *ᵥ w) x := by
  rw [Reduction.rest, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rfl

open Gibbs Gibbs.Bond in
/-- The powers of the reduced one-site matrix tend to zero if the traceless part of the two opposite passes decays in the
state at b = 0. -/
theorem oneT_decay {z : ℝ} {hp : Interior m (weights c).η} (hg : scalar m (weights c).η v ≠ 0) {Δ B δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n i j, Product.freeNorm (Resonance.Model.rootAt 0 z Δ) (Opp.resid hp v n i j) ≤ B * Real.exp (-δ*n)) :
    Tendsto (fun k : ℕ => Reduction.rest (0, Fin.last m) (Opp.unitLine m (weights c).η) (oneT c m z v) ^ k)
      atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  set e := Opp.unitLine m (weights c).η with he
  have hf : oneT c m z v *ᵥ e = (1:ℂ) • e := by rw [one_smul]; exact oneT_fix c z hp hg
  have h1 : ∀ k : ℕ, (Reduction.rest (0, Fin.last m) e (oneT c m z v) ^ (k+1)) i j =
      Centered.mean (freeExponent 0 z Δ (k+1)) (Opp.resid hp v (k+1) i j) -
        e i * Centered.mean (freeExponent 0 z Δ (k+1)) (Opp.resid hp v (k+1) (0, Fin.last m) j) := by
    intro k
    have h2 := congrFun (congrFun (Distinct.ColumnTrace.Reduction.powers (x := (0, Fin.last m)) unitLine_base hf k) i) j
    rw [Matrix.sub_apply, Matrix.vecMulVec_apply, oneT_pow c z Δ, oneT_pow c z Δ] at h2
    have h3 : ∀ i, Opp.normal m (weights c).η v (k+1) i j = Opp.resid hp v (k+1) i j + e i • Opp.rowT hp v (k+1) j :=
      fun i => (sub_add_cancel _ _).symm
    rw [h3 i, h3 (0, Fin.last m), mean_add_smul, mean_add_smul, show e (0, Fin.last m) = 1 from unitLine_base] at h2
    linear_combination -h2
  have hb : Tendsto (fun k : ℕ => (1 + ‖e i‖) * (B * Real.exp (-δ*((k+1:ℕ):ℝ)))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => Real.exp (-δ) ^ (k+1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; linarith)).comp
        (tendsto_add_atTop_nat 1)
    have h3 := (h2.const_mul B).const_mul (1 + ‖e i‖)
    rw [mul_zero, mul_zero] at h3
    refine h3.congr fun k => ?_
    rw [← Real.exp_nat_mul, mul_comm ((k+1:ℕ):ℝ)]
  refine squeeze_zero_norm (fun k => ?_) hb
  rw [h1]
  have hm : ∀ i, ‖Centered.mean (freeExponent 0 z Δ (k+1)) (Opp.resid hp v (k+1) i j)‖ ≤ B * Real.exp (-δ*((k+1:ℕ):ℝ)) :=
    fun i => (Centered.mean_le_freeNorm (H := freeExponent 0 z Δ) (free_self 0 z Δ (k+1)) _).trans (h (k+1) i j)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have := mul_le_mul_of_nonneg_left (hm (0, Fin.last m)) (norm_nonneg (e i))
  linarith [hm i]

end decay

section full
variable (c : Resonance.Model)

theorem closeLast_smul {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] (z : I → ℂ)
    (F : I → I → Square H ℂ) (t : ℂ) (U : Square I ℂ) : closeLast z F (t • U) = t • closeLast z F U := by
  simp only [closeLast, Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun x _ => by congr 1; ring

theorem closeLast_sum {I H Y : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] [Fintype Y] (z : I → ℂ)
    (F : I → I → Square H ℂ) (U : Y → Square I ℂ) : closeLast z F (∑ y, U y) = ∑ y, closeLast z F (U y) := by
  simp only [closeLast, Matrix.sum_apply, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_comm

theorem spins_zero (x y : Fin n → Distinct.ColumnTrace.Charge.Pair) (k : Fin n) :
    entries (spins (weights c) (0 : Variables n)) x y k =
      Matrix.of fun a d => sectionK (weights c) 0 a d (x k) (y k) := by
  ext a d
  simp only [entries, spins, Matrix.of_apply, Pi.zero_apply, shift_zero]

theorem spins_range (x y : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    direct (entries (spins (weights c) (0 : Variables n)) x y) =
      sings x • direct (fun k => Matrix.of fun a d : Bool => sectionK (weights c) 0 a d id (y k)) := by
  have h : ∀ k, entries (spins (weights c) (0 : Variables n)) x y k =
      sing (x k) • Matrix.of fun a d : Bool => sectionK (weights c) 0 a d id (y k) := by
    intro k
    rw [spins_zero]
    ext a d
    rw [Matrix.of_apply, Distinct.ColumnTrace.Charge.ordinary_rank, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
  rw [funext h, direct_smul]
  rfl

theorem spins_sum (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    ∑ y, sings y • direct (entries (spins (weights c) (0 : Variables n)) x y) = sings x • (1 : Square Bool ℂ) := by
  have h : ∀ k, (∑ u : Distinct.ColumnTrace.Charge.Pair, sing u •
      Matrix.of fun a d : Bool => sectionK (weights c) 0 a d (x k) u) = sing (x k) • (1 : Square Bool ℂ) := by
    intro k
    ext a d
    have h1 := congrFun (Distinct.ColumnTrace.Charge.ordinary_sing (shift_physical c) (shift_nonzero c) a d) (x k)
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
    rw [mul_comm (sing (x k)), ← h1]
    exact sum_congr rfl fun u _ => mul_comm _ _
  have h2 := direct_sum (fun (k : Fin n) (u : Distinct.ColumnTrace.Charge.Pair) =>
    sing u • Matrix.of fun a d : Bool => sectionK (weights c) 0 a d (x k) u)
  rw [funext h, direct_smul, direct_one] at h2
  rw [show sings x = ∏ k, sing (x k) from rfl, h2]
  refine sum_congr rfl fun y _ => ?_
  rw [direct_smul, funext (spins_zero c x y)]
  rfl

/-- At zero displacement every column of the matrix lies in H ⊗ s^{⊗n}. -/
theorem colM_range (z : ℝ) (v : ℂ) (w : Label m n → ℂ) (i : Opp.Aux m) (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    (colM c m z v 0 *ᵥ w) (i, x) = sings x * (colM c m z v 0 *ᵥ w) (i, fun _ b => b) := by
  have h : ∀ x (r : Label m n), colM c m z v 0 (i, x) r = sings x *
      closeLast (spinWeight z) (fun d a => Opp.localK m (weights c).η v (scalar m (weights c).η v) (d, a) 0)
        (direct (fun k => Matrix.of fun a d : Bool => sectionK (weights c) 0 a d id (r.2 k))) i r.1 := by
    rintro x ⟨j, y⟩
    rw [colM, rotatedLast_apply]
    have h1 := spins_range c x y
    rw [show (0 : ℂ × Variables n).2 = 0 from rfl, show (0 : ℂ × Variables n).1 = 0 from rfl]
    change closeLast _ _ (direct (entries (spins (weights c) (0 : Variables n)) x y)) i j = _
    rw [h1, closeLast_smul, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [h x r, h _ r, sings_base, one_mul, mul_assoc]

/-- On H ⊗ s^{⊗n} the matrix at zero displacement acts as the one-site matrix on H. -/
theorem colM_sings (z : ℝ) (v : ℂ) (h : Opp.Aux m → ℂ) (i : Opp.Aux m) (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    (colM c m z v 0 *ᵥ fun r => h r.1 * sings r.2) (i, x) = (oneSite c m z v *ᵥ h) i * sings x := by
  let F (d a : Bool) := Opp.localK m (weights c).η v (scalar m (weights c).η v) (d, a) 0
  have h1 : ∀ j y, colM c m z v 0 (i, x) (j, y) =
      closeLast (spinWeight z) F (direct (entries (spins (weights c) (0 : Variables n)) x y)) i j := by
    intro j y
    rw [colM, rotatedLast_apply]
    rfl
  have h2 : ∀ j, ∑ y, colM c m z v 0 (i, x) (j, y) * (h j * sings y) = oneSite c m z v i j * h j * sings x := by
    intro j
    have h3 := congrArg (fun U => closeLast (spinWeight z) F U i j) (spins_sum c x)
    simp only [closeLast_sum, closeLast_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h3
    have h4 : oneSite c m z v i j = closeLast (spinWeight z) F 1 i j := rfl
    rw [h4]
    simp only [h1]
    calc ∑ y, closeLast (spinWeight z) F (direct (entries (spins (weights c) (0 : Variables n)) x y)) i j * (h j * sings y)
        = h j * ∑ y, sings y * closeLast (spinWeight z) F (direct (entries (spins (weights c) (0 : Variables n)) x y)) i j := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun y _ => by ring
      _ = _ := by rw [h3]; ring
  have h5 : (colM c m z v 0 *ᵥ fun r => h r.1 * sings r.2) (i, x) =
      ∑ j, ∑ y, colM c m z v 0 (i, x) (j, y) * (h j * sings y) := by
    rw [Matrix.mulVec, dotProduct]
    exact Fintype.sum_prod_type _
  rw [h5]
  simp only [h2]
  rw [← Finset.sum_mul]
  rfl

/-- The column at zero displacement divided by its eigenvalue 2cosh(z/2). -/
def fullA (m n : ℕ) (z : ℝ) (v : ℂ) : Square (Label m n) ℂ := (character z)⁻¹ • colM c m z v 0

theorem fullA_range (z : ℝ) (v : ℂ) (w : Label m n → ℂ) (i : Opp.Aux m) (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    (fullA c m n z v *ᵥ w) (i, x) = sings x * (fullA c m n z v *ᵥ w) (i, fun _ b => b) := by
  simp only [fullA, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [colM_range]
  ring

theorem fullA_sings (z : ℝ) (v : ℂ) (h : Opp.Aux m → ℂ) (i : Opp.Aux m) (x : Fin n → Distinct.ColumnTrace.Charge.Pair) :
    (fullA c m n z v *ᵥ fun r => h r.1 * sings r.2) (i, x) = (oneT c m z v *ᵥ h) i * sings x := by
  simp only [fullA, oneT, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [colM_sings]
  ring

/-- The powers of the reduced column at zero displacement tend to zero, for every number n of temperature pairs. -/
theorem full_decay (n : ℕ) {z : ℝ} {hp : Interior m (weights c).η} (hg : scalar m (weights c).η v ≠ 0) {Δ B δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n i j, Product.freeNorm (Resonance.Model.rootAt 0 z Δ) (Opp.resid hp v n i j) ≤ B * Real.exp (-δ*n)) :
    Tendsto (fun k : ℕ => Reduction.rest (base m n) (refV m n (weights c).η) (fullA c m n z v) ^ k) atTop (𝓝 0) := by
  have hT := oneT_decay c hg hδ h
  set N := Reduction.rest (base m n) (refV m n (weights c).η) (fullA c m n z v)
  set T := Reduction.rest (0, Fin.last m) (Opp.unitLine m (weights c).η) (oneT c m z v)
  let g (w : Label m n → ℂ) (i : Opp.Aux m) : ℂ := (fullA c m n z v *ᵥ w) (i, fun _ b => b) -
    Opp.unitLine m (weights c).η i * (fullA c m n z v *ᵥ w) (base m n)
  have h1 : ∀ w, N *ᵥ w = fun r => g w r.1 * sings r.2 := by
    intro w
    funext r
    obtain ⟨i, x⟩ := r
    rw [rest_apply, fullA_range, refV]
    ring
  have h2 : ∀ f : Opp.Aux m → ℂ, (N *ᵥ fun r => f r.1 * sings r.2) = fun r => (T *ᵥ f) r.1 * sings r.2 := by
    intro f
    funext r
    obtain ⟨i, x⟩ := r
    rw [rest_apply, fullA_sings, base, fullA_sings, rest_apply, refV, sings_base]
    ring
  have h3 : ∀ (k : ℕ) w, N^(k+1) *ᵥ w = fun r => (T^k *ᵥ g w) r.1 * sings r.2 := by
    intro k w
    induction k with
    | zero => rw [zero_add, pow_one, h1, pow_zero, Matrix.one_mulVec]
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, h2, Matrix.mulVec_mulVec, ← pow_succ']
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr fun s => ?_
  have h4 : ∀ k : ℕ, (N^(k+1)) r s = (∑ j, (T^k) r.1 j * g (Pi.single s 1) j) * sings r.2 := by
    intro k
    have h5 := congrFun (h3 k (Pi.single s 1)) r
    rw [Matrix.mulVec_single_one] at h5
    exact h5
  have h6 : Tendsto (fun k : ℕ => (∑ j, (T^k) r.1 j * g (Pi.single s 1) j) * sings r.2) atTop
      (𝓝 ((∑ _j : Opp.Aux m, 0) * sings r.2)) := by
    refine (tendsto_finsetSum _ fun j _ => ?_).mul_const _
    have h7 := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hT r.1) j).mul_const (g (Pi.single s 1) j)
    rw [Matrix.zero_apply, zero_mul] at h7
    exact h7
  rw [Finset.sum_const_zero, zero_mul] at h6
  exact h6.congr fun k => (h4 k).symm

theorem shiftT_zero : shiftT c (0 : ℂ × Variables n) = 0 := by
  funext j
  induction j using Fin.lastCases with
  | last => rw [shiftT_last]; rfl
  | cast k => rw [shiftT_cast]; exact shift_zero _

/-- The spectral parameter v = (u - Dη)/2 of the pass of the extra pair of dimension D = m + 1 with centre u. -/
abbrev par (m : ℕ) (a : Angle) (u : ℂ) : ℂ := (u - ((m+1:ℕ):ℂ)*a.η)/2

/-- The reduced operator of `Extra.simple` in the coordinates `index`. -/
theorem reduced_grid (a : Angle) (m n : ℕ) (z : ℝ) (u : ℂ) (q : Expansion.Vector (mult n m)) (r : Label m n) :
    Extra.reduced n m a z u q (index r) =
      (Reduction.rest (base m n) (refV m n a.η) (fullA a.model m n z (par m a u)) *ᵥ fun r => q (index r)) r := by
  have h : ∀ r : Label m n, W (Extra.size n m) a.η z (Extra.center n u) 0 q (index r) =
      (colM a.model m z (par m a u) 0 *ᵥ fun r => q (index r)) r := by
    intro r
    have h1 := W_grid a.model z u (0 : ℂ × Variables n) q r
    rw [shiftT_zero] at h1
    exact h1
  rw [rest_apply, ← tensor_index a.nonzero, fullA]
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [← h, ← h, index_base]
  change (character z)⁻¹ * (_ - _ * _) = _
  ring

theorem reduced_iterate (a : Angle) (m n : ℕ) (z : ℝ) (u : ℂ) (q : Expansion.Vector (mult n m)) (l : ℕ) (r : Label m n) :
    (Extra.reduced n m a z u)^[l] q (index r) =
      ((Reduction.rest (base m n) (refV m n a.η) (fullA a.model m n z (par m a u)))^l *ᵥ fun r => q (index r)) r := by
  induction l generalizing r with
  | zero => rw [pow_zero, Matrix.one_mulVec]; rfl
  | succ l ih => rw [Function.iterate_succ_apply', reduced_grid, funext ih, pow_succ', Matrix.mulVec_mulVec]

end full

section strict
open Step61.Site.Fusion.Spin.MetricForm
open Product.PassNorm (Admissible)
variable {M : ℕ} {t x y : ℝ} {phaseBit : Bool} {u : ℂ}

theorem angle_eta (a : Angle) : a.η = Line.anisotropy a.t := mul_comm _ _

/-- For D = M + 2 the spectral parameter of the extra pair is the one in the definition of d_D. -/
theorem par_start (a : Angle) (M : ℕ) (u : ℂ) : par (M+1) a u = Inversion.Reorder.Fusion.Twisted.start M a.t u := by
  rw [par, Inversion.Reorder.Fusion.Twisted.start, angle_eta]
  push_cast
  ring

theorem par_point (a : Angle) (M : ℕ) (phaseBit : Bool) (u : ℂ) :
    par (M+1) a u = Line.point (M+1) phaseBit a.t u.re (u.im - Line.phase phaseBit) :=
  (par_start a M u).trans (Resonance.Opp.General.start_eq M phaseBit a.t)

theorem resid_decay (hη : η = Line.anisotropy t) (hv : v = Line.point (M+1) phaseBit t x y) (hp : Interior (M+1) η)
    (ha : Admissible (M+1) phaseBit t y) (hx : x ≠ 0) (z Δ : ℝ) : ∃ B δ : ℝ, 0 < δ ∧
      ∀ n i j, Product.freeNorm (Resonance.Model.rootAt 0 z Δ) (Opp.resid hp v n i j) ≤ B * Real.exp (-δ*n) := by
  subst hη hv
  obtain ⟨B, K, δ, h⟩ := Opp.strict_caps 0 z Δ ha hx hp
  exact ⟨B, δ, h.self_of_nhds.dg, fun n i j => (h.self_of_nhds.res n i j).fwd⟩

theorem interior_of (hη : η = Line.anisotropy t) (ha : Admissible (M+1) phaseBit t y) : Interior (M+1) η := by
  subst hη
  exact Product.Recovery.interior_nonzero ha.positive

theorem scalar_ne (hη : η = Line.anisotropy t) (hv : v = Line.point (M+1) phaseBit t x y) (hx : x ≠ 0) :
    scalar (M+1) η v ≠ 0 := by
  subst hη hv
  exact Product.ScalarQuotient.scalar_ne_point _ _ _ _ hx

/-- Admissible dimensions satisfy M+2 ≤ s, since sin(st) = 0. -/
theorem size_lt (a : Angle) (ha : Admissible (M+1) phaseBit a.t y) : M+1 < a.s := by
  by_contra h
  have h1 := interior_of (angle_eta a) ha a.s (Nat.zero_lt_of_lt a.denom) (not_lt.mp h)
  refine h1 ?_
  have h2 : (a.s : ℂ) * a.η = ((a.p : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I := by
    have hs : (a.s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt a.denom).ne'
    simp only [Angle.η, Angle.t]
    push_cast
    field_simp
  rw [Step61.Site.Fusion.Spin.p, h2, Complex.sinh_mul_I, Complex.sin_int_mul_pi, zero_mul]

/-- The powers of the reduced column tend to zero, for every angle t = πp/s, every dimension M+2 of the extra pair with a strict
phase φ, all real z, every number n of temperature pairs, and every centre u = x + i(φ+y), x ≠ 0, in the strip of that phase. -/
theorem strict_decay (a : Angle) (n : ℕ) (z : ℝ) (hu : u.re ≠ 0)
    (ha : Admissible (M+1) phaseBit a.t (u.im - Line.phase phaseBit)) :
    Tendsto (fun k : ℕ => Reduction.rest (base (M+1) n) (refV (M+1) n a.η) (fullA a.model (M+1) n z (par (M+1) a u)) ^ k)
      atTop (𝓝 0) := by
  have hv := par_point a M phaseBit u
  have hp : Interior (M+1) (weights a.model).η := interior_of (angle_eta a) ha
  obtain ⟨B, δ, hδ, hr⟩ := resid_decay (angle_eta a) hv hp ha hu z (Real.cos a.t)
  exact full_decay a.model n (scalar_ne (angle_eta a) hv hu) hδ hr

/-- **The eigenvalue 2cosh(z/2) of the column (3.18) with an extra pair is simple at zero displacement** (05_column.tex:37-43),
for every number n of temperature pairs, every angle t = πp/s, every dimension M+2 of the extra pair with a strict phase φ, all
real z, and every centre u = x + i(φ+y), x ≠ 0, in the strip of that phase.  No premise on the infinite chain is used. -/
theorem extraSimple (a : Angle) (z : ℝ) (hu : u.re ≠ 0)
    (ha : Admissible (M+1) phaseBit a.t (u.im - Line.phase phaseBit)) : ExtraSimple (M+1) a z u := by
  intro n
  have hd := strict_decay a n z hu ha
  refine Extra.simple (size_lt a ha) hu fun q i => ?_
  obtain ⟨r, rfl⟩ := (index (m := M+1) (n := n)).surjective i
  have h1 : Tendsto (fun l : ℕ => ∑ s, ((Reduction.rest (base (M+1) n) (refV (M+1) n a.η)
      (fullA a.model (M+1) n z (par (M+1) a u)))^l) r s * q (index s)) atTop (𝓝 (∑ _s : Label (M+1) n, 0)) := by
    refine tendsto_finsetSum _ fun s _ => ?_
    have h2 := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd r) s).mul_const (q (index s))
    rw [Matrix.zero_apply, zero_mul] at h2
    exact h2
  rw [Finset.sum_const_zero] at h1
  exact h1.congr fun l => (reduced_iterate a (M+1) n z u q l r).symm

end strict

#print axioms full_decay
#print axioms strict_decay
#print axioms extraSimple
end XXZ.AnnalsGibbs.TBA.Bridge.PairCol
end
