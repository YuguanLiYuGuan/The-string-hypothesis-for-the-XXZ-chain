import Bridge.PairAxisGrid

/-!
The trace formula (3.18) of the column (05_column.tex:13-14, 27-36), for every weight of the model.

For a pair of dimension d = m + 1 with centre ζ and displacement λ put v = (ζ - dη)/2, G_d(ζ) = s(v + dη) s(v), and let
K(λ) = G_d(ζ)⁻¹ L_m^A(v + η + λ/4) L_m^B(v - λ/4) be the matrix (3.7) on one site and two auxiliary spaces of dimension d
(`AxPass.localF`, L_m as in (2.1)).  On the chain of L sites

  P_{d,L}(λ; ζ) = tr_{AB}(K_L(λ) ⋯ K_1(λ))      (`passP`),

and for a finite family of pairs (d_ν, ζ_ν, λ_ν), ν = 1, …, n, with Z_z = diag(e^{-z/2}, e^{z/2}) in the basis ↑, ↓,

  W = tr_{ℂ²}(Z_z ∏_ν K^{(ν)}(λ_ν)),      Tr(e^{z(N-L/2)} ∏_ν P_{d_ν,L}(λ_ν; ζ_ν)) = Tr W^L,

where N is the number of down spins.  W is the matrix `colM` of the operator `AxisPair.colF`, the column for which the simple
eigenvalue and (3.19) are stated.

* `colM_apply`, `colM_mulVec`: the first formula, and `colM` is the matrix of `colF`;
* `column_trace`: the second formula for every finite family of pairs;
* `column_trace_thermal`, `column_trace_extra`: n temperature pairs d = 2, ζ = 0, λ_i = 2[1]β_i, without and with an extra pair.

Order of the factors.  Both products over ν are taken from left to right in the order ν = 1, …, n, as in (3.18).  No
commutation of the operators P is used.  The family is arbitrary, so the formula holds for every order of the pairs, with the
same order on both sides.  The sites stand in the order K_L ⋯ K_1.

Scalars.  G_d(ζ) is divided out in each K, that is, L times in P_{d,L} and once for each pair and site in W, where `colF`
divides by ∏_ν G_{d_ν}(ζ_ν).  Hence the two sides agree without a further factor, and without a condition on η, ζ_ν, λ_ν, z, L.
The formula of the paper needs G_{d_ν}(ζ_ν) ≠ 0 to have a meaning; in Lean 0⁻¹ = 0.  For a temperature pair G_2(0) = -[1]²,
which is not zero if s(η) ≠ 0.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Finset Matrix
open Distinct.ColumnTrace.Charge.Grid
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion StringsIX.Resonance
open Distinct.ColumnTrace (Variables Sites pairs)
open AxisPair (gateF productF colF denF par)
open AxPass (localF blockF scalarF)

local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

/-! ### Products of local matrices -/

section sites
variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
variable {T : J → Type} [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)]

/-- K_j on the tensor product of the spaces ℂ^{T_i} and one more space: the matrix K on the factor j and the additional space, the
identity on the factors i ≠ j.  The entry K j a b is the block of K between the basis vectors a and b of the factor j. -/
def siteAt (K : ∀ j, T j → T j → Matrix ι ι ℂ) (j : J) : Matrix ((∀ i, T i) × ι) ((∀ i, T i) × ι) ℂ :=
  Matrix.of fun x y => if ∀ i, i ≠ j → x.1 i = y.1 i then K j (x.1 j) (y.1 j) x.2 y.2 else 0

theorem siteAt_mulVec (K : ∀ j, T j → T j → Matrix ι ι ℂ) (j : J) (G : (∀ i, T i) × ι → ℂ) (x : ∀ i, T i) (a : ι) :
    (siteAt K j *ᵥ G) (x, a) = ∑ r : T j, ∑ c, K j (x j) r a c * G (Function.update x j r, c) := by
  have h : ∀ y : ∀ i, T i, ∑ c, siteAt K j (x, a) (y, c) * G (y, c) =
      if ∀ i, i ≠ j → x i = y i then ∑ c, K j (x j) (y j) a c * G (y, c) else 0 := fun y => by
    simp only [siteAt, Matrix.of_apply]
    split_ifs <;> simp
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [h]
  rw [← Finset.sum_filter]
  have hu : ∀ y : ∀ i, T i, (∀ i, i ≠ j → x i = y i) → Function.update x j (y j) = y := fun y hy => by
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi, hy i hi]
  refine Finset.sum_nbij' (fun y => y j) (fun r => Function.update x j r) (fun _ _ => Finset.mem_univ _) (fun r _ => ?_)
    (fun y hy => hu y (Finset.mem_filter.mp hy).2) (fun r _ => by simp) (fun y hy => ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => (Function.update_of_ne hi _ _).symm⟩
  · simp only [hu y (Finset.mem_filter.mp hy).2]

/-- The entries of a product of the K_j over different factors j are the entries of the product of the blocks K_j(x_j, y_j) in the
same order. -/
theorem siteAt_prod (K : ∀ j, T j → T j → Matrix ι ι ℂ) (l : List J) (hl : l.Nodup) (x y : ∀ i, T i) (a b : ι) :
    (l.map (siteAt K)).prod (x, a) (y, b) =
      if ∀ i, i ∉ l → x i = y i then (l.map fun i => K i (x i) (y i)).prod a b else 0 := by
  induction l generalizing x a with
  | nil =>
    by_cases h : x = y
    · subst h
      simp [Matrix.one_apply]
    · rw [ite_eq_right fun h' => h (funext fun i => h' i List.not_mem_nil)]
      simp [h]
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    have h := siteAt_mulVec K j (fun p => (l.map (siteAt K)).prod p (y, b)) x a
    rw [List.map_cons, List.prod_cons]
    refine h.trans ?_
    simp only [ih hl]
    rw [Finset.sum_eq_single (y j) (fun r _ hr => Finset.sum_eq_zero fun c _ => by
      rw [ite_eq_right fun h => hr (by simpa using h j hj), mul_zero]) (fun h => (h (Finset.mem_univ _)).elim)]
    have e1 : (∀ i, i ∉ l → Function.update x j (y j) i = y i) ↔ ∀ i, i ∉ j :: l → x i = y i := by
      constructor
      · intro h i hi
        rw [List.mem_cons, not_or] at hi
        rw [← h i hi.2, Function.update_of_ne hi.1]
      · intro h i hi
        by_cases he : i = j
        · subst he; simp
        · rw [Function.update_of_ne he]
          exact h i (by simp [he, hi])
    have e2 : l.map (fun i => K i (Function.update x j (y j) i) (y i)) = l.map fun i => K i (x i) (y i) :=
      List.map_congr_left fun i hi => by
        have he : i ≠ j := fun he => hj (he ▸ hi)
        rw [Function.update_of_ne he]
    simp only [e1, e2]
    by_cases hc : ∀ i, i ∉ j :: l → x i = y i
    · simp only [ite_eq_left hc]
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    · simp only [ite_eq_right hc, mul_zero, Finset.sum_const_zero]

end sites

/-! ### The operators P on the chain -/

/-- **P_{d,L}(λ; ζ) = tr_{AB}(K_L(λ) ⋯ K_1(λ))** (05_column.tex:13-14) on the chain of L sites, d = m + 1, for the weight W.
K_j is the matrix (3.7), with the scalar G_d(ζ) divided out, on the site j and the two auxiliary spaces A, B. -/
def passP (W : Q.Weights) (m L : ℕ) (ζ s : ℂ) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  Matrix.of fun x y => ∑ i : Opp.Aux m, ((List.finRange L).reverse.map
    (siteAt (T := fun _ : Fin L => Bool) fun _ a b => localF W.s m W.η (par W m ζ) (a, b) s)).prod (x, i) (y, i)

theorem passP_apply (W : Q.Weights) (m L : ℕ) (ζ s : ℂ) (x y : Fin L → Bool) :
    passP W m L ζ s x y = Matrix.trace (back fun j => localF W.s m W.η (par W m ζ) (x j, y j) s) := by
  rw [passP, Matrix.of_apply, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [siteAt_prod _ _ (List.nodup_reverse.mpr (List.nodup_finRange L)),
    ite_eq_left fun j hj => (hj (List.mem_reverse.mpr (List.mem_finRange j))).elim]
  rfl

/-- e^{z(N - L/2)} on the chain of L sites, N the number of down spins; `true` is ↓. -/
def weightN (L : ℕ) (z : ℂ) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  Matrix.diagonal fun x => Complex.exp (z * (∑ j, ((x j).toNat : ℂ) - L/2))

theorem weightN_eq (L : ℕ) (z : ℝ) : weightN L z = Matrix.diagonal (ordinaryWeights L (spinWeight z)) := by
  have h : ∀ b : Bool, spinWeight z b = Complex.exp (z * ((b.toNat : ℂ) - 1/2)) := fun b => by
    cases b
    · rw [(PairCol.spinWeight_twist z).1, Distinct.ColumnTrace.twist]
      congr 1; simp; ring
    · rw [(PairCol.spinWeight_twist z).2, Distinct.ColumnTrace.twist, ← Complex.exp_add]
      congr 1; simp; ring
  refine congrArg Matrix.diagonal (funext fun x => ?_)
  simp only [ordinaryWeights, h, ← Complex.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  congr 2
  ring

/-! ### Exchange of the two orders of the trace -/

section exchange
variable {N L : ℕ} {I : Type} [Fintype I] [DecidableEq I] {T : Fin N → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]

/-- The tensor product of matrices on N spaces of different dimensions. -/
def tensorD (A : ∀ i, Matrix (T i) (T i) ℂ) : Matrix (∀ i, T i) (∀ i, T i) ℂ := Matrix.of fun x y => ∏ i, A i (x i) (y i)

theorem tensorD_back (f : Fin L → ∀ i, Matrix (T i) (T i) ℂ) :
    back (fun j => tensorD (f j)) = tensorD fun i => back fun j => f j i := by
  induction L with
  | zero =>
    ext x y
    simp only [back, tensorD, List.finRange_zero, List.reverse_nil, List.map_nil, List.prod_nil, Matrix.of_apply]
    by_cases h : x = y
    · subst h; simp
    · rw [Matrix.one_apply_ne h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      have h0 : (1 : Matrix (T i) (T i) ℂ) (x i) (y i) = 0 := Matrix.one_apply_ne hi
      exact (Finset.prod_eq_zero (Finset.mem_univ i) h0).symm
  | succ L ih =>
    simp only [back_succ, ih fun j => f j.succ]
    ext x y
    simp only [tensorD, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun i (u : T i) => back (fun j => f j.succ i) (x i) u * f 0 i u (y i)).symm

theorem tensorD_trace (A : ∀ i, Matrix (T i) (T i) ℂ) : Matrix.trace (tensorD A) = ∏ i, Matrix.trace (A i) := by
  simp only [Matrix.trace, tensorD, Matrix.diag_apply, Matrix.of_apply]
  exact (Fintype.prod_sum fun i (u : T i) => A i u u).symm

/-- A rectangular array of matrices P_i(a, b), i = 1, …, N, on L sites: the trace over the sites of the product of the N rows is
the trace of the L-th power of the column.  The spaces of the rows may have different dimensions. -/
theorem exchangeD (z : I → ℂ) (P : ∀ i, I → I → Matrix (T i) (T i) ℂ) (L : ℕ) :
    Matrix.trace (Matrix.diagonal (ordinaryWeights L z) *
        direct fun i => Matrix.of fun x y => Matrix.trace (back fun j => P i (x j) (y j))) =
      Matrix.trace ((Matrix.of fun x y : ∀ i, T i => Matrix.trace (Matrix.diagonal z *
        direct fun i => Matrix.of fun a b => P i a b (x i) (y i))) ^ L) := by
  have hV : (Matrix.of fun x y : ∀ i, T i => Matrix.trace (Matrix.diagonal z *
      direct fun i => Matrix.of fun a b => P i a b (x i) (y i))) =
      ∑ a : Choices N I, weight z a • tensorD fun i => P i (a i).1 (a i).2 := by
    ext x y
    refine (weighted_sum z fun i => Matrix.of fun a b => P i a b (x i) (y i)).trans ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorD, Matrix.of_apply]
  rw [hV, ← back_const, back_sum (fun (_ : Fin L) (a : Choices N I) => weight z a • tensorD fun i => P i (a i).1 (a i).2),
    Matrix.trace_sum]
  refine (weighted_sum (ordinaryWeights L z) _).trans ?_
  rw [← Equiv.sum_comp collectSites]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [back_smul (fun j => weight z (b j)), tensorD_back fun j i => P i (b j i).1 (b j i).2, factor_plain, Matrix.trace_smul,
    smul_eq_mul, tensorD_trace]
  rfl

end exchange

/-! ### The gates of the column -/

section gates
variable {f : ℂ → ℂ} {N : ℕ} (d : Fin N → ℕ)

/-- The configurations of the column as the two heights of each pair. -/
def heights : Config (mult d) ≃ ∀ ν, Opp.Aux (d ν) where
  toFun q ν := (q (ν, false), q (ν, true))
  invFun x j := match j with
    | (ν, false) => (x ν).1
    | (ν, true) => (x ν).2
  left_inv q := by
    funext ⟨ν, b⟩
    cases b <;> rfl
  right_inv x := rfl

theorem put_heights (x : ∀ ν, Opp.Aux (d ν)) (ν : Fin N) (e : Bool) (l : Fin (d ν + 1)) :
    put (mult d) ((heights d).symm x) (ν, e) l.val =
      (heights d).symm (Function.update x ν (if e then ((x ν).1, l) else (l, (x ν).2))) := by
  funext ⟨κ, b⟩
  apply Fin.ext
  by_cases h : (κ, b) = (ν, e)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [put_val (mult d) _ _ _ (Nat.le_of_lt_succ l.isLt)]
    cases b <;> simp [heights]
  · rw [put_other (mult d) _ _ _ h]
    by_cases hκ : κ = ν
    · subst hκ
      cases b <;> cases e <;> simp [heights] at h ⊢
    · cases b <;> simp [heights, Function.update_of_ne hκ]

/-- One gate of the column in terms of the heights. -/
theorem gateF_heights (h0 : f 0 = 0) (η u : ℂ) (ν : Fin N) (e : Bool) (g : Expansion.Joint (mult d)) (b : Bool)
    (x : ∀ ν, Opp.Aux (d ν)) :
    gateF f (mult d) η u (ν, e) g b ((heights d).symm x) = ∑ a : Bool, ∑ l : Fin (d ν + 1),
      blockF f (d ν) η u b a (if e then (x ν).2 else (x ν).1) l *
        g a ((heights d).symm (Function.update x ν (if e then ((x ν).1, l) else (l, (x ν).2)))) := by
  rw [AxisPair.gateF_act _ h0]
  refine Eq.trans ?_ ((PairAxis.actF_block (m := d ν) h0 η u (if e then (x ν).2 else (x ν).1) b fun j a =>
    g a (put (mult d) ((heights d).symm x) (ν, e) j)).trans ?_)
  · cases e <;> rfl
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by rw [put_heights]

/-- The product of the two gates of the pair ν with the arguments v(ν, 0), v(ν, 1), between two choices of the heights, as a
matrix in the auxiliary spin 1/2. -/
def pairG (f : ℂ → ℂ) (η : ℂ) (v : Sites N → ℂ) (ν : Fin N) (p r : Opp.Aux (d ν)) : Matrix Bool Bool ℂ :=
  Matrix.of fun b a => (∑ e, Step61.Site.Fusion.Spin.Pass.pair (blockF f (d ν) η (v (ν, false)) b e)
    (blockF f (d ν) η (v (ν, true)) e a)) p r

theorem gateF_pair (h0 : f 0 = 0) (η : ℂ) (v : Sites N → ℂ) (ν : Fin N) (g : Expansion.Joint (mult d)) (b : Bool)
    (x : ∀ ν, Opp.Aux (d ν)) :
    gateF f (mult d) η (v (ν, false)) (ν, false) (gateF f (mult d) η (v (ν, true)) (ν, true) g) b ((heights d).symm x) =
      (siteAt (pairG d f η v) ν *ᵥ fun p => g p.2 ((heights d).symm p.1)) (x, b) := by
  rw [gateF_heights d h0, siteAt_mulVec]
  simp only [gateF_heights d h0, Bool.false_eq_true, ite_false, ite_true, Function.update_self, Function.update_idem, pairG,
    Matrix.of_apply, Matrix.sum_apply, Step61.Site.Fusion.Spin.Pass.pair, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  rw [PairCol.four_sums, Finset.sum_comm]
  exact sum_congr rfl fun l _ => Finset.sum_comm.trans (sum_congr rfl fun r _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun e _ => by ring)

/-- The ordered product of the gates of the pairs in a list. -/
theorem productF_pairs (h0 : f 0 = 0) (η : ℂ) (v : Sites N → ℂ) (g : Expansion.Joint (mult d)) (l : List (Fin N)) (b : Bool)
    (x : ∀ ν, Opp.Aux (d ν)) :
    productF f (mult d) η v (l.product [false, true]) g b ((heights d).symm x) =
      ((l.map (siteAt (pairG d f η v))).prod *ᵥ fun p => g p.2 ((heights d).symm p.1)) (x, b) := by
  induction l generalizing b x with
  | nil => rw [List.map_nil, List.prod_nil, Matrix.one_mulVec]; rfl
  | cons ν l ih =>
    refine (gateF_pair d h0 η v ν (productF f (mult d) η v (l.product [false, true]) g) b x).trans ?_
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    exact congrFun (congrArg (siteAt (pairG d f η v) ν *ᵥ ·) (funext fun p => ih p.2 p.1)) (x, b)

end gates

/-! ### The matrix W and the trace formula -/

section column
variable (W : Q.Weights) {N : ℕ} (d : Fin N → ℕ) (z : ℝ) (ζ δ : Fin N → ℂ)

/-- The entry of tr_{ℂ²}(Z_z ∏_ν K^{(ν)}(λ_ν)) between two choices of the heights of the pairs. -/
def colV (x y : ∀ ν, Opp.Aux (d ν)) : ℂ :=
  Matrix.trace (Matrix.diagonal (spinWeight z) * direct fun ν => Matrix.of fun a b =>
    localF W.s (d ν) W.η (par W (d ν) (ζ ν)) (a, b) (δ ν) (x ν) (y ν))

theorem colF_sum (w : Expansion.Vector (mult d)) (x : ∀ ν, Opp.Aux (d ν)) :
    colF W.s d W.η z ζ δ w ((heights d).symm x) = ∑ y, colV W d z ζ δ x y * w ((heights d).symm y) := by
  let o := Expansion.origin (mult d) W.η (Expansion.centers W.η ζ δ) 0
  have hp : ∀ b : Bool, productF W.s (mult d) W.η o (pairs N) (entry (mult d) b w) b ((heights d).symm x) =
      ∑ y, (direct fun ν => pairG d W.s W.η o ν (x ν) (y ν)) b b * w ((heights d).symm y) := by
    intro b
    refine (productF_pairs d W.zero W.η o (entry (mult d) b w) (List.finRange N) b x).trans ?_
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [entry, ha]) (fun h => (h (Finset.mem_univ _)).elim),
      siteAt_prod _ _ (List.nodup_finRange N), ite_eq_left fun j hj => (hj (List.mem_finRange j)).elim]
    simp only [entry, ite_true]
    rfl
  have hd : (denF W.s d W.η ζ)⁻¹ = ∏ ν, (scalarF W.s (d ν) W.η (par W (d ν) (ζ ν)))⁻¹ := by
    rw [denF, Finset.prod_inv_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun ν _ => mul_comm _ _)
  have hk : ∀ y, colV W d z ζ δ x y = (denF W.s d W.η ζ)⁻¹ * ∑ b : Bool, spinWeight z b *
      (direct fun ν => pairG d W.s W.η o ν (x ν) (y ν)) b b := by
    intro y
    have h1 : (fun ν => Matrix.of fun a b => localF W.s (d ν) W.η (par W (d ν) (ζ ν)) (a, b) (δ ν) (x ν) (y ν)) =
        fun ν => (scalarF W.s (d ν) W.η (par W (d ν) (ζ ν)))⁻¹ • pairG d W.s W.η o ν (x ν) (y ν) := by
      funext ν
      ext a b
      have ha : o (ν, false) = par W (d ν) (ζ ν) + W.η + δ ν / 4 := first_argument d W.η ζ δ ν
      have hb : o (ν, true) = par W (d ν) (ζ ν) - δ ν / 4 := second_argument d W.η ζ δ ν
      simp only [localF, pairG, Matrix.of_apply, Matrix.smul_apply, ha, hb]
    rw [colV, h1, direct_smul, hd, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  have hl : colF W.s d W.η z ζ δ w ((heights d).symm x) = (denF W.s d W.η ζ)⁻¹ * (Distinct.ColumnTrace.twist z 1 *
      (productF W.s (mult d) W.η o (pairs N) (entry (mult d) false w) false ((heights d).symm x) +
        Complex.exp z * productF W.s (mult d) W.η o (pairs N) (entry (mult d) true w) true ((heights d).symm x))) := rfl
  rw [hl, hp, hp]
  simp only [hk, Fintype.sum_bool, (PairCol.spinWeight_twist z).1, (PairCol.spinWeight_twist z).2, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The matrix of the operator W of (3.18), `AxisPair.colF`, for the pairs of dimensions d_ν + 1 with the centres ζ_ν and the
displacements δ_ν, in the basis of the configurations of the auxiliary spaces. -/
def colM : Matrix (Config (mult d)) (Config (mult d)) ℂ := Matrix.of fun q r => colF W.s d W.η z ζ δ (Pi.single r 1) q

/-- **W = tr_{ℂ²}(Z_z ∏_ν K^{(ν)}(λ_ν))**, the first formula of (3.18), entry by entry: q and r are configurations of the
auxiliary spaces, (q(ν, 0), q(ν, 1)) are the two indices of the pair ν, and the 2×2 matrices of the pairs are multiplied in the
order ν = 1, …, N. -/
theorem colM_apply (q r : Config (mult d)) : colM W d z ζ δ q r =
    Matrix.trace (Matrix.diagonal (spinWeight z) * ((List.finRange N).map fun ν => Matrix.of fun a b : Bool =>
      localF W.s (d ν) W.η (par W (d ν) (ζ ν)) (a, b) (δ ν) (q (ν, false), q (ν, true)) (r (ν, false), r (ν, true))).prod) := by
  have h := colF_sum W d z ζ δ (Pi.single r 1) (heights d q)
  rw [Equiv.symm_apply_apply] at h
  rw [colM, Matrix.of_apply, h, Finset.sum_eq_single (heights d r)]
  · rw [Equiv.symm_apply_apply, Pi.single_eq_same, mul_one]
    rfl
  · intro y _ hy
    rw [Pi.single_eq_of_ne fun h => hy (by rw [← h, Equiv.apply_symm_apply]), mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- `colM` is the matrix of `AxisPair.colF`. -/
theorem colM_mulVec (w : Expansion.Vector (mult d)) : colM W d z ζ δ *ᵥ w = colF W.s d W.η z ζ δ w := by
  funext q
  have h := colF_sum W d z ζ δ w (heights d q)
  rw [Equiv.symm_apply_apply] at h
  rw [h, Matrix.mulVec, dotProduct, ← Equiv.sum_comp (heights d)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [colM_apply, Equiv.symm_apply_apply]
  rfl

/-- **The trace formula (3.18)**, Tr(e^{z(N-L/2)} ∏_ν P_{d_ν+1,L}(δ_ν; ζ_ν)) = Tr W^L (05_column.tex:27-36), for every weight of
the model, every finite family of pairs of dimensions d_ν + 1 with complex centres ζ_ν and complex displacements δ_ν, all real z
and every L ≥ 0.  The factors stand in the same order on both sides. -/
theorem column_trace (L : ℕ) :
    Matrix.trace (weightN L z * ((List.finRange N).map fun ν => passP W (d ν) L (ζ ν) (δ ν)).prod) =
      Matrix.trace (colM W d z ζ δ ^ L) := by
  have h1 : colM W d z ζ δ = (Matrix.of (colV W d z ζ δ)).submatrix (heights d) (heights d) := by
    ext q r
    exact colM_apply W d z ζ δ q r
  have h2 : (fun ν => passP W (d ν) L (ζ ν) (δ ν)) = fun ν => Matrix.of fun x y => Matrix.trace (back fun j =>
      localF W.s (d ν) W.η (par W (d ν) (ζ ν)) (x j, y j) (δ ν)) := by
    funext ν
    ext x y
    exact passP_apply W (d ν) L (ζ ν) (δ ν) x y
  rw [h1, rename_pow, rename_trace, weightN_eq, h2]
  exact exchangeD (spinWeight z) (fun ν a b => localF W.s (d ν) W.η (par W (d ν) (ζ ν)) (a, b) (δ ν)) L

/-- **(3.18) for n temperature pairs**, d = 2, ζ = 0, λ_i = 2[1]β_i, [1] = s(η). -/
theorem column_trace_thermal {n : ℕ} (β : Fin n → ℂ) (L : ℕ) :
    Matrix.trace (weightN L z * ((List.finRange n).map fun i => passP W 1 L 0 (2 * W.s W.η * β i)).prod) =
      Matrix.trace (colM W (fun _ : Fin n => 1) z (fun _ => 0) (fun i => 2 * W.s W.η * β i) ^ L) :=
  column_trace W (fun _ : Fin n => 1) z (fun _ => 0) (fun i => 2 * W.s W.η * β i) L

/-- **(3.18) for n temperature pairs and one extra pair** of dimension D = m + 1 with the centre u and the displacement s, which
stands last.  The column is the one of `AxisPair.SimplePair` and `AxisPair.PairLine` at the displacements (2[1]β, s). -/
theorem column_trace_extra {n m : ℕ} (β : Fin n → ℂ) (u s : ℂ) (L : ℕ) :
    Matrix.trace (weightN L z *
        (((List.finRange n).map fun i => passP W 1 L 0 (2 * W.s W.η * β i)).prod * passP W m L u s)) =
      Matrix.trace (colM W (Expansion.Extra.size n m) z (Expansion.Extra.center n u) (PairAxis.shiftG W (s, β)) ^ L) := by
  have h : (fun i : Fin n => passP W 1 L 0 (2 * W.s W.η * β i)) = (fun ν => passP W (Expansion.Extra.size n m ν) L
      (Expansion.Extra.center n u ν) (PairAxis.shiftG W (s, β) ν)) ∘ Fin.castSucc := by
    funext i
    simp only [Function.comp_apply, AxisPair.size_cast, AxisPair.center_cast, PairAxis.shiftG_cast, displacement]
  rw [← column_trace, List.finRange_succ_last, List.map_append, List.prod_append, List.map_map, List.map_singleton,
    List.prod_singleton, AxisPair.size_last, AxisPair.center_last, PairAxis.shiftG_last, h]

end column

#print axioms colM_apply
#print axioms colM_mulVec
#print axioms column_trace
#print axioms column_trace_thermal
#print axioms column_trace_extra
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
