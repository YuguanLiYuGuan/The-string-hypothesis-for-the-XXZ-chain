import Bridge.ExtraAxisResp
import Bridge.ThmA

/-!
Fusion of the columns of Section 3.3 in the auxiliary direction, (3.20)-(3.24), for every weight of the model and at every angle
(05_column.tex:89-173).

The weight s is u, sin u or sinh u with s(η) ≠ 0, and φ(w) = s(w/2).  The columns have n temperature pairs (dimension 2, centre
0), or n ≥ 0 temperature pairs and one extra pair of dimension m + 1 ≥ 2 at a complex centre u.  The field z is real, the
displacements λ are complex and near 0, and 𝒯_D(y) is the transfer eigenvalue on the leading eigenline.

* `ColFusion` lists (3.20), (3.21) for all 1 ≤ v < D, and (3.22), (3.23), (3.24) for all D ≥ 1, for all complex y and all λ in one
  neighbourhood of 0;
* `fusion_thermal`: the columns with n temperature pairs, for every weight;
* `fusion_extra`: the columns with an extra pair, for every weight with s(jη) ≠ 0 for 1 ≤ j ≤ m, if Re u is apart from the
  differences of the zeros of φ (`Apart`);
* `fusion_extra_line` (Δ = 1, Re u ≠ 0), `fusion_extra_circle` (Δ = cosh t > 1, sin(Re u/2) ≠ 0), `fusion_extra_angle`
  (Δ = cos t, any real t with sin(jt) ≠ 0 for 1 ≤ j ≤ m, Re u ≠ 0);
* `fusion_rows`: the pair of dimension D_k at x₀ + iφ_{D_k}, x₀ ≠ 0, for every row k of the table of Section 4.3 and every
  0 < α ≤ 1/2, Δ = cos πα.

The angle need not be a rational multiple of π.  The leading eigenline of the column with an extra pair, a `PairLine`, is given.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion
open Distinct (phi)
open Distinct.ColumnTrace XXZ.Bethe
open Distinct.ColumnTrace.Charge.Grid.Cumulant (leading)
open AxisPair ExtraAxis
open Column (Qs two)
open ExtraPair (lastFirst lastFirst_last lastFirst_castSucc two_diff reduced_all)
open Step61.Site.Fusion.Spin.MetricForm (Line.phase)

local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

/-! ### The statement -/

/-- **(3.20)-(3.24)** (05_column.tex:89-138) for pairs ν of the dimensions d_ν = k_ν + 1 with the centres c_ν ∈ ℂ and the
displacements λ_ν.  With Q*_l = `Qs φ η l`, the product of f over the two sites r_± = c_ν - y ± (η + λ_ν/2) of the pair ν is
`two η f (c_ν - y) λ_ν`.  `B λ` consists of the shifts ξ and the order a of the expanded sites, the leading eigenvector w and a
configuration x.  T D λ y = 𝒯_D(y), Tr D λ y = 𝒯̃_D(y), tr λ y is the trace in the second line of (3.20), and Λ λ is the leading
eigenvalue of the column (3.18).  The neighbourhood U of λ = 0 is the same for all D, v and y. -/
structure ColFusion (W : Q.Weights) (z : ℝ) {ι J : Type} [Fintype ι] [DecidableEq J] (k : ι → ℕ) (c : ι → ℂ)
    (U : Set (ι → ℂ)) (B : (ι → ℂ) → Frame J) (T Tr : ℕ → (ι → ℂ) → ℂ → ℂ) (tr : (ι → ℂ) → ℂ → ℂ) (Λ : (ι → ℂ) → ℂ) :
    Prop where
  /-- U is a neighbourhood of zero displacements. -/
  nhds : U ∈ 𝓝 0
  /-- 𝒯_{l+1}(y) is the eigenvalue of the transfer matrix with the auxiliary spin l/2 on the normalized vector `B λ`. -/
  eigen : ∀ lam ∈ U, (B lam).w (B lam).x = 1 ∧ ∀ (l : ℕ) (y : ℂ),
    column W z (B lam).ξ (B lam).a l y (B lam).w = T (l+1) lam y • (B lam).w
  /-- (3.20): 𝒯_1(y) = ∏ Q*_{d-1}(r). -/
  first : ∀ lam ∈ U, ∀ y, T 1 lam y = ∏ ν, two W.η (Qs (phi W) W.η (k ν)) (c ν - y) (lam ν)
  /-- (3.20): 𝒯_2(y) = ∏ Q*_{d-2}(r) times the trace. -/
  second : ∀ lam ∈ U, ∀ y, T 2 lam y = (∏ ν, two W.η (Qs (phi W) W.η (k ν - 1)) (c ν - y) (lam ν)) * tr lam y
  /-- The scalars G_d(c) = φ(c + dη)φ(c - dη) do not vanish. -/
  scalar : ∏ ν, phi W (c ν + (k ν + 1 : ℕ) * W.η) * phi W (c ν - (k ν + 1 : ℕ) * W.η) ≠ 0
  /-- (3.20): Λ after the cancellation of the common factors. -/
  value : ∀ lam ∈ U, Λ lam = tr lam 0 / ∏ ν, phi W (c ν + (k ν + 1 : ℕ) * W.η) * phi W (c ν - (k ν + 1 : ℕ) * W.η)
  /-- (3.20): Λ is the limit at y = 0 of the quotient of 𝒯_2 by the scalars. -/
  limit : ∀ lam ∈ U, Tendsto (fun y => T 2 lam y / ((∏ ν, two W.η (Qs (phi W) W.η (k ν - 1)) (c ν - y) (lam ν)) *
    ∏ ν, phi W (c ν + (k ν + 1 : ℕ) * W.η) * phi W (c ν - (k ν + 1 : ℕ) * W.η))) (𝓝[≠] 0) (𝓝 (Λ lam))
  /-- (3.21) for all integers D > v ≥ 1. -/
  plucker : ∀ lam ∈ U, ∀ D v : ℕ, 1 ≤ v → v < D → ∀ y, T D lam (y + v * W.η) * T D lam (y - v * W.η) =
    T (D+v) lam y * T (D-v) lam y + T v lam (y + D * W.η) * T v lam (y - D * W.η)
  /-- (3.22): the quotient of 𝒯_D by the factors Q*_{d-D}(r) of the pairs with d > D is entire. -/
  reduced : ∀ lam ∈ U, ∀ D : ℕ, 1 ≤ D → Differentiable ℂ (Tr D lam) ∧ ∀ y, T D lam y =
    Tr D lam y * ∏ ν with D < k ν + 1, two W.η (Qs (phi W) W.η (k ν + 1 - D)) (c ν - y) (lam ν)
  /-- (3.23): 𝒯_D at zero displacements. -/
  vacuum : ∀ D : ℕ, 1 ≤ D → ∀ y, T D 0 y =
    chi z D * ∏ ν, Qs (phi W) W.η (k ν) (c ν - y + D * W.η) * Qs (phi W) W.η (k ν) (c ν - y - D * W.η)
  /-- (3.24) for all D ≥ 1, with 𝒯_0 = 0. -/
  three : ∀ lam ∈ U, ∀ D : ℕ, 1 ≤ D → ∀ y, T D lam (y - W.η) * T 2 lam (y + ((D:ℂ) - 1) * W.η) =
    T (D+1) lam y * T 1 lam (y + ((D:ℂ) - 2) * W.η) + T (D-1) lam (y - 2 * W.η) * T 1 lam (y + D * W.η)

/-! ### Relations for both kinds of columns -/

/-- **(3.21) for all integers 0 ≤ v ≤ D** on a joint eigenline of the transfer matrices: the Plücker relation of
05_column.tex:149-154 on the indices 0, v, D, D + v. -/
theorem line_plucker {J : Type} [DecidableEq J] {W : Q.Weights} {z : ℝ} {B : Frame J} (h : B.Line W z) (hW : Physical W)
    (hw : W.s W.η ≠ 0) {D v : ℕ} (hv : v ≤ D) (y : ℂ) : B.q W z D (y + v * W.η) * B.q W z D (y - v * W.η) =
      B.q W z (D+v) y * B.q W z (D-v) y + B.q W z v (y + D * W.η) * B.q W z v (y - D * W.η) := by
  have r := h.plucker hW hw (i := 0) (j := v) (k := D) (l := D+v) (by omega) (by omega) (by omega) (y + ((D:ℂ)+v) * W.η)
  have e : ∀ (i j : ℤ) (d : ℕ) (w : ℂ), (j-i).toNat = d → y + ((D:ℂ)+v) * W.η - ((i+j:ℤ):ℂ) * W.η = w →
      B.rev W z (y + ((D:ℂ)+v) * W.η) i j = B.q W z d w := fun i j d w h1 h2 => by rw [Frame.rev, h1, h2]
  rw [e 0 D D (y + v * W.η) (by omega) (by push_cast; ring), e v (D+v) D (y - v * W.η) (by omega) (by push_cast; ring),
    e 0 (D+v) (D+v) y (by omega) (by push_cast; ring), e v D (D-v) y (by omega) (by push_cast; ring),
    e D (D+v) v (y - D * W.η) (by omega) (by push_cast; ring), e 0 v v (y + D * W.η) (by omega) (by push_cast; ring)] at r
  rw [r]; ring

theorem limit_quot {P tr T : ℂ → ℂ} (G : ℂ) (h : ∀ y, T y = P y * tr y) (hP : ∀ᶠ y in 𝓝[≠] 0, P y ≠ 0) (ht : Continuous tr) :
    Tendsto (fun y => T y / (P y * G)) (𝓝[≠] 0) (𝓝 (tr 0 / G)) := by
  refine (((ht.tendsto 0).mono_left nhdsWithin_le_nhds).div_const _).congr' ?_
  filter_upwards [hP] with y hy
  rw [h y, mul_div_mul_left _ _ hy]

/-- The factors in (3.22) over the pairs with d > D, and over all pairs with Q*_0 = 1. -/
theorem prod_large (W : Q.Weights) {ι : Type} [Fintype ι] (k : ι → ℕ) (c : ι → ℂ) (D : ℕ) (lam : ι → ℂ) (y : ℂ) :
    ∏ ν with D < k ν + 1, two W.η (Qs (phi W) W.η (k ν + 1 - D)) (c ν - y) (lam ν) =
      ∏ ν, Column.rem (phi W) W.η (k ν + 1) D (c ν - y) (lam ν) :=
  Finset.prod_filter_of_ne fun ν _ h => not_le.1 fun h1 => h (by
    rw [Column.two, show k ν + 1 - D = 0 by omega, Column.Qs_zero, Column.Qs_zero, one_mul])

/-! ### Temperature pairs -/

section Thermal
variable {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ)

/-- The trace over ℂ² in the second line of (3.20) on the leading eigenvector, for n temperature pairs. -/
def thermalTr (lam : Fin n → ℂ) (y : ℂ) : ℂ :=
  basic W z n y (toBeta W lam) ((thermal hW hw z n).w (toBeta W lam)) (thermal hW hw z n).x

/-- **(3.20)-(3.24) for the column with n temperature pairs** (05_column.tex:89-173), for every weight of the model with s(η) ≠ 0
and every real z: d = 2 and c = 0 for all pairs.  𝒯_D is `colT`, 𝒯̃_D is `redT` (1 for D = 1 and 𝒯_D for D ≥ 2), and Λ is the
leading eigenvalue at λ_i = 2s(η)β_i.  For n = 0 the column is empty and 𝒯_D = χ_D. -/
theorem fusion_thermal : ∃ U, ColFusion W z (fun _ : Fin n => 1) (fun _ => 0) U
    (fun lam => (thermal hW hw z n).frame (toBeta W lam)) (colT hW hw z n) (redT n (colT hW hw z n)) (thermalTr hW hw z n)
      (fun lam => leading hW hw z n (toBeta W lam)) := by
  obtain ⟨ρ, hρ, M, -, h⟩ := good_ball hW hw z n
  have hG : ∏ _ν : Fin n, phi W (0 + (1 + 1 : ℕ) * W.η) * phi W (0 - (1 + 1 : ℕ) * W.η) = Distinct.gFactor W 2 0 ^ n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Distinct.gFactor, neg_zero]
  have hP : ∀ l, l = 0 → ∀ (lam : Fin n → ℂ) y, ∏ ν, two W.η (Qs (phi W) W.η l) (0 - y) (lam ν) = 1 := by
    rintro _ rfl lam y
    exact Finset.prod_eq_one fun ν _ => by rw [Column.two, Column.Qs_zero, Column.Qs_zero, one_mul]
  have hd : ∀ D (lam : Fin n → ℂ), Differentiable ℂ (colT hW hw z n D lam) := fun D lam y =>
    (((thermal hW hw z n).frame (toBeta W lam)).analytic W z D y).differentiableAt
  have h1 : ∀ lam ∈ Metric.ball (0 : Fin n → ℂ) ρ, ∀ y, colT hW hw z n 1 lam y =
      ∏ ν, two W.η (Qs (phi W) W.η 1) (0 - y) (lam ν) := fun lam hl y => by
    refine (((h lam hl).1.one y).trans (vacuum_pairs W _ y)).trans (Finset.prod_congr rfl fun i _ => ?_)
    have e : W.s W.η * toBeta W lam i = lam i/2 := by unfold toBeta; field_simp
    change phi W ((W.η + W.s W.η * toBeta W lam i) - y) * phi W (-(W.η + W.s W.η * toBeta W lam i) - y) =
      Qs (phi W) W.η 1 (0 - y + (W.η + lam i/2)) * Qs (phi W) W.η 1 (0 - y - (W.η + lam i/2))
    rw [e, Column.Qs_one, Column.Qs_one]
    congr 2 <;> ring
  have h2 : ∀ (lam : Fin n → ℂ) y, colT hW hw z n 2 lam y = thermalTr hW hw z n lam y := fun lam y => Frame.succ _ W z 1 y
  have h3 : ∀ (lam : Fin n → ℂ) y, colT hW hw z n 2 lam y =
      (∏ ν, two W.η (Qs (phi W) W.η (1 - 1)) (0 - y) (lam ν)) * thermalTr hW hw z n lam y := fun lam y => by
    rw [hP _ rfl, one_mul, h2]
  have h4 : ∀ lam : Fin n → ℂ, leading hW hw z n (toBeta W lam) =
      thermalTr hW hw z n lam 0 / Distinct.gFactor W 2 0 ^ n := fun lam => by
    rw [← h2, div_eq_inv_mul, ← inv_pow]; rfl
  refine ⟨Metric.ball 0 ρ, Metric.ball_mem_nhds 0 hρ, fun lam hl => ⟨(h lam hl).1.normalized, (h lam hl).1.eigen hW hw⟩, h1,
    fun lam _ => h3 lam, ?_, fun lam _ => by rw [hG]; exact h4 lam, fun lam _ => ?_,
    fun lam hl D v _ hv => line_plucker (h lam hl).1 hW hw hv.le, fun lam hl D hD => ?_, fun D _ y => ?_,
    fun lam hl => (h lam hl).1.forward hW hw⟩
  · rw [hG, Charge.factor_two]; exact pow_ne_zero _ (neg_ne_zero.2 (pow_ne_zero 2 hw))
  · rw [hG, h4]
    exact limit_quot _ (h3 lam) (.of_forall fun y => by rw [hP _ rfl]; exact one_ne_zero) ((hd 2 lam).continuous.congr (h2 lam))
  · simp only [prod_large W (fun _ : Fin n => 1) (fun _ => 0)]
    rcases Nat.lt_or_ge D 2 with h5 | h5
    · obtain rfl : D = 1 := by omega
      exact ⟨differentiable_const 1, fun y => (h1 lam hl y).trans (one_mul _).symm⟩
    · rw [show redT n (colT hW hw z n) D lam = colT hW hw z n D lam from funext fun y => ite_eq_right (by omega)]
      exact ⟨hd D lam, fun y => ((congrArg (_ * ·) (hP (1 + 1 - D) (by omega) lam y)).trans (mul_one _)).symm⟩
  · have h5 : colT hW hw z n D 0 y = _ := (congrArg ((thermal hW hw z n).q D y) (toBeta_zero n)).trans (q_vacuum hW hw z n D y)
    rw [h5, trace_chi, mul_comm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Column.Qs_one, Column.Qs_one, zero_sub]
    rfl

end Thermal

/-! ### One extra pair with a complex centre -/

section Extra
variable {W : Q.Weights} {n m : ℕ} {z : ℝ} {u : ℂ}

/-- d - 1 for the pairs of the column with an extra pair: m for the extra pair, which comes first, and 1 for the others. -/
abbrev extraK (n m : ℕ) : Fin (n+1) → ℕ := Fin.cons m fun _ => 1

/-- The centres: u for the extra pair and 0 for the n temperature pairs. -/
abbrev extraC (n : ℕ) (u : ℂ) : Fin (n+1) → ℂ := Fin.cons u fun _ => 0

variable (A : PairLine W n m z u)

/-- The leading eigenvector on the expanded sites, for the displacement λ_1 of the extra pair and the displacements
λ_2, …, λ_{n+1} of the temperature pairs. -/
def extraB (lam : Fin (n+1) → ℂ) : Frame (Points (mult (Extra.size n m))) :=
  pairFrame (Extra.size n m) W.η (Extra.center n u) (lastFirst n lam) (A.w (lastFirst n lam))

/-- 𝒯_D(λ; y) for the column with an extra pair of dimension m + 1 at u. -/
def extraT (D : ℕ) (lam : Fin (n+1) → ℂ) (y : ℂ) : ℂ := (extraB A lam).q W z D y

/-- The trace over ℂ² in the second line of (3.20) on the leading eigenvector. -/
def extraTr (lam : Fin (n+1) → ℂ) (y : ℂ) : ℂ :=
  rawF W.s (mult (Extra.size n m)) W.η z (centers W.η (Extra.center n u) (lastFirst n lam)) (pairs (n+1)) y
    (A.w (lastFirst n lam)) (distinguished (Extra.size n m))

/-- The entire function g with f = g·e if there is one, and 0 otherwise. -/
def quotE (f e : ℂ → ℂ) : ℂ → ℂ :=
  open scoped Classical in if h : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ y, f y = g y * e y then h.choose else 0

/-- The reduced eigenvalues 𝒯̃_D of (3.22): the trace in (3.20) for D = 2, and the quotient of 𝒯_D by the factors for D ≠ 2. -/
def extraR (D : ℕ) (lam : Fin (n+1) → ℂ) : ℂ → ℂ := if D = 2 then extraTr A lam else
  quotE (extraT A D lam) fun y => ∏ ν, Column.rem (phi W) W.η (extraK n m ν + 1) D (extraC n u ν - y) (lam ν)

variable {A}

/-- For a real centre 𝒯_D and 𝒯̃_D are the functions `pairT` and `pairR` of `ExtraAxisData`. -/
theorem extra_real {x₀ : ℝ} (A : PairLine W n m z x₀) : extraT A = pairT A ∧ extraR A = pairR A := by
  have e : ∀ ν, (((Fin.cons x₀ fun _ => 0 : Fin (n+1) → ℝ) ν : ℝ) : ℂ) = extraC n x₀ ν :=
    Fin.cases rfl fun _ => Complex.ofReal_zero
  refine ⟨rfl, funext fun D => funext fun lam => ?_⟩
  unfold extraR
  simp only [← e]
  rfl

/-- At a rational angle a the eigenline of the closure (4.29) is a `PairLine`, and 𝒯_D is `extT`. -/
theorem extra_rational {a : Angle} (A : Extra.Line n m a z u) : ∃ A' : PairLine (Q.hyperbolic a.t) n m z u,
    A'.w = A.w ∧ extraT A' = ExtraPair.extT A := ⟨⟨A.w, A.init, A.analytic, A.simple⟩, rfl, rfl⟩

/-- A product over the pairs in the order of the displacements and in the order of the sites. -/
theorem prod_extra (F : ℕ → ℂ → ℂ → ℂ) (lam : Fin (n+1) → ℂ) : ∏ ν, F (extraK n m ν) (extraC n u ν) (lam ν) =
    ∏ i, F (Extra.size n m i) (Extra.center n u i) (lastFirst n lam i) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, AxisPair.size_last, AxisPair.center_last, lastFirst_last, mul_comm]
  simp only [extraK, extraC, Fin.cons_zero, Fin.cons_succ, size_cast, center_cast, lastFirst_castSucc]

theorem rem_extra (D : ℕ) (lam : Fin (n+1) → ℂ) (y : ℂ) :
    ∏ ν, Column.rem (phi W) W.η (extraK n m ν + 1) D (extraC n u ν - y) (lam ν) =
      (∏ i : Fin n, Column.rem (phi W) W.η 2 D (0 - y) (lam i.succ)) * Column.rem (phi W) W.η (m+1) D (u - y) (lam 0) := by
  rw [Fin.prod_univ_succ, mul_comm]
  rfl

/-- For small displacements the factors of the extra pair at a complex centre and those of the temperature pairs have no common
zeros, if Re u is apart from the differences of the zeros of φ. -/
theorem extra_disjoint {δ : ℝ} (ha : Apart (phi W) u.re δ) {lam : Fin (n+1) → ℂ} (hl : ‖lam‖ < δ) {l l' r : ℕ} {y : ℂ}
    (h : two W.η (Qs (phi W) W.η l) (u - y) (lam 0) = 0) :
    (∏ i : Fin n, two W.η (Qs (phi W) W.η l') (0 - (y + r * W.η)) (lam i.succ)) ≠ 0 := fun h3 => by
  have hη := weight_re W
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h3
  obtain ⟨v, v1, v2⟩ := two_zero_re hη h
  obtain ⟨w, w1, w2⟩ := two_zero_re hη hi
  have e1 : (0 - (y + r * W.η)).re = -y.re := by
    rw [Complex.sub_re, Complex.add_re, Complex.zero_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, hη]; ring
  rw [Complex.sub_re] at v2
  rw [e1] at w2
  have h9 := abs_le.1 (v2.trans (div_le_div_of_nonneg_right (norm_le_pi_norm lam 0) zero_le_two))
  have h10 := abs_le.1 (w2.trans (div_le_div_of_nonneg_right (norm_le_pi_norm lam i.succ) zero_le_two))
  have h11 : |u.re - (v.re - w.re)| ≤ ‖lam‖ := by rw [abs_le]; constructor <;> linarith [h9.1, h9.2, h10.1, h10.2]
  linarith [ha v w v1 w1]

variable (hW : Physical W) (hw : W.s W.η ≠ 0)

theorem extraT_one {lam : Fin (n+1) → ℂ} (h : (extraB A lam).Line W z) (y : ℂ) :
    extraT A 1 lam y = ∏ ν, two W.η (Qs (phi W) W.η (extraK n m ν)) (extraC n u ν - y) (lam ν) :=
  (line_one h y).trans (prod_extra (fun l ζ δ => two W.η (Qs (phi W) W.η l) (ζ - y) δ) lam).symm

include hW in
theorem extraT_two (hm : 0 < m) (lam : Fin (n+1) → ℂ) (y : ℂ) : extraT A 2 lam y =
    (∏ ν, two W.η (Qs (phi W) W.η (extraK n m ν - 1)) (extraC n u ν - y) (lam ν)) * extraTr A lam y := by
  rw [prod_extra (fun l ζ δ => two W.η (Qs (phi W) W.η (l - 1)) (ζ - y) δ) lam, mul_comm]
  exact line_two hW (Extra.positive n hm) y

include hW hw in
/-- (3.22): 𝒯_D is the product of the reduced eigenvalue, an entire function, and the factors of all pairs. -/
theorem extraR_spec (hm : 0 < m) {δ : ℝ} (ha : Apart (phi W) u.re δ) {lam : Fin (n+1) → ℂ} (hl : ‖lam‖ < δ)
    (h : (extraB A lam).Line W z) {D : ℕ} (hD : 1 ≤ D) : Differentiable ℂ (extraR A D lam) ∧ ∀ y, extraT A D lam y =
      extraR A D lam y * ∏ ν, Column.rem (phi W) W.η (extraK n m ν + 1) D (extraC n u ν - y) (lam ν) := by
  have hR : Differentiable ℂ (extraTr A lam) := raw_diff hW _ _ _
  have h2 : ∀ y, extraT A 2 lam y = extraTr A lam y *
      ∏ ν, Column.rem (phi W) W.η (extraK n m ν + 1) 2 (extraC n u ν - y) (lam ν) := fun y =>
    (extraT_two hW hm lam y).trans (mul_comm _ _)
  by_cases hD2 : D = 2
  · subst hD2; exact ⟨hR, h2⟩
  have key : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ y, extraT A D lam y =
      g y * ∏ ν, Column.rem (phi W) W.η (extraK n m ν + 1) D (extraC n u ν - y) (lam ν) := by
    have h1 : ∀ y, extraT A 1 lam y = ∏ ν, Column.rem (phi W) W.η (extraK n m ν + 1) 1 (extraC n u ν - y) (lam ν) :=
      extraT_one h
    rcases Nat.lt_or_ge D 2 with h3 | h3
    · obtain rfl : D = 1 := by omega
      exact ⟨fun _ => 1, differentiable_const _, fun y => (h1 y).trans (one_mul _).symm⟩
    simp only [rem_extra] at h1 h2 ⊢
    simp only [rem_thermal _ _ le_rfl, one_mul] at h2
    simp only [rem_thermal _ _ h3, one_mul]
    have h4 : Differentiable ℂ fun y => ∏ i : Fin n, Column.rem (phi W) W.η 2 1 (0 - y) (lam i.succ) :=
      Differentiable.fun_finsetProd fun i _ => two_diff (Column.Qs_diff (phi_diff hW) 1) 0 (lam i.succ)
    have h5 : ∀ c, ∀ᶠ y in codiscrete ℂ, extraT A 1 lam (y + c) ≠ 0 := fun c => by
      filter_upwards [vacuum_nonzero (W := W) hw (extraB A lam).ξ (extraB A lam).a (-c)] with y hy
      rw [sub_neg_eq_add] at hy
      exact fun h0 => hy ((h.one (y + c)).symm.trans h0)
    obtain ⟨g, g1, g2⟩ := reduced_all (ϕ := phi W) (η := W.η) (q := fun D => extraT A D lam) (g₂ := extraTr A lam) (u := u)
      (lam := lam 0) (d := m+1) (phi_diff hW) (fun D => line_diff D) h4 hR h1 h2 (fun D hD y => h.forward hW hw D hD y) h5
      (fun r y h0 => extra_disjoint ha hl h0) (D-1)
    rw [show D-1+1 = D by omega] at g2
    exact ⟨g, g1, g2⟩
  unfold extraR quotE
  rw [ite_eq_right hD2, dite_eq_left key]
  exact key.choose_spec

include hW in
/-- **(3.20)-(3.24) for the column with one extra pair** (05_column.tex:89-173), for every weight of the model.  The extra pair
has the dimension m + 1 ≥ 2, a complex centre u and the displacement λ_1; the n ≥ 0 temperature pairs have the dimension 2, the
centre 0 and the displacements λ_2, …, λ_{n+1}; z is real.  Premises: s(jη) ≠ 0 for 1 ≤ j ≤ m, and |Re u - Re(v - w)| ≥ δ > 0
for all zeros v, w of φ.  A is the leading eigenline of the column (3.18), and Λ is its eigenvalue. -/
theorem fusion_extra (hm : 1 ≤ m) (hr : ∀ j : ℕ, 1 ≤ j → j ≤ m → W.s (j * W.η) ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (ha : Apart (phi W) u.re δ) (A : PairLine W n m z u) : ∃ U, ColFusion W z (extraK n m) (extraC n u) U
      (extraB A) (extraT A) (extraR A) (extraTr A) fun lam => A.value (lastFirst n lam) := by
  have hw : W.s W.η ≠ 0 := by simpa using hr 1 le_rfl hm
  have h0 : ∀ᶠ lam in 𝓝 0, (extraB A lam).Line W z ∧ ‖lam‖ < δ :=
    (((lastFirst n).continuous.tendsto' 0 0 (map_zero _)).eventually (A.simple.mono fun _ hb =>
      col_line hW hw (Extra.positive n hm) hb)).and ((continuous_norm.tendsto' 0 0 norm_zero).eventually_lt_const hδ)
  have hG : ∏ ν, phi W (extraC n u ν + (extraK n m ν + 1 : ℕ) * W.η) * phi W (extraC n u ν - (extraK n m ν + 1 : ℕ) * W.η) =
      denF W.s (Extra.size n m) W.η (Extra.center n u) := by
    rw [denF_prod]
    exact prod_extra (fun l ζ _ => phi W (ζ + (l + 1 : ℕ) * W.η) * phi W (ζ - (l + 1 : ℕ) * W.η)) 0
  have h1 : ∀ lam, A.value (lastFirst n lam) = extraTr A lam 0 / denF W.s (Extra.size n m) W.η (Extra.center n u) := fun lam => by
    rw [PairLine.value, colF, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rfl
  refine ⟨{lam | (extraB A lam).Line W z ∧ ‖lam‖ < δ}, {
    nhds := h0
    eigen := fun lam hl => ⟨hl.1.normalized, hl.1.eigen hW hw⟩
    first := fun lam hl => extraT_one hl.1
    second := fun lam _ => extraT_two hW hm lam
    scalar := fun h2 => A.simple.self_of_nhds.nonzero (by rw [colF, Pi.smul_apply, ← hG, h2, inv_zero, zero_smul])
    value := fun lam _ => by rw [hG]; exact h1 lam
    limit := fun lam _ => by
      rw [hG, h1]
      refine limit_quot _ (extraT_two hW hm lam) ?_ (raw_diff hW _ _ _ : Differentiable ℂ (extraTr A lam)).continuous
      filter_upwards [eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.1 (divisor_away (mult (Extra.size n m)) hw
        (centers W.η (Extra.center n u) (lastFirst n lam)) (pairs (n+1))) 0 (Set.mem_univ _)] with y hy
      rw [prod_extra (fun l ζ δ => two W.η (Qs (phi W) W.η (l - 1)) (ζ - y) δ) lam, ← divisor_blocks]
      exact hy (Set.mem_univ _)
    plucker := fun lam hl D v _ hv => line_plucker hl.1 hW hw hv.le
    reduced := fun lam hl D hD => by simp only [prod_large W]; exact extraR_spec hW hw hm ha hl.2 hl.1 hD
    vacuum := fun D hD y => ?_
    three := fun lam hl => hl.1.forward hW hw }⟩
  have e : extraB A 0 = pairFrame (Extra.size n m) W.η (Extra.center n u) 0 (tensorF W.s (Extra.size n m) W.η) := by
    unfold extraB; rw [map_zero, A.init]
  rw [extraT, e]
  refine (line_vacuum hW hw (Extra.positive n hm) (size_regular hw fun j hj => hr (m-j) (by omega) (by omega))
    (e ▸ h0.self_of_nhds.1) hD y).trans (congrArg _ (Eq.symm ?_))
  exact prod_extra (fun l ζ _ => Qs (phi W) W.η l (ζ - y + D * W.η) * Qs (phi W) W.η l (ζ - y - D * W.η)) 0

end Extra

/-! ### The three weights and the rows of the table -/

section Weights
variable {n m : ℕ} {z t : ℝ} {u : ℂ}

/-- **(3.20)-(3.24) with one extra pair at Δ = 1** (05_column.tex:89-173): dimension m + 1 ≥ 2, centre u ∈ ℂ with Re u ≠ 0, any
n ≥ 0 and real z. -/
theorem fusion_extra_line (hm : 1 ≤ m) (hu : u.re ≠ 0) (A : PairLine Q.rational n m z u) : ∃ U, ColFusion Q.rational z
    (extraK n m) (extraC n u) U (extraB A) (extraT A) (extraR A) (extraTr A) fun lam => A.value (lastFirst n lam) :=
  fusion_extra Physical.linear hm (fun j hj _ => by simpa using regular_ne one_pos eta_line real_line (m := j) (j := 0) hj)
    (abs_pos.2 hu) (apart_line _) A

/-- **(3.20)-(3.24) with one extra pair at Δ = cosh t > 1** (05_column.tex:89-173): dimension m + 1 ≥ 2, centre u ∈ ℂ with
sin(Re u/2) ≠ 0, any n ≥ 0 and real z. -/
theorem fusion_extra_circle (ht : 0 < t) (hm : 1 ≤ m) (hu : Real.sin (u.re/2) ≠ 0) (A : PairLine (Q.trigonometric t) n m z u) :
    ∃ U, ColFusion (Q.trigonometric t) z (extraK n m) (extraC n u) U (extraB A) (extraT A) (extraR A) (extraTr A)
      fun lam => A.value (lastFirst n lam) :=
  fusion_extra (Physical.sin t) hm
    (fun j hj _ => by simpa using regular_ne ht (eta_circle t) (real_circle t) (m := j) (j := 0) hj)
    (mul_pos two_pos (abs_pos.2 hu)) (apart_circle t _) A

theorem apart_sinh (t x₀ : ℝ) : Apart (phi (Q.hyperbolic t)) x₀ |x₀| := by
  have e : ∀ v, phi (Q.hyperbolic t) v = 0 → v.re = 0 := fun v h => not_not.1 fun h1 =>
    Extra.off_axis (x := v/2) (by rw [Complex.div_ofNat_re]; exact div_ne_zero h1 two_ne_zero) h
  intro v w hv hw
  rw [e v hv, e w hw, sub_self, sub_zero]

/-- **(3.20)-(3.24) with one extra pair at Δ = cos t for every real t**, a rational multiple of π or not (05_column.tex:89-173):
dimension m + 1 ≥ 2 with sin(jt) ≠ 0 for 1 ≤ j ≤ m, centre u ∈ ℂ with Re u ≠ 0, any n ≥ 0 and real z. -/
theorem fusion_extra_angle (hm : 1 ≤ m) (ht : ∀ j : ℕ, 1 ≤ j → j ≤ m → Real.sin (j*t) ≠ 0) (hu : u.re ≠ 0)
    (A : PairLine (Q.hyperbolic t) n m z u) : ∃ U, ColFusion (Q.hyperbolic t) z (extraK n m) (extraC n u) U
      (extraB A) (extraT A) (extraR A) (extraTr A) fun lam => A.value (lastFirst n lam) := by
  refine fusion_extra (Physical.sinh t) hm (fun j h1 h2 => ?_) (abs_pos.2 hu) (apart_sinh t _) A
  change Complex.sinh (j * (Complex.I * t)) ≠ 0
  rw [show (j:ℂ) * (Complex.I * t) = ((j*t:ℝ):ℂ) * Complex.I by push_cast; ring, Complex.sinh_mul_I, ← Complex.ofReal_sin]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (ht j h1 h2)) Complex.I_ne_zero

/-- **(3.20)-(3.24) for every row k of the table of Section 4.3 at every 0 < α ≤ 1/2**, rational or not (05_column.tex:89-173):
Δ = cos πα, extra pair of dimension D_k = `Inv.dimR α k` at x₀ + iφ_{D_k}, φ_{D_k} ∈ {0, π}, x₀ ≠ 0, any n ≥ 0 and real z. -/
theorem fusion_rows {α x₀ : ℝ} {k : ℕ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ Plane.len α) (hx : x₀ ≠ 0)
    (A : PairLine (Q.hyperbolic (π*α)) n (Inv.dimR α k - 1) z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I)) :
    ∃ U, ColFusion (Q.hyperbolic (π*α)) z (extraK n (Inv.dimR α k - 1))
      (extraC n (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I)) U (extraB A) (extraT A) (extraR A) (extraTr A)
      fun lam => A.value (lastFirst n lam) := by
  obtain ⟨M, hM, hpos, -⟩ := row_conditions h0 h1 hk hk2
  refine fusion_extra_angle (by omega) (fun j h2 h3 => ?_) (by simpa using hx) A
  exact right_ne_zero_of_mul (left_ne_zero_of_mul (hpos j h2 (by omega)).ne')

end Weights

#print axioms fusion_thermal
#print axioms extra_real
#print axioms fusion_extra
#print axioms fusion_extra_line
#print axioms fusion_extra_circle
#print axioms fusion_extra_angle
#print axioms fusion_rows
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
