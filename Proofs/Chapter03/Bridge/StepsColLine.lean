import Bridge.StepsColFusion
import Bridge.StepsColGap

/-!
The relations (3.20)-(3.24) on the leading eigenline of the column, without a given eigenline (05_column.tex:37-46, 89-138).

`StepsColFusion` proves (3.20)-(3.24) for a given eigenline `PairLine` of the column W with an extra pair: the simple eigenline
that is the line of the scalar vectors at zero displacements.  `StepsColGap` proves that it exists and that its eigenvalue Λ is
separated from the other eigenvalues.  Here both are put together, for n temperature pairs and one extra pair:

* `Leading A`: Λ(0) = 2cosh(z/2); the spectral gap and the logarithms of 05:43-46 (`LogTrace`); (3.20)-(3.24) (`ColFusion`); and
  the trace over ℂ² in the second line of (3.20), an operator on the spins of the sites for every y, is evaluated on the line of
  W: the eigenvector of W is an eigenvector of it with the eigenvalue `extraTr`;
* `lead_isotropic` (Δ = 1, |Im u| < 1, Re u ≠ 0), `lead_easyAxis` (Δ = cosh t > 1, |Im u| < t, sin(Re u/2) ≠ 0), `lead_sinh`
  (Δ = cos t, any real t for which the dimension has a strict phase, u in its strip, Re u ≠ 0), `lead_rows` (every row k of the
  table for 0 < α ≤ 1/2, u = x₀ + iφ_{D_k}, x₀ ≠ 0): the eigenline exists, and `Leading` holds for every such eigenline;
* `lead_thermal`: the same relations for the eigenline of the column with n temperature pairs which is the product of singlets at
  zero displacements, for every weight with [1] = s(η) ≠ 0.

The real values of Tr W^L at zero displacements (05:47) are in `StepsColReal`.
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
open Distinct.ColumnTrace.Charge.Grid
open AxisPair ExtraAxis PairAxis
open ExtraPair (lastFirst)
open Step61.Site.Fusion.Spin.MetricForm (Line.phase)
open Product (PassNorm.Admissible)

local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

/-- (3.20)-(3.24) hold on every smaller neighbourhood of zero displacements. -/
theorem ColFusion.mono {W : Q.Weights} {z : ℝ} {ι J : Type} [Fintype ι] [DecidableEq J] {k : ι → ℕ} {c : ι → ℂ}
    {U V : Set (ι → ℂ)} {B : (ι → ℂ) → Frame J} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ} {tr : (ι → ℂ) → ℂ → ℂ} {Λ : (ι → ℂ) → ℂ}
    (h : ColFusion W z k c U B T Tr tr Λ) (hV : V ∈ 𝓝 0) (hs : V ⊆ U) : ColFusion W z k c V B T Tr tr Λ where
  nhds := hV
  eigen l hl := h.eigen l (hs hl)
  first l hl := h.first l (hs hl)
  second l hl := h.second l (hs hl)
  scalar := h.scalar
  value l hl := h.value l (hs hl)
  limit l hl := h.limit l (hs hl)
  plucker l hl := h.plucker l (hs hl)
  reduced l hl := h.reduced l (hs hl)
  vacuum := h.vacuum
  three l hl := h.three l (hs hl)

/-! ### Temperature pairs -/

section Thermal
variable {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ)

/-- **The column with n temperature pairs** (05_column.tex:37-46, 89-138), for every weight with [1] = s(η) ≠ 0 and every real z,
on the eigenline `thermal`.  Its eigenvalue Λ = `Cumulant.leading` is 2cosh(z/2) at zero displacements, its vector is there the
product of the singlets of the pairs, and it is simple near zero (stated for `basic` at y = 0, which is (-[1]²)ⁿ W);
L⁻¹ log Tr W^L = log Λ + O(e^{-γL}) with all derivatives; (3.20)-(3.24), where the trace over ℂ² in the second line of (3.20) is
`basic` with the eigenvalue `thermalTr`.  The displacements are λ_i = 2[1]β_i.  The real value of Tr W^L at zero (05:47) is
`value_thermal`. -/
theorem lead_thermal : (Cumulant.leading hW hw z n 0 = 2 * Real.cosh (z/2) ∧
      (thermal hW hw z n).w 0 = Singlet.amplitude ∧ ∀ᶠ β in 𝓝 0,
        LocalLine.Simple (basic W z n 0) (Singlet.canonical n) β ((thermal hW hw z n).w β)) ∧
    (∃ U γ L₀ g, LogTrace
      (fun β : Variables n => colM W (fun _ : Fin n => 1) z (fun _ => 0) fun i => 2 * W.s W.η * β i)
      (Cumulant.leading hW hw z n) U γ L₀ g) ∧
    ∃ U, ColFusion W z (fun _ : Fin n => 1) (fun _ => 0) U
      (fun lam => (thermal hW hw z n).frame (toBeta W lam)) (colT hW hw z n) (redT n (colT hW hw z n)) (thermalTr hW hw z n)
        (fun lam => Cumulant.leading hW hw z n (toBeta W lam)) ∧
      ∀ lam ∈ U, ∀ y, basic W z n y (toBeta W lam) ((thermal hW hw z n).w (toBeta W lam)) =
        thermalTr hW hw z n lam y • (thermal hW hw z n).w (toBeta W lam) := by
  obtain ⟨U, h⟩ := fusion_thermal hW hw z n
  obtain ⟨s1, s2, s3⟩ := thermal_spec hW hw z n
  rw [s1] at s3
  refine ⟨⟨?_, s2, s3⟩, log_trace_thermal hW hw z n, U, h, fun lam hl y => ?_⟩
  · have e : Cumulant.spinSum z = 2 * Real.cosh (z/2) := by
      rw [Real.cosh_eq, Cumulant.spinSum, mul_add, mul_one, ← Real.exp_add, neg_div, show -(z/2) + z = z/2 by ring]; ring
    rw [Cumulant.leading_zero, e]; push_cast; rfl
  have h1 := (h.eigen lam hl).2 1 y
  rwa [show colT hW hw z n (1+1) lam y = thermalTr hW hw z n lam y from Frame.succ _ W z 1 y] at h1

end Thermal

/-! ### One extra pair -/

section Extra
variable {W : Q.Weights} {n m : ℕ} {z t : ℝ} {u : ℂ}

/-- The trace over ℂ² in the second line of (3.20) for the column with an extra pair, an operator on the spins of the sites.  At
y = 0 it is W times the scalars G_d(ζ) of the pairs. -/
def traceOp (W : Q.Weights) (n m : ℕ) (z : ℝ) (u : ℂ) (lam : Fin (n+1) → ℂ) (y : ℂ) :
    Expansion.Vector (mult (Extra.size n m)) → Expansion.Vector (mult (Extra.size n m)) :=
  rawF W.s (mult (Extra.size n m)) W.η z (centers W.η (Extra.center n u) (lastFirst n lam)) (pairs (n+1)) y

/-- **The leading eigenline of the column with n temperature pairs and one extra pair** of dimension m + 1 at u
(05_column.tex:37-46, 89-138).

* `zero`: its eigenvalue Λ is 2cosh(z/2) at zero displacements;
* `gap`: Λ dominates the other eigenvalues near zero displacements, and L⁻¹ log Tr W^L = log Λ + O(e^{-γL}) with all derivatives;
* `fusion`: (3.20)-(3.24) on this line, and the trace over ℂ² in the second line of (3.20) is evaluated on it. -/
structure Leading (A : PairLine W n m z u) : Prop where
  zero : A.value 0 = 2 * Real.cosh (z/2)
  gap : ∃ U γ L₀ g, LogTrace (colM W (Extra.size n m) z (Extra.center n u)) A.value U γ L₀ g
  fusion : ∃ U, ColFusion W z (extraK n m) (extraC n u) U (extraB A) (extraT A) (extraR A) (extraTr A)
      (fun lam => A.value (lastFirst n lam)) ∧
    ∀ lam ∈ U, ∀ y, traceOp W n m z u lam y (A.w (lastFirst n lam)) = extraTr A lam y • A.w (lastFirst n lam)

/-- The eigenvector of W is an eigenvector of the trace over ℂ² in the second line of (3.20) for every y. -/
theorem trace_eigen (hW : Physical W) (hw : W.s W.η ≠ 0) (hm : 0 < m) (A : PairLine W n m z u) : ∀ᶠ lam in 𝓝 0, ∀ y,
    traceOp W n m z u lam y (A.w (lastFirst n lam)) = extraTr A lam y • A.w (lastFirst n lam) := by
  have h : ∀ᶠ l in 𝓝 0, ∀ y, rawF W.s (mult (Extra.size n m)) W.η z (centers W.η (Extra.center n u) l) (pairs (n+1)) y (A.w l) =
      rawF W.s (mult (Extra.size n m)) W.η z (centers W.η (Extra.center n u) l) (pairs (n+1)) y (A.w l)
        (distinguished (Extra.size n m)) • A.w l := by
    filter_upwards [A.simple] with l h y
    have h1 := col_simple h
    refine h1.unique _ ?_
    change rawF _ _ _ _ _ _ 0 (rawF _ _ _ _ _ _ y _) = _
    rw [raw_commute (mult (Extra.size n m)) (fun i => Extra.positive n hm i.1) hW hw z _ (pairs_nodup _) mem_pairs, h1.eigen,
      rawF_smul, Pi.smul_apply, h1.normalized, smul_eq_mul, mul_one]
  exact ((lastFirst n).continuous.tendsto' 0 0 (map_zero _)).eventually h

theorem leading_of (hW : Physical W) (hm : 1 ≤ m) (hr : ∀ j : ℕ, 1 ≤ j → j ≤ m → W.s (j * W.η) ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (ha : Apart (phi W) u.re δ) (hg : W.s (AxisPair.par W m u) * W.s (AxisPair.par W m u + ((m+1:ℕ):ℂ)*W.η) ≠ 0)
    (A : PairLine W n m z u) (h : ∃ U γ L₀ g, LogTrace (colM W (Extra.size n m) z (Extra.center n u)) A.value U γ L₀ g) :
    Leading A := by
  have hw : W.s W.η ≠ 0 := by simpa using hr 1 le_rfl hm
  obtain ⟨U, hU⟩ := fusion_extra hW hm hr hδ ha A
  have h1 := trace_eigen hW hw hm A
  refine ⟨?_, h, U ∩ {lam | ∀ y, traceOp W n m z u lam y (A.w (lastFirst n lam)) = extraTr A lam y • A.w (lastFirst n lam)},
    hU.mono (inter_mem hU.nhds h1) Set.inter_subset_left, fun lam hl => hl.2⟩
  rw [A.value_zero hW hw (fun j hj => hr (m-j) (by omega) (by omega)) hg, character]
  push_cast; rfl

/-- **Δ = 1**: every dimension k + 1 ≥ 2, every centre u with |Im u| < 1, Re u ≠ 0, every n ≥ 0 and every real z. -/
theorem lead_isotropic {k : ℕ} (hk : 1 ≤ k) (hy : |u.im| < 1) (hx : u.re ≠ 0) (z : ℝ) (n : ℕ) :
    Nonempty (PairLine Q.rational n k z u) ∧ ∀ A : PairLine Q.rational n k z u, Leading A := by
  obtain ⟨h1, h2⟩ := log_trace_isotropic hk hy hx z n
  obtain ⟨M, rfl⟩ : ∃ M, k = M+1 := ⟨k-1, by omega⟩
  exact ⟨h1, fun A => leading_of Physical.linear hk
    (fun j hj _ => by simpa using regular_ne one_pos eta_line real_line (m := j) (j := 0) hj) (abs_pos.2 hx) (apart_line _)
    (rational_scalar M hx) A (h2 A)⟩

/-- **Δ = cosh t > 1**: every dimension k + 1 ≥ 2 and every centre u with |Im u| < t, sin(Re u/2) ≠ 0. -/
theorem lead_easyAxis {k : ℕ} (hk : 1 ≤ k) (hy : |u.im| < t) (hx : Real.sin (u.re/2) ≠ 0) (z : ℝ) (n : ℕ) :
    Nonempty (PairLine (Q.trigonometric t) n k z u) ∧ ∀ A : PairLine (Q.trigonometric t) n k z u, Leading A := by
  obtain ⟨h1, h2⟩ := log_trace_easyAxis hk hy hx z n
  obtain ⟨M, rfl⟩ : ∃ M, k = M+1 := ⟨k-1, by omega⟩
  have ht := (abs_nonneg _).trans_lt hy
  exact ⟨h1, fun A => leading_of (Physical.sin t) hk
    (fun j hj _ => by simpa using regular_ne ht (eta_circle t) (real_circle t) (m := j) (j := 0) hj)
    (mul_pos two_pos (abs_pos.2 hx)) (apart_circle t _) (sine_scalar t M hx) A (h2 A)⟩

/-- **Δ = cos t for every real t**: every dimension D = M + 2 with a strict phase φ ∈ {0, π} and every centre u = x + i(φ + y)
in the strip of that phase, x ≠ 0 (`PassNorm.Admissible`, (3.8)). -/
theorem lead_sinh {M : ℕ} {phaseBit : Bool} (hu : u.re ≠ 0)
    (ha : PassNorm.Admissible (M+1) phaseBit t (u.im - Line.phase phaseBit)) (z : ℝ) (n : ℕ) :
    Nonempty (PairLine (Q.hyperbolic t) n (M+1) z u) ∧ ∀ A : PairLine (Q.hyperbolic t) n (M+1) z u, Leading A := by
  obtain ⟨h1, h2⟩ := log_trace_sinh hu ha z n
  have hr := nodes_sinh_ne (PairCol.interior_of (eta_sinh t) ha)
  exact ⟨h1, fun A => leading_of (Physical.sinh t) (Nat.le_add_left 1 M)
    (fun j hj h3 => by simpa [show M + 1 - (M + 1 - j) = j by omega] using hr (M+1-j) (by omega)) (abs_pos.2 hu)
    (apart_sinh t _) (scalar_sinh t phaseBit hu) A (h2 A)⟩

/-- **The rows of the table**: Δ = cos πα with 0 < α ≤ 1/2, α rational or irrational, every row k ≥ 1 with its dimension D_k and
its phase φ_{D_k}, and the centre x₀ + iφ_{D_k}, x₀ ≠ 0. -/
theorem lead_rows {α x₀ : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ Plane.len α) (hx : x₀ ≠ 0)
    (z : ℝ) (n : ℕ) :
    Nonempty (PairLine (Q.hyperbolic (π*α)) n (Inv.dimR α k - 1) z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I)) ∧
    ∀ A : PairLine (Q.hyperbolic (π*α)) n (Inv.dimR α k - 1) z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I),
      Leading A := by
  obtain ⟨M, hM, -, -⟩ := row_conditions h0 h1 hk hk2
  have hA := (Plane.isLen_len h0 h1).adm hk hk2
  obtain ⟨j, hj⟩ := phase_parity α k
  have hb : Plane.phD α k = Line.phase (parityD α k) + 2 * π * j := by rw [(Inv.centre_eq α k).1, hj]; ring
  have h2 := admissible_row hA hk le_rfl (M := M) hM.symm hb (y := 0)
    (by rw [abs_zero]; have := (hA.inv k le_rfl).c_pos; positivity)
  rw [hM, show M + 2 - 1 = M + 1 from rfl]
  exact lead_sinh (phaseBit := parityD α k) (by simpa using hx) (by simpa using h2) z n

end Extra

#print axioms lead_thermal
#print axioms lead_isotropic
#print axioms lead_easyAxis
#print axioms lead_sinh
#print axioms lead_rows
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
