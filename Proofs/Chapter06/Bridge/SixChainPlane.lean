import Bridge.SixChainEnd
import Bridge.SixChainList
import Bridge.SixChainRun
import Bridge.SixFixedP
import Bridge.SixPieceL
import Bridge.StepsBase

/-!
Theorems 6.1 and 6.2 (13b_precision.tex, l. 5-15; 13c_distinct.tex, l. 2-7) for the actual finite chains with the anisotropies
±cos πα, 0 < α ≤ 1/2: the inputs of Theorem A for a chain with fixed boundary terms, and irrational angles.

* `data_planeC`: the inputs of Theorem A, for every rule that admits joint eigenbases (`rulePlane`).
* `avail_irrationalC`, `roots_irrationalC`, `piece_irrationalC`, `far_irrationalC`, `dens_irrationalC`: the statements of
  `Bridge.SixPieceP`, `Bridge.SixFixedP` and `Bridge.SixDensity` for such a chain, with the available positions of the statement
  files (`posPlane`).
* `theorem_6_irrational`: Theorems 6.1 and 6.2.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Lim Inv Seg Asg Trunc Plane
open Raw (Dn likely)
open Ang (reflCyl)
open Gibbs.Bond (pressure)

/-! ### One chain -/

section Data
variable {α : ℝ} {K : Lines.Rule (π*α)} {b z ν : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
  (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν - 1/2) z) (C : Chains (rulePlane K) ν)

/-- The fused eigenvalues of the i-th vector for Δ = cos πα. -/
def rowsP (L : ℕ) (s : Sector L (C.m L)) : ℕ → ℕ → ℂ → ℂ := fusedT C.e Complex.sinh Complex.cosh (π*α) L (C.f L s)

theorem root_planeC (L : ℕ) (i : Sector L (C.m L)) : ∃ c : ℂ, c ≠ 0 ∧ ∀ x,
    Bax.poly Complex.sinh Complex.cosh (C.q L i) (ends C.d.per C.d.fst C.d.snd) x = c * Qplane (C.r L i) x := by
  obtain ⟨c, h1, h2⟩ := C.root L i
  exact ⟨c, h1, fun x => (h2 x).trans (congrArg (c * ·) (congrFun (Regime.Qplane_eq (α := α) (C.r L i)).symm x))⟩

include h0 h hν0 hν1 hz

/-- The inputs of Theorem A for Δ = cos πα, 0 < α ≤ 1/2, for a chain with fixed boundary terms. -/
theorem data_planeC :
    UnitTwist C.e ∧ (∀ L i, ∃ σ : Equiv.Perm (Fin (C.e.r * C.m L)), ∀ k, cylP (C.r L i (σ k)) = reflCyl (cylP (C.r L i k))) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun L => C.law (Real.cos (π*α)) b L
      {_i | ε ≤ |((C.e.r * C.m L : ℕ) : ℝ) / (C.e.r * L : ℕ) - ν|}) atTop (𝓝 0)) ∧
    (∀ L i, HolExt (C.e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (C.r L i)) (π*α) {0} (rowsP C L i)) ∧
    ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → SecEst (C.law (Real.cos (π*α)) b) (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => C.e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (rowsP C) (fun L => C.e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (dMean (dimR α j - 2) (π*α) (parityD α j) b z) := by
  have hF := fun L => K.fixed (C.ok L)
  have hlaw : C.law (Real.cos (π*α)) b = gibbs C.d.per (π*α) C.d.fst C.d.snd C.V b := gibbsD_cos ..
  refine ⟨ends_unit _ _ _, Steps.conj_plane hF (root_planeC C), Steps.num C.dens _ C.e, Steps.hol_plane hF (root_planeC C),
    fun j h1 h2 => ?_⟩
  have h3 : ν < 1 := by linarith
  rw [hlaw]
  exact Steps.sec_plane hF h0 h C.le hν0 h3 C.dens hz h1 h2

omit hν0 hν1 in
theorem field_planeC : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z :=
  hz.congr_of_eventuallyEq (.of_forall fun y => (pressure_easyPlane h0 h b y).symm)

end Data

/-! ### Irrational angles -/

/-- The densities ρ_i of the types U_j, V_J of the library at the parameters b, z. -/
abbrev rhoS (Λ : ℕ∞) (α b z : ℝ) (i : Sp Λ) : ℝ → ℝ := spd (rhoE Λ α b z) (tauE Λ α b z) i.1

/-- The available positions of the types U_j, V_J of the library, with their numbers j in Definition 1.1. -/
def AvP {α : ℝ} {Λ : ℕ∞} (φ : {j : ℕ // Main.Listed α j} ≃ Sp Λ) (d : Lim.Ends) (L : ℕ) (x : RootList (hyperbolic α)) (i : Sp Λ) :
    Set ℝ := planeE α d L ((hyperbolic α).Q x.2) x.1 (φ.symm i).1

/-- The strings of Theorem 6.1 for the types of the library are such strings for the recorded triples of Definition 1.1. -/
theorem strong_kinds {α b z : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {Λ : ℕ∞} (hΛ : Λ = len α) {l T H : ℕ → ℝ → ℝ} (hS : Equil α b z l T H)
    {J h' Δ : ℝ} {neg : Bool} {e : Boundary} {B : ∀ n, JointBasis J h' Δ e n}
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} {P : ∀ n, Measure (Spins (n+2))} {x : ℕ → ℝ}
    {S : ∀ n i, Choice (fun i : Sp Λ => i.1.len α) (e.r * (B n).minority i)}
    (h1 : StrongStrings (hyperbolic α) P (e.conv J neg 0) w (fun i : Sp Λ => i.1.len α) (fun i k => angle α i.1 k) (rhoS Λ α b z)
      (fun n i j => AvP (kinds h0 h hΛ) ((e.conv J neg fun _ => (B n).M i).toEnds (n+2)) (n+2) ⟨_, w n i⟩ j) x S)
    (h2 : ∀ j : Sp Λ, 1 ≤ j.1.len α → HasDensity (hyperbolic α) P (e.conv J neg 0) (occupiedBy S j) (rhoS Λ α b z j)) :
    StrongStrings (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k)
      (fun j => rhoP α z l T j) (fun n i j => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
        (e.r * (B n).minority i) j) x (fun n i => rename (kinds h0 h hΛ) (kinds_len h0 h hΛ) (S n i)) ∧
    ∀ j, HasDensity (hyperbolic α) P (e.conv J neg 0)
      (occupiedBy (fun n i => rename (kinds h0 h hΛ) (kinds_len h0 h hΛ) (S n i)) j) (rhoP α z l T j) := by
  refine ⟨h1.rename _ _ (kinds_angle h0 h hΛ) (kinds_rho h0 h hΛ hS) fun n i j x hx => ?_, fun j => ?_⟩
  · rw [posPlane_eq]
    unfold AvP at hx
    rwa [Equiv.symm_apply_apply] at hx
  · rw [occupied_rename, kinds_rho h0 h hΛ hS]
    exact h2 _ (kinds_pos h0 h hΛ _)

section Irrational
variable {α : ℝ} {K : Lines.Rule (π*α)} {b z ν : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (hν0 : 0 < ν)
  (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν - 1/2) z) (C : Chains (rulePlane K) ν)
include h0 h hi

theorem len_top : (⊤:ℕ∞) = len α := ((len_eq_top_iff h0 h).2 hi).symm

include hν0 hν1 hz

/-- `data_planeC` for all rows of the infinite table. -/
theorem est_irrationalC {j : ℕ} (hj : 1 ≤ j) :
    SecEst (C.law (Real.cos (π*α)) b) (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => C.e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (rowsP C) (fun L => C.e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (dMean (dimR α j - 2) (π*α) (parityD α j) b z) :=
  (data_planeC h0 h hν0 hν1 hz C).2.2.2.2 j hj (by rw [(len_eq_top_iff h0 h).2 hi]; exact le_top)

/-- With probability tending to one, the available positions of the j-th type in an interval without 0 are the points with
Ψ(x) = -|Ψ(x)| for the function Ψ of the library. -/
theorem avail_irrationalC {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    ∀ᶠ a : Σ L, Sector L (C.m L) in likely (C.law (Real.cos (π*α)) b), ∀ x ∈ Icc x₁ x₂,
      x ∈ planeE α C.e a.1 ((hyperbolic α).Q (C.r a.1 a.2)) (C.e.r * C.m a.1) j ↔
        Pos (psiP (C.e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (rowsP C a.1 a.2) α j) x := by
  obtain ⟨he, hr, hν, hF, -⟩ := data_planeC h0 h hν0 hν1 hz C
  obtain ⟨τ, b₀, M, h1, -, h2⟩ := phaseOn_ordinary (C.law (Real.cos (π*α)) b) (inf_of_irrational h0 h hi) b z C.e he _ hr hν hF
    (fun j h1 _ => est_irrationalC h0 h hi hν0 hν1 hz C h1) h12 hx hj le_top
  filter_upwards [h2] with a h3 x hx'
  have h4 := plane_avail C.e a.1 (C.r a.1 a.2) (hF a.1 a.2) h0 h hj (definition_1_1_irrational h0 h hi (j+1)).1 (hx x hx')
    (C.e.r * C.m a.1)
  refine ⟨h4.1, h4.2 (h3.ne x ⟨?_, ?_⟩)⟩
  · rw [Complex.ofReal_re]
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  · simpa using h1

theorem roots_irrationalC : RootsTo (C.law (Real.cos (π*α)) b) (fun L => C.e.r * L) (fun L i k => posP (C.r L i k))
    (strP volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) (rhoS ⊤ α b z)) := by
  obtain ⟨he, hr, hν, hF, -⟩ := data_planeC h0 h hν0 hν1 hz C
  have hL := inf_of_irrational h0 h hi
  exact roots_plane _ C.e (Dn_of_competitor hL (eqComp hL b z)) (Inv.thmA_irrational_of_est _ h0 h hi
    (Rows.field_nonpos hν0 hν1 hz) (field_planeC h0 h hz) C.e he _ hr hν hF
      fun j hj => est_irrationalC h0 h hi hν0 hν1 hz C hj).2.2.2

omit hν0 hν1 hz in
theorem idx_irrational (i : Sp ⊤) : ((kinds h0 h (len_top h0 h hi)).symm i).1 = i.1.idx := by
  have h1 := kinds_symm h0 h (len_top h0 h hi) i
  rw [← h1]
  exact (congrArg Species.idx (ite_eq_left (definition_1_1_irrational h0 h hi _).1 : kind α _ = .U _)).symm

theorem piece_irrationalC {x : ℕ → ℝ} (hh : Tendsto x atTop atTop) (hh' : Tendsto (fun L => x L / L) atTop (𝓝 0)) {x₁ x₂ : ℝ}
    (h12 : x₁ < x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (T : Finset (Sp ⊤)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => C.law (Real.cos (π*α)) b L {i | ¬ ∃ S, OnPiece volume (fun i : Sp ⊤ => i.1.len α)
        (fun i k => ((angle α i.1 k : ℝ) : Circ)) (rhoS ⊤ α b z) T (Ioo x₁ x₂) (C.e.r * L) (fun k => posP (C.r L i k))
          (Real.exp (-x L)) δ S ∧
      (∀ s, S.c s ≠ 0 ∧ S.c s ∈ AvP (kinds h0 h (len_top h0 h hi)) C.e L (C.list L i) (S.t s)) ∧ Sep S}) atTop (𝓝 0) := by
  obtain ⟨he, hr, hν, hF, -⟩ := data_planeC h0 h hν0 hν1 hz C
  have h1 := piece_irrational (C.law (Real.cos (π*α)) b) h0 h hi (Rows.field_nonpos hν0 hν1 hz) (field_planeC h0 h hz) C.e he
    _ hr hν hF (fun j hj => est_irrationalC h0 h hi hν0 hν1 hz C hj) hh hh' h12.le hx T hδ
  refine piece_pos (n := fun L _ => C.e.r * C.m L) (N := fun L => C.e.r * L) (η := fun L => Real.exp (-x L))
    (Pos := fun L i j x => Pos (psiP (C.e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (rowsP C L i) α j.1.idx) x)
    (Pos' := fun L i j x => x ≠ 0 ∧ x ∈ AvP (kinds h0 h (len_top h0 h hi)) C.e L (C.list L i) j) (fun j _ => ?_) h1
  filter_upwards [avail_irrationalC h0 h hi hν0 hν1 hz C h12.le hx (Species.idx_mem j.2).1] with a h3 x hx1 h4
  refine ⟨hx x (Ioo_subset_Icc_self hx1), ?_⟩
  unfold AvP
  rw [idx_irrational h0 h hi]
  exact (h3 x (Ioo_subset_Icc_self hx1)).2 h4

theorem far_irrationalC (i₀ : Sp ⊤) {x₁ x₂ : ℝ} (h12 : x₁ < x₂) (hx : Icc x₁ x₂ ⊆ halfR C.e \ {0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => C.law (Real.cos (π*α)) b L {i | ¬ ∀ S,
      Fits volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) (rhoS ⊤ α b z) (halfR C.e) (C.e.r * L)
        (fun k => posP (C.r L i k)) ε S →
      S.Near (fun i k => ((angle α i.1 k : ℝ) : Circ)) (halfR C.e) (fun k => posP (C.r L i k))
        (Real.exp (-(10 * bL (√(L:ℝ)) L))) →
      (∀ s, S.c s ≠ 0 ∧ S.c s ∈ AvP (kinds h0 h (len_top h0 h hi)) C.e L (C.list L i) (S.t s)) → Sep S →
      ((far S (fun i k => ((angle α i.1 k : ℝ) : Circ)) (fun k => posP (C.r L i k)) i₀ (Icc x₁ x₂)
        (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (C.e.r * L : ℕ)}) atTop (𝓝 0) := by
  obtain ⟨he, hr, hν, hF, -⟩ := data_planeC h0 h hν0 hν1 hz C
  obtain ⟨τ, hτ, -, hτ'⟩ := Inv.exists_margin ((halfR_open C.e).sdiff isClosed_singleton) h12.le hx one_pos
  obtain ⟨c, h1, h2⟩ := far_irrational (C.law (Real.cos (π*α)) b) h0 h hi (Rows.field_nonpos hν0 hν1 hz) (field_planeC h0 h hz)
    C.e he _ hr hν hF (fun j hj => est_irrationalC h0 h hi hν0 hν1 hz C hj) sqrt_scale.1 sqrt_scale.2 i₀
    (a₁ := x₁ - τ) (a₂ := x₂ + τ) (by linarith) h12.le (by linarith) hτ'
  refine ⟨c, h1, fun κ hκ => ?_⟩
  obtain ⟨ε, h3, h4⟩ := h2 κ hκ
  refine ⟨ε, h3, far_pos (n := fun L _ => C.e.r * C.m L) (N := fun L => C.e.r * L)
    (η := fun L => Real.exp (-(10 * bL (√(L:ℝ)) L))) (η' := fun L => Real.exp (-c * L))
    (Pos := fun L i j x => Pos (psiP (C.e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (rowsP C L i) α j.1.idx) x)
    (Pos' := fun L i j x => x ≠ 0 ∧ x ∈ AvP (kinds h0 h (len_top h0 h hi)) C.e L (C.list L i) j)
    (fun L i j x h5 => ?_) h4⟩
  have h6 := h5.2
  unfold AvP at h6
  rw [idx_irrational h0 h hi] at h6
  exact (plane_avail C.e L (C.r L i) (hF L i) h0 h (Species.idx_mem j.2).1 (definition_1_1_irrational h0 h hi _).1 h5.1 _).1 h6

theorem dens_irrationalC {j : ℕ} (hj : 1 ≤ j) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    NumLim (C.law (Real.cos (π*α)) b) (fun L => C.e.r * L)
      (fun L i => {x ∈ Icc x₁ x₂ | x ∈ planeE α C.e L ((hyperbolic α).Q (C.list L i).2) (C.list L i).1 j})
      (∫ x in Icc x₁ x₂, TE α b z j x) := by
  obtain ⟨he, hr, hν, hF, -⟩ := data_planeC h0 h hν0 hν1 hz C
  refine numLim_pos ?_ (avail_ordinary (C.law (Real.cos (π*α)) b) (inf_of_irrational h0 h hi) b z C.e he _ hr hν hF
    (fun j h1 _ => est_irrationalC h0 h hi hν0 hν1 hz C h1) hx hj le_top)
  exact avail_irrationalC h0 h hi hν0 hν1 hz C h12 hx hj

end Irrational

/-- **Theorems 6.1 and 6.2 for the finite chains with the anisotropies ±cos πα, 0 < α ≤ 1/2 irrational** (13b_precision.tex,
l. 5-15; 13c_distinct.tex, l. 2-7), for every joint eigenbasis with the roots of its Baxter polynomials.  The types are the
recorded triples of Definition 1.1. -/
theorem theorem_6_irrational {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π * α))) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, Roots (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hd : HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z) :
    ∃ c : {j // Main.Listed α j} → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ ∀ P ∈ Laws B (turn neg b) z ν,
      (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ S : ∀ n i, Choice (fun j : {j // Main.Listed α j} => (entry α j).u) (e.r * (B n).minority i),
          StrongStrings (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
            (fun j k => theta α j k) (fun j => rhoP α z (l b z) (T b z) j)
            (fun n i j => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
              (e.r * (B n).minority i) j) h S ∧
          FixedWith (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
            (fun j k => theta α j k) c S ∧
          ∀ j, HasDensity (hyperbolic α) P (e.conv J neg 0) (occupiedBy S j) (rhoP α z (l b z) (T b z) j)) ∧
      ∀ j : {j // Main.Listed α j}, HasDensity (hyperbolic α) P (e.conv J neg 0)
        (fun n i => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
        (totP α (T b z) j) := by
  have hz := field_deriv h0 h hS hd
  have hL := inf_of_irrational h0 h hi
  have hc := number_limit hJ B hz
  have hw' : ∀ n, (rulePlane (anyRule (π*α))).Admits (B n) (w n) := fun n => rulePlane_admits _ (B n) (any_admits (B n) (hw n))
  have hG : ∀ C : Chains (rulePlane (anyRule (π*α))) ν, C.e.r = e.r → halfR ((e.conv J neg 0).toEnds 0) = halfR C.e :=
    fun C hC => halfR_congr ((conv_ends_r J neg 0 0 e).trans hC.symm)
  have run := run_line hJ B hw' hν0.le hν1 hc (Av := AvP (kinds h0 h (len_top h0 h hi)))
    (chart_hyperbolic α (e.conv J neg 0) (fun i : Sp ⊤ => i.1.len α) (fun i k => angle α i.1 k) (rhoS ⊤ α b z))
    (Dn_of_competitor hL (eqComp hL b z))
  obtain ⟨c, h1, h2⟩ := run
    (fun C hC => by rw [← hC]; exact roots_irrationalC h0 h hi hν0 hν1 hz C)
    (fun C hC x hh hh' x₁ x₂ h12 hx T _ δ hδ => by
      rw [← hC]; exact piece_irrationalC h0 h hi hν0 hν1 hz C hh hh' h12 (fun x hx1 => (hx hx1).2) T hδ)
    (fun i _ x₁ x₂ h12 hx C hC => by
      rw [hG C hC] at hx
      rw [← hC, hG C hC]; exact far_irrationalC h0 h hi hν0 hν1 hz C i h12 hx)
  refine ⟨fun j => c (kinds h0 h (len_top h0 h hi) j), fun _ _ _ => h1 _ _ _, fun P hP => ⟨fun x hh hh' => ?_, fun j => ?_⟩⟩
  · obtain ⟨S, h4, h5, h6⟩ := h2 P hP x hh hh'
    obtain ⟨h7, h8⟩ := strong_kinds h0 h (len_top h0 h hi) (hS b z) h4 h6
    exact ⟨_, h7, h5.rename _ _ (kinds_angle h0 h _), h8⟩
  · have h3 : totP α (T b z) j = TE α b z j :=
      (kinds_tot h0 h (len_top h0 h hi) (hS b z) j).trans (congrArg (TE α b z) (by
        rw [← idx_irrational h0 h hi, Equiv.symm_apply_apply]))
    simp only [posPlane_eq, h3]
    refine run_density hJ B hw' hν0.le hν1 hc (A := fun d L x => planeE α d L ((hyperbolic α).Q x.2) x.1 j)
      (fun C hC a₁ a₂ h4 h5 => ?_) P hP
    rw [← hC]
    exact dens_irrationalC h0 h hi hν0 hν1 hz C j.2.1 h4 fun x hx h0 =>
      ((chart_hyperbolic α (e.conv J neg 0) (fun i : Sp ⊤ => i.1.len α) (fun i k => angle α i.1 k) (rhoS ⊤ α b z)).inner x
        (h5 hx)).2 h0

#print axioms data_planeC
#print axioms theorem_6_irrational
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
