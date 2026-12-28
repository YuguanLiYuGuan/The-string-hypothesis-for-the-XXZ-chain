import AFOSixFar
import AFOSixPlaneChain
import Bridge.SixChainPlane
import Bridge.SixChainRat

/-! Theorem 6.3 under Laws. Adapted from Bridge.SixChainPlane and
Bridge.SixChainRat. Both the local estimates and the mass of roots now
use Original.prob_* and the strict inequalities proved via superharmonicity. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.AF

open Main Lines LinesAxis Lim Inv Axis Seg Asg Trunc Plane
open Raw (Dn likely)
open Ang (reflCyl)
open Gibbs.Bond (pressure)

section Irrational
variable {α : ℝ} {K : Lines.Rule (π*α)} {b z ν : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (hν0 : 0 < ν)
  (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν - 1/2) z) (C : Chains (rulePlane K) ν)
include h0 h hi hν0 hν1 hz

theorem prob_irrationalC :
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => C.law (Real.cos (π*α)) b L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (C.e.r * L) (cylP ∘ C.r L ω)) - ∫ y, f (zeta y) ∂((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0) := by
  have hlaw : C.law (Real.cos (π*α)) b = gibbs C.d.per (π*α) C.d.fst C.d.snd C.V b := gibbsD_cos ..
  rw [hlaw]
  exact Original.prob_irrational (fun L => K.fixed (C.ok L)) (root_planeC C) h0 h hi C.le hν0 hν1 C.dens hz

theorem roots_irrationalC : RootsTo (C.law (Real.cos (π*α)) b) (fun L => C.e.r * L) (fun L i k => posP (C.r L i k))
    (strP volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) (rhoS ⊤ α b z)) := by
  have hL := inf_of_irrational h0 h hi
  exact roots_plane _ C.e (Dn_of_competitor hL (eqComp hL b z)) (AF.prob_irrationalC h0 h hi hν0 hν1 hz C)

theorem piece_irrationalC {x : ℕ → ℝ} (hh : Tendsto x atTop atTop) (hh' : Tendsto (fun L => x L / L) atTop (𝓝 0)) {x₁ x₂ : ℝ}
    (h12 : x₁ < x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (T : Finset (Sp ⊤)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => C.law (Real.cos (π*α)) b L {i | ¬ ∃ S, OnPiece volume (fun i : Sp ⊤ => i.1.len α)
        (fun i k => ((angle α i.1 k : ℝ) : Circ)) (rhoS ⊤ α b z) T (Ioo x₁ x₂) (C.e.r * L) (fun k => posP (C.r L i k))
          (Real.exp (-x L)) δ S ∧
      (∀ s, S.c s ≠ 0 ∧ S.c s ∈ AvP (kinds h0 h (len_top h0 h hi)) C.e L (C.list L i) (S.t s)) ∧ Sep S}) atTop (𝓝 0) := by
  obtain ⟨he, hr, hν, hF, -⟩ := data_planeC h0 h hν0 hν1 hz C
  have h1 := AF.piece_irrational (b := b) (z := z) (C.law (Real.cos (π*α)) b) h0 h hi (Rows.field_nonpos hν0 hν1 hz) C.e he
    _ hr hν hF (fun j hj => est_irrationalC h0 h hi hν0 hν1 hz C hj) (AF.prob_irrationalC h0 h hi hν0 hν1 hz C) hh hh' h12.le hx T hδ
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
  obtain ⟨c, h1, h2⟩ := AF.far_irrational (b := b) (z := z) (C.law (Real.cos (π*α)) b) h0 h hi (Rows.field_nonpos hν0 hν1 hz)
    C.e he _ hr hν hF (fun j hj => est_irrationalC h0 h hi hν0 hν1 hz C hj) (AF.prob_irrationalC h0 h hi hν0 hν1 hz C) sqrt_scale.1 sqrt_scale.2 i₀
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
end Irrational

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
    (fun C hC => by rw [← hC]; exact AF.roots_irrationalC h0 h hi hν0 hν1 hz C)
    (fun C hC x hh hh' x₁ x₂ h12 hx T _ δ hδ => by
      rw [← hC]; exact AF.piece_irrationalC h0 h hi hν0 hν1 hz C hh hh' h12 (fun x hx1 => (hx hx1).2) T hδ)
    (fun i _ x₁ x₂ h12 hx C hC => by
      rw [hG C hC] at hx
      rw [← hC, hG C hC]; exact AF.far_irrationalC h0 h hi hν0 hν1 hz C i h12 hx)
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

#print axioms AF.prob_irrationalC
#print axioms AF.theorem_6_irrational

open Main Lines LinesAxis Lim Inv Axis Seg Asg Trunc Plane
open Raw (Dn likely)
open Gibbs.Bond (pressure)

section Rational
variable {α : ℝ} {K : ℕ} {c : XXZ.StringsIX.Resonance.Model} (hK : Complete α K) (hs : c.strip) (hα : c.t = π * α)
  (hsK : c.s = Src.dimD α K) {hn : Complex.sinh (Complex.I * ((π*α : ℝ) : ℂ)) ≠ 0} {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
  (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν - 1/2) z)
  (C : Chains (rulePlane (presetRule c.p c.hs hn Rel.rellich_sector)) ν)
include hK hs hα hsK hν0 hν1 hz

theorem prob_rationalC :
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => C.law (Real.cos (π*α)) b L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (C.e.r * L) (cylP ∘ C.r L ω)) - ∫ y, f (zeta y) ∂((Plane.target α K (rhoE K α b z) (tauE K α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0) := by
  have hlaw : C.law (Real.cos (π*α)) b = gibbs C.d.per (π*α) C.d.fst C.d.snd C.V b := gibbsD_cos ..
  rw [hlaw]
  have hF : ∀ L, Inversion.Reorder.Fusion.Selection.Prescribed C.d.per L (C.m L) c.p c.s (π*α) C.d.fst C.d.snd (C.V L) (C.f L)
    (C.q L) := C.ok
  have ht : (c.s:ℝ) * (π * α) = c.p * π := by rw [← hα]; exact c.hp
  have hp : α = c.p / c.s := by
    apply (eq_div_iff (by exact_mod_cast (show c.s ≠ 0 by have := c.hs; omega))).2
    apply mul_left_cancel₀ Real.pi_ne_zero
    linear_combination ht
  exact Original.prob_rational hs.1 hp hK.pos hK.le_half hK hF (root_planeC C) C.le hν0 hν1 C.dens hz

theorem roots_rationalC : RootsTo (C.law (Real.cos (π*α)) b) (fun L => C.e.r * L) (fun L i k => posP (C.r L i k))
    (strP volume (fun i : Sp (K:ℕ∞) => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) (rhoS K α b z)) := by
  have hL := hK.isLen
  exact roots_plane _ C.e (Dn_of_competitor hL (eqComp hL b z)) (AF.prob_rationalC hK hs hα hsK hν0 hν1 hz C)

theorem piece_rationalC {x₁ x₂ : ℝ} (h12 : x₁ < x₂) (hx : Icc x₁ x₂ ⊆ halfR C.e \ {0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ y₁ y₂ : ℝ, y₁ < y₂ → Icc y₁ y₂ ⊆ Ioo x₁ x₂ → ∀ T : Finset (Sp (K:ℕ∞)), (∀ i ∈ T, 1 ≤ i.1.len α) →
      ∀ δ : ℝ, 0 < δ → Tendsto (fun L => C.law (Real.cos (π*α)) b L {i | ¬ ∃ S, OnPiece volume
          (fun i : Sp (K:ℕ∞) => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) (rhoS K α b z) T (Ioo y₁ y₂) (C.e.r * L)
          (fun k => posP (C.r L i k)) (Real.exp (-c * L)) δ S ∧
        (∀ s, S.c s ≠ 0 ∧ S.c s ∈ AvP (kinds hK.pos hK.le_half hK.isLen.eq_len) C.e L (C.list L i) (S.t s)) ∧ Sep S})
          atTop (𝓝 0) := by
  obtain ⟨he, hr, hν, hF, -⟩ := data_planeC hK.pos hK.le_half hν0 hν1 hz C
  obtain ⟨h32, -, h63⟩ := data_rationalC hK hs hα hsK hν0 hν1 hz C
  obtain ⟨c', h1, h2⟩ := AF.piece_rational_exp (b := b) (z := z) (C.law (Real.cos (π*α)) b) hK (Rows.field_nonpos hν0 hν1 hz) C.e he _ hr hν hF
    (fun j h1 h2 => h32 j h1 (by exact_mod_cast h2)) (AF.prob_rationalC hK hs hα hsK hν0 hν1 hz C) (ς := fun L _ => signJ α K (C.e.r * C.m L))
    (fun L _ => signJ_sq _ _ _) (fun L i => signJ_turn hK hK.pos _) h63 h12 hx
  refine ⟨c', h1, fun y₁ y₂ h3 h4 T hT δ hδ => ?_⟩
  have hy : ∀ x ∈ Icc y₁ y₂, x ≠ 0 := fun x hx1 => (hx (Ioo_subset_Icc_self (h4 hx1))).2
  refine piece_pos (n := fun L _ => C.e.r * C.m L) (N := fun L => C.e.r * L) (η := fun L => Real.exp (-c' * L))
    (Pos := fun L i j x => Pos (psiS (C.e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (signJ α K (C.e.r * C.m L))
      (rowsP C L i) α K j.1) x)
    (Pos' := fun L i j x => x ≠ 0 ∧ x ∈ AvP (kinds hK.pos hK.le_half hK.isLen.eq_len) C.e L (C.list L i) j)
    (fun j _ => ?_) (h2 y₁ y₂ h3 h4 T hT δ hδ)
  filter_upwards [avail_rationalC hK hs hα hsK hν0 hν1 hz C h3.le hy j] with a h5 x hx1 h6
  exact ⟨hy x (Ioo_subset_Icc_self hx1), (h5 x (Ioo_subset_Icc_self hx1)).2 h6⟩
end Rational

theorem theorem_6_rational {α : ℝ} {p s : ℕ} (hps : p.Coprime s) (hα : α = p / s) (h0 : 0 < α) (h : α ≤ 1/2)
    {l T H : ℝ → ℝ → ℕ → ℝ → ℝ} (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π * α))) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, PresetRoots p s (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hd : HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z) :
    ∃ c : ℝ → ℝ → ℝ, (∀ a₁ a₂, 0 < c a₁ a₂) ∧ ∀ P ∈ Laws B (turn neg b) z ν,
      (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ S : ∀ n i, Choice (fun j : {j // Main.Listed α j} => (entry α j).u) (e.r * (B n).minority i),
          StrongStrings (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
            (fun j k => theta α j k) (fun j => rhoP α z (l b z) (T b z) j)
            (fun n i j => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
              (e.r * (B n).minority i) j) h S ∧
          ExpWith (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
            (fun j k => theta α j k) c S ∧
          ∀ j, HasDensity (hyperbolic α) P (e.conv J neg 0) (occupiedBy S j) (rhoP α z (l b z) (T b z) j)) ∧
      ∀ j : {j // Main.Listed α j}, HasDensity (hyperbolic α) P (e.conv J neg 0)
        (fun n i => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
        (totP α (T b z) j) := by
  obtain ⟨K, m, hK, hs, hm, hsK, rfl, rfl⟩ := Rational.model_of hps hα h0 h
  have hn : Complex.sinh (Complex.I * ((π*α : ℝ) : ℂ)) ≠ 0 := Lines.sinh_ne h0 (by linarith)
  have hz := field_deriv h0 h hS hd
  have hc := number_limit hJ B hz
  have hw' : ∀ n, (rulePlane (presetRule m.p m.hs hn Rel.rellich_sector)).Admits (B n) (w n) := fun n =>
    rulePlane_admits _ (B n) (hw n)
  have hG : ∀ C : Chains (rulePlane (presetRule m.p m.hs hn Rel.rellich_sector)) ν, C.e.r = e.r →
      halfR ((e.conv J neg 0).toEnds 0) = halfR C.e := fun C hC => halfR_congr ((conv_ends_r J neg 0 0 e).trans hC.symm)
  have run := run_exp hJ B hw' hν0.le hν1 hc (Av := AvP (kinds h0 h hK.isLen.eq_len))
    (chart_hyperbolic α (e.conv J neg 0) (fun i : Sp (K:ℕ∞) => i.1.len α) (fun i k => angle α i.1 k) (rhoS K α b z))
    (Dn_of_competitor hK.isLen (eqComp hK.isLen b z))
  obtain ⟨c, h1, h2⟩ := run
    (fun C hC => by rw [← hC]; exact AF.roots_rationalC hK hs hm hsK hν0 hν1 hz C)
    (fun x₁ x₂ h12 hx C hC => by
      rw [hG C hC] at hx
      rw [← hC]; exact AF.piece_rationalC hK hs hm hsK hν0 hν1 hz C h12 hx)
  refine ⟨c, h1, fun P hP => ⟨fun x hh hh' => ?_, fun j => ?_⟩⟩
  · obtain ⟨S, h4, h5, h6⟩ := h2 P hP x hh hh'
    obtain ⟨h7, h8⟩ := strong_kinds h0 h hK.isLen.eq_len (hS b z) h4 h6
    exact ⟨_, h7, h5.rename _ _ (kinds_angle h0 h _), h8⟩
  · simp only [posPlane_eq, kinds_tot h0 h hK.isLen.eq_len (hS b z) j]
    refine run_density hJ B hw' hν0.le hν1 hc (A := fun d L x => planeE α d L ((hyperbolic α).Q x.2) x.1 j)
      (fun C hC a₁ a₂ h4 h5 => ?_) P hP
    have h6 := dens_rationalC hK hs hm hsK hν0 hν1 hz C (kinds h0 h hK.isLen.eq_len j) h4 fun x hx h0 =>
      ((chart_hyperbolic α (e.conv J neg 0) (fun i : Sp (K:ℕ∞) => i.1.len α) (fun i k => angle α i.1 k) (rhoS K α b z)).inner x
        (h5 hx)).2 h0
    rw [← hC]
    unfold AvP at h6
    simp only [Equiv.symm_apply_apply] at h6
    exact h6

#print axioms AF.prob_rationalC
#print axioms AF.theorem_6_rational

end XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
end
