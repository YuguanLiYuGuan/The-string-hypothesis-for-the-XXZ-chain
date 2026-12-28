import Bridge.SixChainPlane

/-!
Theorem 6.1 (13b_precision.tex, l. 5-15) for the actual finite chains with the anisotropies ±cos πα, α = p/s ∈ (0,1/2] rational,
with the second sentence of the theorem: deviations at most e^{-cL} over every fixed compact interval of centres that does not
contain 0.

The joint eigenbases and the Baxter polynomials are those of the prescription 02_spectrum.tex, l. 197-211 (`PresetRoots`), as in
Theorem A at these angles.  The last row of the table has two types with the same total density; one available position can be the
centre of a string of each of them, and strings of one type have different centres.

* `data_rationalC`: the further inputs of Theorem A for a chain with fixed boundary terms, (5.23) and (6.3), which are theorems.
* `avail_rationalC`, `roots_rationalC`, `piece_rationalC`, `dens_rationalC`: the statements of `Bridge.SixPieceL` and
  `Bridge.SixDensity` for such a chain, with the available positions of the statement files (`posPlane`).
* `theorem_6_rational`: Theorem 6.1.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Lim Inv Seg Asg Trunc Plane
open Raw (Dn likely)
open Gibbs.Bond (pressure)

/-! ### One chain -/

section Rational
variable {α : ℝ} {K : ℕ} {c : XXZ.StringsIX.Resonance.Model} (hK : Complete α K) (hs : c.strip) (hα : c.t = π * α)
  (hsK : c.s = Src.dimD α K) {hn : Complex.sinh (Complex.I * ((π*α : ℝ) : ℂ)) ≠ 0} {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
  (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν - 1/2) z)
  (C : Chains (rulePlane (presetRule c.p c.hs hn Rel.rellich_sector)) ν)
include hK hs hα hsK hν0 hν1 hz

/-- The inputs of Theorem A at a rational angle for a chain with fixed boundary terms: the estimates of Section 3.2 for the rows
of the table, (5.23) and (6.3). -/
theorem data_rationalC :
    (∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (K:ℕ∞) → SecEst (C.law (Real.cos (π*α)) b) (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => C.e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (rowsP C) (fun L => C.e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (dMean (dimR α j - 2) (π*α) (parityD α j) b z)) ∧
    (∃ Is, Ang.DataRow α b z K Is ∧ Ang.LimitDp α (π * (row α K).c)
      (Ang.calP ((row α K).u + (row α K).v : ℕ) Is fun x => TE α b z K x - rhoE K α b z K x - tauE K α b z x)
      (C.law (Real.cos (π*α)) b) (fun L => ((C.e.r * L : ℕ) : ℝ)) fun L i => Qplane (C.r L i)) ∧
    ∀ L i, Div63 (Qplane (C.r L i)) (rowsP C L i) (π*α) ((row α K).u + (row α K).v) := by
  have h0 := hK.pos
  have h := hK.le_half
  have hF : ∀ L, Inversion.Reorder.Fusion.Selection.Prescribed C.d.per L (C.m L) c.p c.s (π*α) C.d.fst C.d.snd (C.V L) (C.f L)
    (C.q L) := C.ok
  refine ⟨fun j h1 h2 => (data_planeC h0 h hν0 hν1 hz C).2.2.2.2 j h1 (by rw [← hK.isLen.eq_len]; exact h2), ?_, fun L i => ?_⟩
  · have h1 := Ang.exists_I hK.isLen b z hK.one_le le_rfl
    have hIs : Ang.DataRow α b z K _ := ⟨h1.1, h1.2.1, h1.2.2⟩
    refine ⟨_, hIs, ?_⟩
    have hlaw : C.law (Real.cos (π*α)) b = gibbs C.d.per (π*α) C.d.fst C.d.snd C.V b := gibbsD_cos ..
    let c' : XXZ.StringsIX.Resonance.Model := {c with per := C.d.per, b := C.d.fst, d := C.d.snd}
    have h2 := Rows.limitDp_preset (c := c') (V := C.V) (f := C.f) (q := C.q) hK hs hα hsK (fun L => Rel.rellich_sector L
      ⟨C.m L, Nat.lt_succ_of_le (C.le L)⟩) (fun L => by rw [show c'.t = π*α from hα]; exact hF L) hν0 hν1 C.dens
      (by rw [show c'.t = π*α from hα]; exact hz) (clusters b z _) (mid428 h0 h hK.isLen)
      (Rows.returns524_actual (c := c') hK hs hα hsK b z) C.r (root_planeC C) hIs
    rw [hlaw]
    exact h2
  · obtain ⟨a, h1, h2⟩ := root_planeC C L i
    have h3 : c.s = (row α K).u + (row α K).v := hsK
    have h4 := u_pos α K hK.one_le
    have h5 := (hK.toAdm.inv K le_rfl).v_pos
    rw [← h3]
    exact div63_prescribed (hF L) i (by omega) hs.1 (by rw [← hα]; exact c.hp) h1 h2

/-- With probability tending to one, the available positions of a type in an interval without 0 are the points with
Ψ(x) = -|Ψ(x)| for the function Ψ of the library. -/
theorem avail_rationalC {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (i : Sp (K:ℕ∞)) :
    ∀ᶠ a : Σ L, Sector L (C.m L) in likely (C.law (Real.cos (π*α)) b), ∀ x ∈ Icc x₁ x₂,
      x ∈ AvP (kinds hK.pos hK.le_half hK.isLen.eq_len) C.e a.1 (C.list a.1 a.2) i ↔
        Pos (psiS (C.e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (signJ α K (C.e.r * C.m a.1)) (rowsP C a.1 a.2)
          α K i.1) x := by
  obtain ⟨he, hr, hν, hF, -⟩ := data_planeC hK.pos hK.le_half hν0 hν1 hz C
  obtain ⟨h32, -, -⟩ := data_rationalC hK hs hα hsK hν0 hν1 hz C
  have key : ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ a : Σ L, Sector L (C.m L) in likely (C.law (Real.cos (π*α)) b), ∀ w ∈ Har.Rect x₁ x₂ 0 τ,
      psiS (C.e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (signJ α K (C.e.r * C.m a.1)) (rowsP C a.1 a.2)
        α K i.1 w ≠ 0 := by
    by_cases hi : i.1.idx < K
    · obtain ⟨τ, b₀, M, h1, -, h2⟩ := phaseOn_ordinary (C.law (Real.cos (π*α)) b) hK.isLen b z C.e he _ hr hν hF h32 h12 hx
        (Species.idx_mem i.2).1 (by exact_mod_cast hi)
      simp only [psiS_lt i.2 hi]
      exact ⟨τ, h1, h2.mono fun a h3 => h3.ne⟩
    · obtain ⟨b', hb⟩ := last_eq i.2 hi
      obtain ⟨τ, b₀, M, h1, -, h2⟩ := phaseOn_terminal (C.law (Real.cos (π*α)) b) hK.isLen b z C.e he _ hr hν hF h32 h12 hx rfl
        (ς := fun a => signJ α K (C.e.r * C.m a.1)) (fun a => signJ_sq _ _ _) (fun a => signJ_turn hK hK.pos _) b'
      simp only [hb, psiS_last]
      exact ⟨τ, h1, h2.mono fun a h3 => h3.ne⟩
  obtain ⟨τ, h1, h2⟩ := key
  filter_upwards [h2] with a h3 x hx'
  have h4 := kind_avail C.e a.1 (C.r a.1 a.2) (hF a.1 a.2) hK ((kinds hK.pos hK.le_half hK.isLen.eq_len).symm i).2 (hx x hx')
  rw [kinds_symm] at h4
  refine ⟨h4.1, h4.2 (h3 x ⟨?_, ?_⟩)⟩
  · rw [Complex.ofReal_re]
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  · simpa using h1

theorem roots_rationalC : RootsTo (C.law (Real.cos (π*α)) b) (fun L => C.e.r * L) (fun L i k => posP (C.r L i k))
    (strP volume (fun i : Sp (K:ℕ∞) => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) (rhoS K α b z)) := by
  obtain ⟨he, hr, hν, hF, -⟩ := data_planeC hK.pos hK.le_half hν0 hν1 hz C
  obtain ⟨h32, ⟨Is, hIs, h523⟩, -⟩ := data_rationalC hK hs hα hsK hν0 hν1 hz C
  exact roots_plane _ C.e (Dn_of_competitor hK.isLen (eqComp hK.isLen b z)) (Inv.thmA_rational_of_est _ hK
    (field_planeC hK.pos hK.le_half hz) C.e he _ hr hν hF (fun j h1 h2 => h32 j h1 (by exact_mod_cast h2)) hIs h523).2.2.2

theorem piece_rationalC {x₁ x₂ : ℝ} (h12 : x₁ < x₂) (hx : Icc x₁ x₂ ⊆ halfR C.e \ {0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ y₁ y₂ : ℝ, y₁ < y₂ → Icc y₁ y₂ ⊆ Ioo x₁ x₂ → ∀ T : Finset (Sp (K:ℕ∞)), (∀ i ∈ T, 1 ≤ i.1.len α) →
      ∀ δ : ℝ, 0 < δ → Tendsto (fun L => C.law (Real.cos (π*α)) b L {i | ¬ ∃ S, OnPiece volume
          (fun i : Sp (K:ℕ∞) => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) (rhoS K α b z) T (Ioo y₁ y₂) (C.e.r * L)
          (fun k => posP (C.r L i k)) (Real.exp (-c * L)) δ S ∧
        (∀ s, S.c s ≠ 0 ∧ S.c s ∈ AvP (kinds hK.pos hK.le_half hK.isLen.eq_len) C.e L (C.list L i) (S.t s)) ∧ Sep S})
          atTop (𝓝 0) := by
  obtain ⟨he, hr, hν, hF, -⟩ := data_planeC hK.pos hK.le_half hν0 hν1 hz C
  obtain ⟨h32, ⟨Is, hIs, h523⟩, h63⟩ := data_rationalC hK hs hα hsK hν0 hν1 hz C
  obtain ⟨c', h1, h2⟩ := piece_rational_exp (C.law (Real.cos (π*α)) b) hK (field_planeC hK.pos hK.le_half hz) C.e he _ hr hν hF
    (fun j h1 h2 => h32 j h1 (by exact_mod_cast h2)) hIs h523 (ς := fun L _ => signJ α K (C.e.r * C.m L))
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

/-- The available positions of the types of the j-th row have the density T_j, those of both types of the last row included. -/
theorem dens_rationalC (i : Sp (K:ℕ∞)) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    NumLim (C.law (Real.cos (π*α)) b) (fun L => C.e.r * L)
      (fun L s => {x ∈ Icc x₁ x₂ | x ∈ AvP (kinds hK.pos hK.le_half hK.isLen.eq_len) C.e L (C.list L s) i})
      (∫ x in Icc x₁ x₂, TE α b z i.1.idx x) := by
  obtain ⟨he, hr, hν, hF, -⟩ := data_planeC hK.pos hK.le_half hν0 hν1 hz C
  obtain ⟨h32, -, -⟩ := data_rationalC hK hs hα hsK hν0 hν1 hz C
  have h1 : NumLim (C.law (Real.cos (π*α)) b) (fun L => C.e.r * L) (fun L s => {x ∈ Icc x₁ x₂ | Pos
      (psiS (C.e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (signJ α K (C.e.r * C.m L)) (rowsP C L s) α K i.1) x})
      (∫ x in Icc x₁ x₂, TE α b z i.1.idx x) := by
    by_cases hi : i.1.idx < K
    · simp only [psiS_lt i.2 hi]
      exact avail_ordinary (C.law (Real.cos (π*α)) b) hK.isLen b z C.e he _ hr hν hF h32 hx (Species.idx_mem i.2).1
        (by exact_mod_cast hi)
    · obtain ⟨b', hb⟩ := last_eq i.2 hi
      simp only [hb, psiS_last, last_idx]
      exact avail_terminal (C.law (Real.cos (π*α)) b) hK.isLen b z C.e he _ hr hν hF h32 hx rfl
        (ς := fun a => signJ α K (C.e.r * C.m a.1)) (fun a => signJ_sq _ _ _) (fun a => signJ_turn hK hK.pos _) b'
  refine numLim_pos ?_ h1
  exact avail_rationalC hK hs hα hsK hν0 hν1 hz C h12 hx i

end Rational

/-- **Theorem 6.1 for the finite chains with the anisotropies ±cos πα, α = p/s ∈ (0,1/2], p and s coprime** (13b_precision.tex,
l. 5-15), for the joint eigenbases and the roots of the prescription 02_spectrum.tex, l. 197-211.  The types are the recorded
triples of Definition 1.1.  The last two of them have the same total density, and one position can be the centre of a string of
each of these two types. -/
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
    (fun C hC => by rw [← hC]; exact roots_rationalC hK hs hm hsK hν0 hν1 hz C)
    (fun x₁ x₂ h12 hx C hC => by
      rw [hG C hC] at hx
      rw [← hC]; exact piece_rationalC hK hs hm hsK hν0 hν1 hz C h12 hx)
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

#print axioms data_rationalC
#print axioms theorem_6_rational
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
