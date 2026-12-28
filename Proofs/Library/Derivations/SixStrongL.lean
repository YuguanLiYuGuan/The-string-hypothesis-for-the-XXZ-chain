import AFOSixPlaneRows
import AFOSixBalance
import Bridge.SixPieceL

/-! Section 6.3. Adapted from Bridge.SixPieceL. Both the common contour
and the mass of roots are taken from the same input weak limit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology Real ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
open Asg Raw Trunc Axis Lim Plane
open Har (Rect Rect_mono PsiT)
open Inv (CRect HolExt UnitTwist SecEst dimR)
open Ang (reflCyl)
open XXZ.Step70.Angles

section Last
variable {α : ℝ} {J : ℕ} {h : ℕ → ℂ → ℂ} {ς : ℂ} {F : ℕ → ℕ → ℂ → ℂ} {n : ℕ} {r : Fin n → ℂ ⊕ Bool}

/-- Counts of the two terminal types from the explicit integer balance.
The conversion to root indices follows Bridge.SixLast.counts_last. -/
theorem counts_balance (hJ : Complete α J) (b : Bool) {V : Set ℂ} (G : Good h (Qplane r) F (π*α) V) {D : Set ℂ} (hD : IsCompact D)
    (hDV : ∀ z ∈ D, z + (lastTy α J b).1 ∈ V) (hre : ∀ z ∈ D, z.re ≠ 0) (hw : ∀ u ∈ D, ∀ u' ∈ D, |u.im - u'.im| < 2 * π)
    {ε η : ℝ} (hε : 0 ≤ ε) (h2 : ((((row α J).u + (row α J).v : ℕ) : ℝ) + 1) * ε < 1) (hη : η < 1) (hς : ς ≠ 0)
    (hQ : ∀ w, Qplane r (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) = ς * Qplane r w)
    (hl : ∀ z ∈ frontier D, LocalT h (Qplane r) F (π*α) ς (lastTy α J b).2.1 (lastTy α J b).2.2 ε η (z + (lastTy α J b).1))
    (hP : AnalyticOnNhd ℂ (psiL ς F α J b) D) (hP0 : ∀ z ∈ D, psiL ς F α J b z ≠ 0)
    (h63 : Div63 (Qplane r) F (π*α) ((row α J).u + (row α J).v)) :
    Counts α (J:ℕ∞) r D (lastSp J b) (psiL ς F α J b) := by
  have hs : (lastTy α J b).2.1 + (lastTy α J b).2.2 = (row α J).u + (row α J).v := by
    cases b
    · rfl
    · exact Nat.add_comm _ _
  have hu : 1 ≤ (lastTy α J b).2.1 ∧ 1 ≤ (lastTy α J b).2.2 := by
    cases b
    · exact ⟨u_pos α J hJ.one_le, v_pos α J⟩
    · exact ⟨v_pos α J, u_pos α J hJ.one_le⟩
  rw [← hs] at h2 hQ h63
  have hne := fun z hz => frontier_ne hu.1 hς hQ hη (hl z hz)
  obtain ⟨c4, -, -, c6⟩ := AF.last_balance G hD hDV hu.1 hu.2 hε h2 hς hQ hl hP
    (fun z hz => hP0 z (hD.isClosed.frontier_subset hz)) (h63 D _ hD
      (fun z hz => by rw [Complex.add_re, last_re, add_zero]; exact hre z hz) (fun z hz => (hne z hz).1) fun z hz => (hne z hz).2)
  have a7 : ∀ k ≤ (lastTy α J b).2.1, cntQ (Qplane r) (π*α) (lastTy α J b).1 D k =
      (overP r D (angle α (lastSp J b) k)).ncard := fun k hk => by
    have e1 := (last_vertex hJ b k).2
    rw [Complex.add_im, show (sh (π*α) k).im = (2*(k:ℝ) - 1) * (π*α) by simp [sh]] at e1
    rw [cntQ_plane hD (last_re α J b) hw r k fun z hz => (hl z hz).1.1 k (by omega), overP_congr e1]
  have hi : ¬ (((lastSp J b).idx : ℕ) : ℕ∞) < J := by rw [last_idx]; exact lt_irrefl _
  refine ⟨fun k hk => ?_, fun h3 => absurd h3 hi, ?_⟩
  · rw [last_len] at hk ⊢
    obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
    have := c4 k k1 k2
    rwa [a7 _ le_rfl, a7 k k2] at this
  · rw [ite_eq_right hi, Nat.sub_zero, last_len, ← a7 _ le_rfl]
    exact c6
end Last

#print axioms AF.counts_balance

section Rational
variable {α : ℝ} {J : ℕ} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)]
  (P : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (P L)] {n : ∀ L, Ω L → ℕ} {h : ℕ → ℝ} {x₁ x₂ : ℝ}
  (hJ : Complete α J) {b z ν : ℝ} (hz : z ≤ 0)
  (e : Ends) (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
  {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → j ≤ J → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
    (fDf α (fun i => (hole α b z i).fn) j) (d j))
    (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (e.r * L) (cylP ∘ r L ω)) - ∫ y, f (zeta y) ∂((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0))
  {ς : ∀ L, Ω L → ℂ} (hς : ∀ L ω, ς L ω * ς L ω = 1)
  (hQ : ∀ L ω w, Qplane (r L ω) (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) = ς L ω * Qplane (r L ω) w)
  (h63 : ∀ L ω, Div63 (Qplane (r L ω)) (F L ω) (π*α) ((row α J).u + (row α J).v))
  (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0))
include hJ hz he hr hν hF h32 hμ hς hQ h63 hh hh'


theorem data_rational (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    ∃ (ε₀ τ b₀ M γ : ℝ) (k k' : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (p' : ∀ a, Fin (k' a) → ℂ), 0 < ε₀ ∧ 0 < γ ∧ τ < π ∧
      (∀ x ∈ Icc (x₁ - τ) (x₂ + τ), x ≠ 0) ∧
      DataP α P r x₁ x₂ h e.r (typesS J hJ.one_le) (fun a => Sum.elim (p₀ a) (p' a)) (fun a ε η w =>
          (∀ j ∈ Ico 1 J, LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2)
            (π*α) (row α j).u (row α j).v ε η (w + rowTau α j)) ∧
          ∀ b, LocalT (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α)
            (ς a.1 a.2) (lastTy α J b).2.1 (lastTy α J b).2.2 ε η (w + (lastTy α J b).1))
        (fun i a => psiS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (ς a.1 a.2) (F a.1 a.2) α J i.1)
        (fun i => i.1.sg α) ε₀ ε₀ γ τ b₀ M ∧
      ∀ᶠ a : Σ L, Ω L in likely P, ∃ F', Listed id (fun y : ℝ => (y : Circ)) (fun j => posP (r a.1 a.2 j))
        (fun v : arcShifts (π*α) (rowsJ α J) => (((v:ℂ).im : ℝ) : Circ)) (typesS J hJ.one_le)
        (fun i => psiS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (ς a.1 a.2) (F a.1 a.2) α J i.1)
        (CRect x₁ x₂ 0 τ) (Sum.elim (p₀ a) (p' a)) F' := by
  have hπ := Real.pi_pos
  have hL := hJ.isLen
  have : Nonempty (Sp (J:ℕ∞)) := ⟨⟨.U 1, le_rfl, Nat.cast_le.2 hJ.one_le⟩⟩
  obtain ⟨τ₁, ς', k', p', γ, hτ₁, hγ, k0, k3, hcon⟩ :=
    Trunc.AF.local_rational_unif (b := b) P hJ hz e he r hr hν hF h32
      (fun f ε hε => by rw [Ang.cylE_eq hL]; exact hμ f hε) h12 hx
  obtain ⟨k,p₀,-,k2,k4⟩ := hcon h hh hh'
  obtain rfl : ς' = fun a => ς a.1 a.2 := funext fun a => omega_unique (k0 a).2 (hQ a.1 a.2)
  have hς0 : ∀ L ω, ς L ω ≠ 0 := fun L ω h0 => by have := hς L ω; rw [h0, zero_mul] at this; exact zero_ne_one this
  obtain ⟨τ₀, s0, s1, s2⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx (lt_min hτ₁ hπ)
  have s3 : τ₀ < π := s1.trans_le (min_le_right _ _)
  have s4 : τ₀ < τ₁ := s1.trans_le (min_le_left _ _)
  have sub : CRect x₁ x₂ 0 τ₀ ⊆ CRect x₁ x₂ 0 τ₁ := fun z hz => by
    obtain ⟨h2, h3⟩ := mem_CRect_iff.1 hz
    exact mem_CRect_iff.2 ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith⟩
  set B := ∑ j ∈ Finset.range (J+1), ((row α j).u + 2 * (row α j).v) with hB
  have hBj : ∀ j ≤ J, (row α j).u + 2 * (row α j).v ≤ B := fun j hj =>
    Finset.single_le_sum (f := fun j => (row α j).u + 2 * (row α j).v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hB0 : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hε1 : 1 / ((B:ℝ) + 4) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h32' : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j) := fun j h1 h2 => h32 j h1 (by exact_mod_cast h2)
  have hsg : ∀ {i : Species}, i.mem (J:ℕ∞) → i.idx < J → i.sg α = (row α i.idx).σ := fun {i} hi h1 => by
    cases i with
    | U j => rfl
    | V j => exact absurd (show j = J by exact_mod_cast hi.2) (ne_of_lt h1)
  refine (data_plane hL (T := typesS J hJ.one_le) (q := e.r) hh hh' (σ := fun i => i.1.sg α)
    (Ψ := fun i a => psiS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (ς a.1 a.2) (F a.1 a.2) α J i.1)
    (fun i _ => ?_) s0 hγ (contours_sub k4 sub) (fun a ε z h0 h1 hz H H' i _ => ?_)
    (ε₀ := 1 / ((B:ℝ) + 4)) (η₀ := 1 / ((B:ℝ) + 4)) (fun a ε h0 h1 D hDc hDs hDf i _ hP hP0 => ?_)
    (fun a u hu i _ k hk j hj => ?_)).elim fun τ ⟨b₀, M, m1, m2⟩ => ⟨1 / ((B:ℝ) + 4), τ, b₀, M, γ, k, k', p₀, p',
      by positivity, hγ, by linarith, fun x hx' => s2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩, m2,
      m2.listed (by linarith) (fun σ hσ => arcShifts_re (fun q hq => ?_) hσ) k2 (k3.2.2.mono fun a ha u hu => ?_)⟩
  · by_cases hi : i.1.idx < J
    · simp only [psiS_lt i.2 hi, hsg i.2 hi]
      exact phaseOn_ordinary P hL b z e he r hr hν hF h32' h12 hx (Species.idx_mem i.2).1 (by exact_mod_cast hi)
    · obtain ⟨b', hb⟩ := last_eq i.2 hi
      simp only [hb, psiS_last]
      rw [show (lastSp J b').sg α = lastSg α J b' by cases b' <;> rfl]
      exact phaseOn_terminal P hL b z e he r hr hν hF h32' h12 hx rfl (fun a => hς a.1 a.2) (fun a => hQ a.1 a.2) b'
  · have hz0 : z.re ≠ 0 := s2 (mem_CRect_iff.1 hz).1
    by_cases hi : i.1.idx < J
    · simp only [psiS_lt i.2 hi]
      exact refl_row e he a.1 (hr a.1 a.2) h0 h1 hz0 (H.1 _ ⟨(Species.idx_mem i.2).1, hi⟩) (H'.1 _ ⟨(Species.idx_mem i.2).1, hi⟩)
    · obtain ⟨b', hb⟩ := last_eq i.2 hi
      simp only [hb, psiS_last]
      exact refl_last hJ b' e he a.1 (hr a.1 a.2) h0 h1 hz0 (H.2 b') (H'.2 b')
  · by_cases hi : i.1.idx < J
    · simp only [psiS_lt i.2 hi] at hP ⊢
      exact counts_row i.2 (by exact_mod_cast hi) e (hF a.1 a.2) (hBj _ hi.le) s2 s3 h0 h1 hDc hDs
        (fun z hz => (hDf z hz).1 _ ⟨(Species.idx_mem i.2).1, hi⟩) hP
    · obtain ⟨b', hb⟩ := last_eq i.2 hi
      simp only [hb, psiS_last] at hP hP0 ⊢
      have hre : ∀ z ∈ D, z.re ≠ 0 := fun z hz => s2 (mem_CRect_iff.1 (hDs hz)).1
      refine AF.counts_balance hJ b' (Good.of_holExt e Complex.differentiable_sinh Complex.differentiable_cosh (Har.sinh_eta _)
        isClosed_singleton (fun w hw => Har.reg_plane hw) (Qplane_diff _) (Inv.Qplane_zeros _) (hF a.1 a.2)) hDc
        (fun z hz => ?_) hre (fun u hu u' hu' => ?_) h0 ?_ hε1 (hς0 _ _) (hQ a.1 a.2) (fun z hz => (hDf z hz).2 b') hP hP0
        (h63 a.1 a.2)
      · change (z + (lastTy α J b').1).re ≠ 0
        rw [Complex.add_re, last_re, add_zero]
        exact hre z hz
      · have a1 := (mem_CRect_iff.1 (hDs hu)).2
        have a2 := (mem_CRect_iff.1 (hDs hu')).2
        linarith [abs_sub u.im u'.im]
      · have h3 : (((row α J).u + (row α J).v : ℕ) : ℝ) ≤ B := by
          exact_mod_cast (show (row α J).u + (row α J).v ≤ _ by omega).trans (hBj J le_rfl)
        calc ((((row α J).u + (row α J).v : ℕ) : ℝ) + 1) * ε ≤ (B + 1) * (1 / ((B:ℝ) + 4)) := by gcongr
          _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  · by_cases hi : i.1.idx < J
    · have e1 := ordinary_eq i.2 (by exact_mod_cast hi : (i.1.idx : ℕ∞) < J)
      have e2 : i.1.len α = (row α i.1.idx).u := by rw [e1]; rfl
      have hv := v_pos α i.1.idx
      have hk1 : k ≤ (row α i.1.idx).u + 1 := by omega
      obtain ⟨v1, v2⟩ := row_vertex α i.1.idx k
      obtain ⟨l, hl⟩ := point_plane (k2 a) ((mem_CRect_iff.1 hu).2.trans_lt s3)
        (mem_arcs (q := (rowTau α i.1.idx, 0, (row α i.1.idx).u + 2 * (row α i.1.idx).v))
          (mem_rowsJ.2 (.inl ⟨_, ⟨(Species.idx_mem i.2).1, hi⟩, by simp [rowArcs]⟩)) (Nat.zero_le _) (by simp only; omega))
        v1 (by rw [v2, ← e1]) hj
      exact ⟨.inl l, hl⟩
    · obtain ⟨b', hb⟩ := last_eq i.2 hi
      obtain ⟨v1, v2⟩ := last_vertex hJ b' k
      have hk1 : k ≤ (lastTy α J b').2.1 + 1 := by rw [← last_len, ← hb]; omega
      obtain ⟨l, hl⟩ := point_plane (k2 a) ((mem_CRect_iff.1 hu).2.trans_lt s3)
        (mem_arcs (q := ((lastTy α J b').1, 0, (lastTy α J b').2.1))
          (mem_rowsJ.2 (.inr (by cases b' <;> simp [lastArcs, lastTy]))) (Nat.zero_le _) (by simp only; omega))
        v1 (by rw [v2, ← hb]) hj
      exact ⟨.inl l, hl⟩
  · rcases mem_rowsJ.1 hq with ⟨j, -, hq⟩ | hq
    · simp only [rowArcs, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact rowTau_re α j
    · simp only [lastArcs, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact last_re α J false
      · exact last_re α J false
      · exact last_re α J true
      · exact last_re α J true
  · rw [ha u (CRect_sub (by linarith [m2.width]) hu), typesS, Finset.sum_map]
    refine (Finset.sum_attach (typesJ J) fun x => analyticOrderAt (fun z =>
      1 + psiJ (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (ς a.1 a.2) (F a.1 a.2) α J x z) u).symm.trans ?_
    exact Finset.sum_congr rfl fun x _ => by rw [psiS_spJ]


theorem piece_rational (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (T : Finset (Sp (J:ℕ∞))) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => P L {ω | ¬ ∃ S : Strings (fun i : Sp (J:ℕ∞) => i.1.len α) ℝ (n L ω),
      OnPiece volume (fun i : Sp (J:ℕ∞) => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
        (fun i => spd (rhoE J α b z) (tauE J α b z) i.1) T (Ioo x₁ x₂) (e.r * L) (fun i => posP (r L ω i)) (Real.exp (-h L)) δ S ∧
      (∀ s, Pos (psiS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (ς L ω) (F L ω) α J (S.t s).1) (S.c s)) ∧
        Sep S}) atTop (𝓝 0) := by
  have hL := hJ.isLen
  have hD := Dn_of_competitor hL (eqComp hL b z)
  obtain ⟨ε₀, τ, b₀, M, γ, k, k', p₀, p', m1, hγ, -, -, m5, -⟩ :=
    AF.data_rational (b := b) P hJ hz e he r hr hν hF h32 hμ hς hQ h63 hh hh' h12 hx
  exact piece_plane hL e.r_pos (roots_plane P e hD hμ) hD
    h12 hh (fun i => Species.sg_sq i.1) m1 m1 hγ (m5.sub fun i _ => mem_typesS _ i) hδ


theorem strong_rational :
    ∃ S : ∀ L ω, Strings (fun i : Sp (J:ℕ∞) => i.1.len α) ℝ (n L ω),
      Strong P e.r volume (fun i : Sp (J:ℕ∞) => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
        (fun i => spd (rhoE J α b z) (tauE J α b z) i.1) (halfR e) (fun L ω i => posP (r L ω i))
        (fun L ω i => Pos (psiS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (ς L ω) (F L ω) α J i.1)) h S := by
  have hL := hJ.isLen
  have hD := Dn_of_competitor hL (eqComp hL b z)
  exact strong_line e e.r_pos (roots_plane P e hD hμ) hD hh
    fun x₁ x₂ h12 hx T _ δ hδ => AF.piece_rational (b := b) P hJ hz e he r hr hν hF h32 hμ hς hQ h63 hh hh' h12.le
      (fun x hx' => (hx hx').2) T hδ

/-! ### The second part -/

omit hh hh'


theorem piece_rational_exp (h12 : x₁ < x₂) (hx : Icc x₁ x₂ ⊆ halfR e \ {0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ y₁ y₂ : ℝ, y₁ < y₂ → Icc y₁ y₂ ⊆ Ioo x₁ x₂ →
      ∀ T : Finset (Sp (J:ℕ∞)), (∀ i ∈ T, 1 ≤ i.1.len α) → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun L => P L {ω | ¬ ∃ S : Strings (fun i : Sp (J:ℕ∞) => i.1.len α) ℝ (n L ω),
        OnPiece volume (fun i : Sp (J:ℕ∞) => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
          (fun i => spd (rhoE J α b z) (tauE J α b z) i.1) T (Ioo y₁ y₂) (e.r * L) (fun i => posP (r L ω i))
          (Real.exp (-c * L)) δ S ∧
        (∀ s, Pos (psiS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (ς L ω) (F L ω) α J (S.t s).1) (S.c s)) ∧
          Sep S}) atTop (𝓝 0) := by
  have hL := hJ.isLen
  have hD := Dn_of_competitor hL (eqComp hL b z)
  obtain ⟨s1, s2⟩ := sqrt_scale
  have s3 : Tendsto (fun L : ℕ => (L:ℝ) * Real.exp (-√(L:ℝ))) atTop (𝓝 0) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp s1).congr fun L => by
      change √(L:ℝ) ^ 2 * _ = _
      rw [Real.sq_sqrt (Nat.cast_nonneg L)]
  obtain ⟨ε₀, τ, b₀, M, γ, k, k', p₀, p', m1, hγ, -, -, m5, m6⟩ :=
    AF.data_rational (b := b) P hJ hz e he r hr hν hF h32 hμ hς hQ h63 s1 s2 h12.le fun x hx' => (hx hx').2
  obtain ⟨c, hc, H⟩ := exp_of_contours coord_plane e.r_pos
    (roots_plane P e hD hμ) hD (T := typesS J hJ.one_le)
    (E := fun i => afterP α J i.1)
    (fun i => ⟨fun _ => (Species.data hL i.1 (Species.idx_mem i.2)).len_pos, fun _ => mem_typesS _ i⟩)
    (fun i _ i' => by convert mult_after hL i i' using 2) (injOn_id _) s3 m5.width hγ m5.con (fun i => Species.sg_sq i.1)
    m5.low m5.phase (m5.modulus.mono fun a ha i hi x hx => ha i hi x (Ioo_subset_Icc_self hx)) m1 m1
    (m5.loc.mono fun a ha ε h0 h1 D hDc hDs hDf => ha ε h0 h1 D hDc hDs hDf _ subset_rfl) (Eventually.of_forall m5.pts) m6
  refine ⟨c, hc, fun y₁ y₂ hy hy' T _ δ hδ => ?_⟩
  have h1 := hy' (left_mem_Icc.2 hy.le)
  have h2 := hy' (right_mem_Icc.2 hy.le)
  have h3 := H y₁ y₂ h1.1.le hy.le h2.2.le (by rw [image_id, frontier_Ioo hy]; exact (toFinite _).measure_zero _) δ hδ
  rw [image_id] at h3
  refine piece_sub (T := typesS J hJ.one_le) (Φ := fun L ω (i : Sp (J:ℕ∞)) =>
    Pos (psiS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (ς L ω) (F L ω) α J i.1)) (fun i _ => mem_typesS _ i)
    (tendsto_sub h3 (Eventually.of_forall fun L ω hω h4 => hω ?_))
  obtain ⟨S, g1, g2, g3⟩ := h4
  refine ⟨S, g1, fun s => ?_, g3⟩
  obtain ⟨x, -, g4, g5⟩ := g2 s
  rw [g4]
  exact g5


theorem exp_rational :
    ∃ c : Set ℝ → ℝ, (∀ K, 0 < c K) ∧ ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S : ∀ L ω, Strings (fun i : Sp (J:ℕ∞) => i.1.len α) ℝ (n L ω),
        Strong P e.r volume (fun i : Sp (J:ℕ∞) => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
          (fun i => spd (rhoE J α b z) (tauE J α b z) i.1) (halfR e) (fun L ω i => posP (r L ω i))
          (fun L ω i => Pos (psiS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (ς L ω) (F L ω) α J i.1)) h S ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ halfR e \ {0} → Tendsto (fun L => P L {ω | ¬ ∀ i, (S L ω).NearOn
          (fun i k => ((angle α i.1 k : ℝ) : Circ)) (fun i => posP (r L ω i)) i K (Real.exp (-c K * L))}) atTop (𝓝 0) := by
  have hL := hJ.isLen
  have hD := Dn_of_competitor hL (eqComp hL b z)
  exact exp_line_uniform e e.r_pos (roots_plane P e hD hμ) hD
    fun x₁ x₂ h12 hx => AF.piece_rational_exp (b := b) P hJ hz e he r hr hν hF h32 hμ hς hQ h63 h12 hx
end Rational

#print axioms AF.data_rational
#print axioms AF.piece_rational
#print axioms AF.strong_rational
#print axioms AF.piece_rational_exp
#print axioms AF.exp_rational


end XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
