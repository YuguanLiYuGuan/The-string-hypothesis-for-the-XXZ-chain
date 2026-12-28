import Bridge.SixPieceP
import Bridge.SixDiv

/-!
The last row of a finite table, 13b_precision.tex:190-203, 282-292, 312-327: Δ = cos πα, 0 < α ≤ 1/2 rational, α = p/s.

The table of α has J rows, and the last row has two types U_J and V_J, whose lengths u and v satisfy u + v = s.  The function Q
changes by the sign ς = ω_* under the shift by 2πα s, and Ψ_U = ςF_{0,u}/F_{u,s}; for V_J the arc starts at the edge u.

* `Div63`: (6.3), Q at the vertex 0 has over every compact set at most as many zeros as F_{0,s}.  `div63_prescribed` proves it
  for the prescribed bases and Baxter polynomials of 02_spectrum.tex:198-210.
* `refl_last`: the values at z and conj z of the functions Ψ of the last row.
* `counts_last`: the conclusions of Lemma B.1 for a type of the last row, from (6.3).
* `psiS`, `typesS`: the functions Ψ of all types of the table, and the finite set of all types.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology Real ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc Axis Lim Plane
open Har (Rect Rect_mono PsiT)
open Inv (CRect HolExt UnitTwist SecEst dimR)
open Ang (reflCyl)
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Prescribed Frame Values Coeff)
open XXZ.Step70.Angles

/-! ### (6.3) -/

/-- **(6.3)** (13b_precision.tex:190-203): for every compact set K and every shift a with Re(z+a) ≠ 0 on K, if Q at the vertices
0, …, s+1 and F_{0,s} have no zeros on ∂K, then Q at the vertex 0 has at most as many zeros in K as F_{0,s}, with
multiplicities. -/
def Div63 (Q : ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (t : ℝ) (s : ℕ) : Prop :=
  ∀ (K : Set ℂ) (a : ℂ), IsCompact K → (∀ z ∈ K, (z + a).re ≠ 0) → (∀ z ∈ frontier K, ∀ l ≤ s+1, Q (z + a + sh t l) ≠ 0) →
    (∀ z ∈ frontier K, F 0 s (z + a) ≠ 0) →
      Rouche.count (fun z => Q (z + a + sh t 0)) K ≤ Rouche.count (fun z => F 0 s (z + a)) K

/-- (6.3) for the prescribed bases and Baxter polynomials (`count_div`). -/
theorem div63_prescribed {M L s p : ℕ} {per : Bool} {t b d : ℝ} {V : Frame L M} {τ : Values L M} {q : Coeff L M}
    (h : Prescribed per L M p s t b d V τ q) (i : XXZ.Sector L M) (hs : 1 < s) (hp : p.Coprime s) (ht : (s:ℝ) * t = p * π)
    {n : ℕ} {r : Fin n → ℂ ⊕ Bool} {C : ℂ} (hC : C ≠ 0)
    (hr : ∀ w, Bax.poly Complex.sinh Complex.cosh (q i) (Bridge.ends per b d) w = C * Qplane r w) :
    Div63 (Qplane r) (Inv.fusedT (Bridge.ends per b d) Complex.sinh Complex.cosh t L (τ i)) t s :=
  fun _ _ hK ha h1 h2 => count_div h i hs hp ht hC hr hK ha h1 h2

/-! ### The types of the last row -/

/-- The types U_J and V_J of the last row. -/
def lastSp (J : ℕ) : Bool → Species
  | false => .U J
  | true => .V J

/-- The functions Ψ of the types of a table with J rows: `psiP` for the rows j < J, `psiL` for the types of the last row. -/
def psiS (h : ℕ → ℂ → ℂ) (ς : ℂ) (F : ℕ → ℕ → ℂ → ℂ) (α : ℝ) (J : ℕ) : Species → ℂ → ℂ
  | .U j => if j < J then psiP h F α j else psiL ς F α J false
  | .V _ => psiL ς F α J true

section Last
variable {α : ℝ} {J : ℕ} {h : ℕ → ℂ → ℂ} {ς : ℂ} {F : ℕ → ℕ → ℂ → ℂ} {n : ℕ} {r : Fin n → ℂ ⊕ Bool}

theorem last_eq {i : Species} (hi : i.mem (J:ℕ∞)) (h : ¬ i.idx < J) : ∃ b, i = lastSp J b := by
  cases i with
  | U j =>
    have h1 : j ≤ J := by exact_mod_cast hi.2
    exact ⟨false, by rw [show j = J from le_antisymm h1 (not_lt.1 h)]; rfl⟩
  | V j =>
    have h1 : j = J := by exact_mod_cast hi.2
    exact ⟨true, by rw [h1]; rfl⟩

theorem last_mem (h1 : 1 ≤ J) (b : Bool) : (lastSp J b).mem (J:ℕ∞) := by
  cases b
  · exact ⟨h1, le_rfl⟩
  · exact ⟨h1, rfl⟩

theorem last_idx (b : Bool) : (lastSp J b).idx = J := by cases b <;> rfl

theorem last_len (b : Bool) : (lastSp J b).len α = (lastTy α J b).2.1 := by cases b <;> rfl

theorem psiS_lt {i : Species} (hi : i.mem (J:ℕ∞)) (h1 : i.idx < J) : psiS h ς F α J i = psiP h F α i.idx := by
  cases i with
  | U j => exact ite_eq_left h1
  | V j => exact absurd (show j = J by exact_mod_cast hi.2) (ne_of_lt h1)

theorem psiS_last (b : Bool) : psiS h ς F α J (lastSp J b) = psiL ς F α J b := by
  cases b
  · exact ite_eq_right (lt_irrefl J)
  · rfl

theorem circ_congr {x y : ℝ} (m : ℤ) (h : x = y + 2 * π * m) : (x : Circ) = y := by
  have h1 : ((2 * π * m : ℝ) : Circ) = 0 := (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨m, by rw [zsmul_eq_mul]; ring⟩
  rw [h, AddCircle.coe_add, h1, add_zero]

/-- The roots over D depend on the height modulo 2π only. -/
theorem overP_congr {D : Set ℂ} {x y : ℝ} (h : (x : Circ) = y) : overP r D x = overP r D y := by
  have e : ∀ x : ℝ, overP r D x = rootsOver id (fun y : ℝ => (y : Circ)) (fun j => posP (r j)) D (x : Circ) := fun x => rfl
  rw [e, e, h]

/-- The edge 0 of the arc of V_J is the reflected edge u of the arc of U_J. -/
theorem lastTauV_im (α : ℝ) (J : ℕ) : ∃ m : ℤ, (lastTauV α J).im = tU α J + 2 * π * m := by
  obtain ⟨m, hm⟩ := reflect_u α J 0
  refine ⟨m, ?_⟩
  simp only [lastTauV, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  push_cast at hm ⊢
  linear_combination hm

/-- The vertex k of a type of the last row. -/
theorem last_vertex (hJ : Complete α J) (b : Bool) (k : ℕ) : ((lastTy α J b).1 + sh (π*α) k).re = 0 ∧
    ((((lastTy α J b).1 + sh (π*α) k).im : ℝ) : Circ) = ((angle α (lastSp J b) k : ℝ) : Circ) := by
  have hA : (row α J).A = (row α J).c := sub_eq_zero.1 hJ.d_last
  cases b
  · refine ⟨by simp [lastTy, lastTau, sh], congrArg _ ?_⟩
    simp only [lastTy, lastTau, sh, tU, angle, lastSp, Species.sg, Species.wid, Complex.add_im, Complex.im_ofReal_mul,
      Complex.I_im, mul_one]
  · refine ⟨by simp [lastTy, lastTauV, sh], ?_⟩
    obtain ⟨m, hm⟩ := lastTauV_im α J
    refine circ_congr (m+1) ?_
    change (lastTauV α J + sh (π*α) k).im = _
    rw [Complex.add_im, hm]
    simp only [sh, tU, angle, lastSp, Species.sg, Species.wid, Complex.im_ofReal_mul, Complex.I_im, mul_one, hA]
    push_cast; ring

theorem last_re (α : ℝ) (J : ℕ) (b : Bool) : (lastTy α J b).1.re = 0 := by
  cases b <;> simp [lastTy, lastTau, lastTauV]

/-- conj Ψ(conj z) Ψ(z) = 1 + O(ε) for a type of the last row. -/
theorem refl_last (hJ : Complete α J) (b : Bool) (e : Ends) (he : UnitTwist e) (L : ℕ)
    (hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, cylP (r (σ i)) = reflCyl (cylP (r i))) {ε η : ℝ} {z : ℂ}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hz : z.re ≠ 0)
    (H : LocalT (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) F (π*α) ς (lastTy α J b).2.1
      (lastTy α J b).2.2 ε η (z + (lastTy α J b).1))
    (H' : LocalT (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) F (π*α) ς (lastTy α J b).2.1
      (lastTy α J b).2.2 ε η (conj z + (lastTy α J b).1)) :
    ‖conj (psiL ς F α J b (conj z)) * psiL ς F α J b z - 1‖ ≤ 3 * ε := by
  have hA : (row α J).A = (row α J).c := sub_eq_zero.1 hJ.d_last
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (lastTy α J b).1.im = m * π - ((lastTy α J b).2.1 : ℕ) * (π*α) := by
    obtain ⟨⟨m1, h1⟩, ⟨m2, h2⟩, -⟩ := phases_int α J
    cases b
    · refine ⟨-m1, ?_⟩
      unfold phU at h1
      simp only [lastTy, lastTau, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      push_cast; linear_combination -h1
    · obtain ⟨m, hm⟩ := lastTauV_im α J
      refine ⟨2 * (m+1) - m2, ?_⟩
      change (lastTauV α J).im = _ - ((row α J).v : ℕ) * (π*α)
      rw [hm]
      unfold phV at h2
      unfold tU
      push_cast
      rw [hA]
      linear_combination -h2
  refine refl_terminal (Inv.geo_plane (π*α) m hr) Complex.differentiable_sinh Complex.differentiable_cosh (Har.sinh_eta _)
    e he L ?_ (last_re α J b) hm h0 h1 hz H H'
  cases b
  · exact v_pos α J
  · exact u_pos α J hJ.one_le

/-- **Lemma B.1 for a type of the last row** (13b_precision.tex:282-292) on a compact set D whose frontier carries the premises
`Trunc.LocalT`, from (6.3). -/
theorem counts_last (hJ : Complete α J) (b : Bool) {V : Set ℂ} (G : Good h (Qplane r) F (π*α) V) {D : Set ℂ} (hD : IsCompact D)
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
  obtain ⟨-, -, -, c4, -, c6⟩ := last_counts G hD hDV hu.1 hu.2 hε h2 hς hQ hl hP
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

/-! ### All types of a finite table -/

/-- The type U_j, 1 ≤ j < J, or a type of the last row. -/
def spJ (J : ℕ) (h1 : 1 ≤ J) : {x // x ∈ typesJ J} ↪ Sp (J:ℕ∞) where
  toFun
    | ⟨.inl j, hj⟩ => ⟨.U j, (Finset.mem_Ico.1 (Finset.inl_mem_disjSum.1 hj)).1,
        Nat.cast_le.2 (Finset.mem_Ico.1 (Finset.inl_mem_disjSum.1 hj)).2.le⟩
    | ⟨.inr b, _⟩ => ⟨lastSp J b, last_mem h1 b⟩
  inj' := by
    rintro ⟨j | b, hj⟩ ⟨j' | b', hj'⟩ h
    · exact Subtype.ext (congrArg Sum.inl (Species.U.inj (congrArg Subtype.val h)))
    · have h2 : j = J := (congrArg (fun i : Sp (J:ℕ∞) => i.1.idx) h).trans (last_idx b')
      exact absurd h2 (Finset.mem_Ico.1 (Finset.inl_mem_disjSum.1 hj)).2.ne
    · have h2 : j' = J := (congrArg (fun i : Sp (J:ℕ∞) => i.1.idx) h).symm.trans (last_idx b)
      exact absurd h2 (Finset.mem_Ico.1 (Finset.inl_mem_disjSum.1 hj')).2.ne
    · have h2 : lastSp J b = lastSp J b' := congrArg Subtype.val h
      cases b <;> cases b' <;> first | rfl | exact absurd h2 (by simp [lastSp])

/-- All types of a table with J rows. -/
def typesS (J : ℕ) (h1 : 1 ≤ J) : Finset (Sp (J:ℕ∞)) := (typesJ J).attach.map (spJ J h1)

theorem mem_typesS {J : ℕ} (h1 : 1 ≤ J) (i : Sp (J:ℕ∞)) : i ∈ typesS J h1 := by
  refine Finset.mem_map.2 ?_
  by_cases h : i.1.idx < J
  · exact ⟨⟨.inl i.1.idx, Finset.inl_mem_disjSum.2 (Finset.mem_Ico.2 ⟨(Species.idx_mem i.2).1, h⟩)⟩, Finset.mem_attach _ _,
      Subtype.ext (ordinary_eq i.2 (by exact_mod_cast h)).symm⟩
  · obtain ⟨b, hb⟩ := last_eq i.2 h
    exact ⟨⟨.inr b, Finset.inr_mem_disjSum.2 (Finset.mem_univ b)⟩, Finset.mem_attach _ _, Subtype.ext hb.symm⟩

theorem psiS_spJ {J : ℕ} (h1 : 1 ≤ J) (h : ℕ → ℂ → ℂ) (ς : ℂ) (F : ℕ → ℕ → ℂ → ℂ) (α : ℝ) (x : {x // x ∈ typesJ J}) :
    psiS h ς F α J (spJ J h1 x).1 = psiJ h ς F α J x.1 := by
  obtain ⟨j | b, hx⟩ := x
  · exact ite_eq_left (Finset.mem_Ico.1 (Finset.inl_mem_disjSum.1 hx)).2
  · exact psiS_last b

/-- The sign ς of the shift by 2πα s is determined by the roots. -/
theorem omega_unique {n : ℕ} {r : Fin n → ℂ ⊕ Bool} {c ς ς' : ℂ} (h : ∀ w, Qplane r (w + c) = ς * Qplane r w)
    (h' : ∀ w, Qplane r (w + c) = ς' * Qplane r w) : ς = ς' := by
  obtain ⟨w, hw⟩ := ((Inv.Qplane_zeros r).dense_compl ℝ).nonempty
  exact mul_right_cancel₀ hw ((h w).symm.trans (h' w))

#print axioms div63_prescribed
#print axioms refl_last
#print axioms counts_last
#print axioms mem_typesS

end XXZ.AnnalsGibbs.TBA.Bridge.Six
