import AnnalsGibbs.ClaudeTBAMainE3

/-!
Statement file for Proposition 4.6 (08_easyplane.tex, l. 156-170), first part: the pressure P = (s_α * h_1)(0) - b e_* defined by
the solution of (4.22), and the statements on particle number, energy and entropy (4.31)-(4.34), (4.38) (l. 335-367 and
426-476), for 0 < α ≤ 1/2.  The formulas (4.28) are in `ClaudeTBAMainF2`, the limit of rational angles in `ClaudeTBAMainF3`.

The recorded types, their densities and the functionals are defined in `ClaudeTBAMainE3`.  That P is the physical pressure
lim L⁻¹ log Z_L is a statement on the finite chain and is not asserted here.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Classical

namespace XXZ.AnnalsGibbs.TBA.Main
open Plane

/-! ### Statements -/

section Statements
variable {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2)

/-- **(4.23), the holes** (08_easyplane.tex, l. 67-77): H = qT is H_j = T_j - ρ_j in an ordinary row and H_J = T_J - ρ_+ + ρ_-
in the last row, ρ_j = T_jϑ_j. -/
theorem holes_equil {b z : ℝ} {l T H : ℕ → ℝ → ℝ} (hS : Equil α b z l T H) {j : ℕ} (hj : 1 ≤ j) (hr : Reached α j) :
    H j = holeP α T (rhoP α z l T) j := by
  funext x
  rw [(hS.eq j hj hr x).2.2]
  unfold holeP qP₀ rhoP totP fillP
  rw [ite_eq_left hr, ite_eq_left hr]
  by_cases h1 : (pair α j).B < (pair α j).A
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]
    have : 1 + Real.exp (l j x) ≠ 0 := by positivity
    field_simp; ring
  · have h2 : ¬ Reached α (j+1) := fun h3 => h1 (h3 j hj (Nat.lt_succ_self j))
    rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, Nat.add_sub_cancel]
    ring

include h0 h

/-- **Particle number and energy, (4.31)-(4.33), (4.38)** (08_easyplane.tex, l. 336-361 and 426-430).  For every competitor T, ρ
the sums over the recorded types converge absolutely, and with H_j as in `holeP`:
(4.31) 1 - 2Σ_{i≤t} u_i∫ρ_i = u_{t+1}∫H_t - σ_{t+1}σ_t u_t∫H_{t+1} for every ordinary row t;
(4.32) 1 - 2ν' = (u_J+v_J)∫(T_J - ρ_+ - ρ_-) in the last row J;
(4.33) e' = e_* - 4π sin(πα)(s_α * H_1)(0);
(4.38) 0 ≤ v_t∫H_t + u_t∫H_{t+1} = 1 - 2Σ_{i≤t} u_i∫ρ_i ≤ 1 at the interchanges t, d_t < c_t, of an irrational angle. -/
theorem particle_number_energy {T ρ : ℕ → ℝ → ℝ} (C : CompetesP α T ρ) :
    Summable (fun j : {j // Listed α j} => (entry α j).u * ∫ x, ρ j x) ∧
    Summable (fun j : {j // Listed α j} => (entry α j).σ * ∫ x, KK₀ (entry α j).A x * ρ j x) ∧
    (∀ t, 1 ≤ t → Reached α (t+1) → 1 - 2 * ∑ i ∈ Finset.Icc 1 t, (pair α i).u * ∫ x, ρ i x =
      (pair α (t+1)).u * (∫ x, holeP α T ρ t x) -
        (pair α (t+1)).σ * (pair α t).σ * ((pair α t).u * ∫ x, holeP α T ρ (t+1) x)) ∧
    (∀ J, StopsAt α J → 1 - 2 * numP α ρ = ((pair α J).u + (pair α J).v) * ∫ x, (T J x - ρ J x - ρ (J+1) x)) ∧
    enerP α ρ = eStarP α - 4*π*Real.sin (π*α) * ∫ y, sK α y * holeP α T ρ 1 y ∧
    (Irrational α → ∀ t, 1 ≤ t → (pair α t).A - (pair α t).B < (pair α t).B →
      0 ≤ (pair α t).v * (∫ x, holeP α T ρ t x) + (pair α t).u * ∫ x, holeP α T ρ (t+1) x ∧
      (pair α t).v * (∫ x, holeP α T ρ t x) + (pair α t).u * ∫ x, holeP α T ρ (t+1) x =
        1 - 2 * ∑ i ∈ Finset.Icc 1 t, (pair α i).u * ∫ x, ρ i x ∧
      1 - 2 * ∑ i ∈ Finset.Icc 1 t, (pair α i).u * ∫ x, ρ i x ≤ 1) := by
  have hL := isLen_len h0 h
  have hC := (competesP_iff h0 h).1 C
  have V := variational hL 0 (z := 0) fun _ => le_rfl
  obtain ⟨⟨s1, s2⟩, ⟨s3, s4⟩, -, -⟩ := sums_eq h0 h C
  have hsum : ∀ t : ℕ, ∑ j ∈ Finset.range t, (row α (j+1)).u * ∫ x, ρ (j+1) x =
      ∑ i ∈ Finset.Icc 1 t, (pair α i).u * ∫ x, ρ i x := fun t => by
    rw [← sum_Icc_shift (fun i => (pair α i).u * ∫ x, ρ i x)]
    exact Finset.sum_congr rfl fun j _ => by rw [(pair_eq α (j+1) (Nat.succ_pos j)).1]
  refine ⟨s1, s3, fun t h1 h2 => ?_, fun J hJ => ?_, ?_, fun hi t h1 h2 => ?_⟩
  · have h3 : ((t+1:ℕ):ℕ∞) ≤ len α := (reached_iff h0 h (t+1)).1 h2
    have h4 : (t:ℕ∞) < len α := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self t) h3
    have h5 := V.mass_prefix T ρ (lastP α ρ) hC t h1 h4
    rw [hsum] at h5
    rw [h5, holeP_eq h0 h h1 ((reached_iff h0 h t).2 h4.le), holeP_eq h0 h (Nat.succ_pos t) h2,
      (pair_eq α (t+1) (Nat.succ_pos t)).1, (pair_eq α (t+1) (Nat.succ_pos t)).2.2.1, (pair_eq α t h1).1, (pair_eq α t h1).2.2.1]
  · have hl : len α = J := ((stopsAt_iff h0 h J).1 hJ).isLen.eq_len.symm
    have h5 := V.mass_terminal J hl T ρ (lastP α ρ) hC
    obtain ⟨a1, -, -, -, a5⟩ := last_cases h0 h (j := J) hl.symm
    rw [s2, h5, a5, (pair_eq α J a1).1, (pair_eq α J a1).2.2.2.1]
  · have h5 := V.energy T ρ (lastP α ρ) hC
    rw [s4, h5, eStarP_eq, conv_zero, holeP_eq h0 h le_rfl ((reached_iff h0 h 1).2 hL.one_le)]
  · have hN := (len_eq_top_iff h0 h).2 hi
    have hr : ∀ j : ℕ, Reached α j := fun j => (reached_iff h0 h j).2 (by rw [hN]; exact le_top)
    have hs : (row α t).sw := by
      obtain ⟨-, e2, -, -, e5⟩ := pair_eq α t h1
      refine ⟨hL.d_pos t h1 (by rw [hN]; exact ENat.natCast_lt_top t), ?_⟩
      unfold Step.d; rw [← e2, ← e5]; exact h2
    have h5 := V.mass_switch hN T ρ (lastP α ρ) hC t h1 hs
    rw [hsum] at h5
    rwa [holeP_eq h0 h h1 (hr t), holeP_eq h0 h (Nat.succ_pos t) (hr _), (pair_eq α t h1).1, (pair_eq α t h1).2.2.2.1]

/-- **The Yang–Yang variational principle (4.34)** (08_easyplane.tex, l. 356-367 and 466-476).  Let l, T, H be the solution of
(4.22) at b, z, where z ≤ 0 if α is irrational.  Its densities ρ_j = T_jϑ_j are a competitor, every competitor satisfies
S'_YY - be' + z(ν' - 1/2) ≤ P, and equality holds only for the densities T_j, ρ_j of the solution. -/
theorem yang_yang_easyPlane {b z : ℝ} (hz : Irrational α → z ≤ 0) {l T H : ℕ → ℝ → ℝ} (hS : Equil α b z l T H) :
    CompetesP α T (rhoP α z l T) ∧ ∀ T' ρ' : ℕ → ℝ → ℝ, CompetesP α T' ρ' →
      Summable (fun j : {j // Listed α j} => ∫ x, totP α T' j x * H2P (ρ' j x / totP α T' j x)) ∧
      entrP α T' ρ' - b * enerP α ρ' + z * (numP α ρ' - 1/2) ≤ pressP α b z l ∧
      (entrP α T' ρ' - b * enerP α ρ' + z * (numP α ρ' - 1/2) = pressP α b z l ↔
        ∀ j, Listed α j → totP α T' j =ᵐ[volume] totP α T j ∧ ρ' j =ᵐ[volume] rhoP α z l T j) := by
  have V := variational (isLen_len h0 h) b (z := z) fun hN => hz ((len_eq_top_iff h0 h).1 hN)
  have hr : ∀ {j : ℕ}, (j:ℕ∞) ≤ len α → Reached α j := fun {j} hj => (reached_iff h0 h j).2 hj
  obtain ⟨C₀, -, -, -, e1, e3⟩ := equil_functionals h0 h hS
  have e2 := fun j h1 h2 => (e1 j h1 h2).2
  replace e1 := fun j h1 h2 => (e1 j h1 h2).1
  refine ⟨C₀, fun T' ρ' C => ?_⟩
  · have hC := (competesP_iff h0 h).1 C
    obtain ⟨⟨-, s2⟩, ⟨-, s4⟩, s5, s6⟩ := sums_eq h0 h C
    rw [s2, s4, s6, pressP_eq h0 h hS]
    refine ⟨s5, V.le _ _ _ hC, (V.eq_iff _ _ _ hC).trans ⟨fun h1 j hj => ?_, fun h1 j h2 h3 => ?_⟩⟩
    · by_cases h2 : Reached α j
      · have h3 := (reached_iff h0 h j).1 h2
        unfold totP
        rw [ite_eq_left h2, ite_eq_left h2, e1 j hj.1 h3, e2 j hj.1 h3]
        exact ⟨(h1 j hj.1 h3).1, (h1 j hj.1 h3).2.1⟩
      · have h3 := listed_mem h0 h hj
        unfold kind at h3
        rw [ite_eq_right h2] at h3
        obtain ⟨a1, -, -, -, a5⟩ := last_cases h0 h h3.2
        have h5 : j - 1 + 1 = j := by have := hj.1; omega
        have h6 := h1 (j-1) a1 h3.2.le
        have h7 := e3 (j-1) h3.2
        rw [h5] at h7
        rw [a5, h5] at h6
        unfold totP
        rw [ite_eq_right h2, ite_eq_right h2, e1 (j-1) a1 h3.2.le, h7]
        exact ⟨h6.1, h6.2.2 h3.2⟩
    · have h4 := h1 j (listed_reached h0 h h2 (hr h3))
      unfold totP at h4
      rw [ite_eq_left (hr h3), ite_eq_left (hr h3), e1 j h2 h3, e2 j h2 h3] at h4
      refine ⟨h4.1, h4.2, fun h5 => ?_⟩
      obtain ⟨-, -, a3, a4, a5⟩ := last_cases h0 h h5
      have h6 := (h1 (j+1) a3).2
      rw [e3 j h5] at h6
      rw [a5]; exact h6

/-- **Proposition 4.6 (prop:planeP), the pressure** (08_easyplane.tex, l. 156-161, 352, 367 and 447-462).  Let l, T, H solve
(4.22) for all b, z, P = (s_α * h_1)(0) - b e_*, ρ_j = T_jϑ_j, and let z ≤ 0 if α is irrational.  In the last row J of a finite
table P_z = ((u_J+v_J)/2)∫T_J(ϑ_+ + ϑ_- - 1), (4.27); for every table P_z = ν - 1/2 with ν = Σ_j u_j∫ρ_j, P_b = -e with
e = 4π sin(πα)Σ_jσ_j∫K_{A_j}ρ_j, and P = S_YY - be + z(ν - 1/2).  That P is the limit p of L⁻¹ log Z_L is not
part of this statement. -/
theorem proposition_4_6 {l T H : ℝ → ℝ → ℕ → ℝ → ℝ} (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z)) (b : ℝ) {z : ℝ}
    (hz : Irrational α → z ≤ 0) :
    (∀ J, StopsAt α J → HasDerivAt (fun z => pressP α b z (l b z)) (((pair α J).u + (pair α J).v) / 2 *
      ∫ x, T b z J x * (thetaP α z 1 J (l b z J x) + thetaP α z (-1) J (l b z J x) - 1)) z) ∧
    HasDerivAt (fun z => pressP α b z (l b z)) (numP α (rhoP α z (l b z) (T b z)) - 1/2) z ∧
    HasDerivAt (fun b => pressP α b z (l b z)) (-enerP α (rhoP α z (l b z) (T b z))) b ∧
    pressP α b z (l b z) = entrP α (T b z) (rhoP α z (l b z) (T b z)) - b * enerP α (rhoP α z (l b z) (T b z)) +
      z * (numP α (rhoP α z (l b z) (T b z)) - 1/2) := by
  have V := variational (isLen_len h0 h) b (z := z) fun hN => hz ((len_eq_top_iff h0 h).1 hN)
  have e0 : ∀ b z, pressP α b z (l b z) = Pr α b z := fun b z => pressP_eq h0 h (hS b z)
  obtain ⟨-, n1, n2, n3, -, -⟩ := equil_functionals h0 h (hS b z)
  simp only [e0, n1, n2, n3]
  refine ⟨fun J hJ => ?_, V.deriv_z, V.deriv_b, V.value⟩
  · have hJ' := (stopsAt_iff h0 h J).1 hJ
    have h1 := hJ'.one_le
    have h2 : (J:ℕ∞) ≤ len α := hJ'.isLen.eq_len.le
    obtain ⟨f1, f2, -⟩ := (hS b z).eq_lib h0 h h1 h2
    have h3 := (prop_4_6_P hJ' b z).2
    simp only [f1, f2, (thetaP_eq h1 _ _).1, (thetaP_eq h1 _ _).2]
    rw [(pair_eq α J h1).1, (pair_eq α J h1).2.2.2.1]
    exact h3

/-- **The particle number at z = 0** (08_easyplane.tex, l. 456-462): ν = Σ_j u_j∫ρ_j = 1/2 for the solution at z = 0. -/
theorem number_zero_field {b : ℝ} {l T H : ℕ → ℝ → ℝ} (hS : Equil α b 0 l T H) : numP α (rhoP α 0 l T) = 1/2 := by
  rw [(equil_functionals h0 h hS).2.1]; exact nuE_zero (isLen_len h0 h) b

/-- **The field with a given particle number** (Theorem A, 01_statement.tex, l. 126-127, 0 < α ≤ 1/2): for every 0 < ν ≤ 1/2
there is exactly one z ≤ 0 with P_z(b,z) = ν - 1/2. -/
theorem field_easyPlane {l T H : ℝ → ℝ → ℕ → ℝ → ℝ} (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z)) (b : ℝ) {ν : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) : ∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1/2) z := by
  have e : (fun z => pressP α b z (l b z)) = fun z => Pr α b z := funext fun z => pressP_eq h0 h (hS b z)
  rw [e]
  exact exists_unique_field (isLen_len h0 h) b hν0 hν1

end Statements

/-- For a finite table the class of `Equil` is the class of Lemma 4.5 with the equations at every point. -/
theorem equil_iff_lemma_4_5 {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {J : ℕ} (hJ : StopsAt α J) {b z : ℝ} {l T H : ℕ → ℝ → ℝ} :
    Equil α b z l T H ↔ ∀ j, 1 ≤ j → j ≤ J → (∀ x, Eq422 α b z l T H j x) ∧
      MemLp (fun x => l j x - l0P α z j) 2 ∧ MemLp (fun x => l j x - l0P α z j) ⊤ ∧ MemLp (T j) 2 := by
  have hC := (stopsAt_iff h0 h J).1 hJ
  have hlen : len α = J := hC.isLen.eq_len.symm
  have hr : ∀ {j : ℕ}, Reached α j ↔ j ≤ J := fun {j} => by
    rw [reached_iff h0 h, hlen]; exact_mod_cast Iff.rfl
  obtain ⟨l₀, T₀, H₀, S₀, -, bd, un⟩ := equilibrium_solution h0 h b z
  have mem : ∀ {l T H : ℕ → ℝ → ℝ}, Equil α b z l T H → ∀ j, 1 ≤ j → j ≤ J → (∀ x, Eq422 α b z l T H j x) ∧
      MemLp (fun x => l j x - l0P α z j) 2 ∧ MemLp (fun x => l j x - l0P α z j) ⊤ ∧ MemLp (T j) 2 := by
    intro l T H hS j h1 h2
    have h3 := hr.2 h2
    obtain ⟨e1, e2, -⟩ := un l T H hS j h1 h3
    have b1 := fun p hp => (bd p hp j h1 h3).2.2
    have b2 := (bd 2 (by norm_num) j h1 h3).1
    rw [← e1] at b1
    rw [← e2] at b2
    exact ⟨hS.eq j h1 h3, (b1 2 (by norm_num)).trans_lt ENNReal.ofReal_lt_top,
      (b1 ⊤ le_top).trans_lt ENNReal.ofReal_lt_top, b2.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨mem, fun hS => ?_⟩
  obtain ⟨C, C', hK⟩ := lemma_4_5 (K := {α}) isCompact_singleton (by rintro _ rfl; exact ⟨h0, h⟩)
  obtain ⟨L, M, N, -, u, -⟩ := hK α rfl J hJ
  have a1 := u b z l T H fun j h1 h2 => ⟨ae_of_all _ (hS j h1 h2).1, (hS j h1 h2).2⟩
  have a2 := u b z l₀ T₀ H₀ fun j h1 h2 => ⟨ae_of_all _ (mem S₀ j h1 h2).1, (mem S₀ j h1 h2).2⟩
  have q : ∀ j, 1 ≤ j → j ≤ J → l j = l₀ j ∧ T j = T₀ j ∧ H j = H₀ j := by
    intro j h1 h2
    have hL := isLen_len h0 h
    have hj : (j:ℕ∞) ≤ len α := by rw [hlen]; exact_mod_cast h2
    have cast : ∀ {i : ℕ}, (i:ℕ∞) ≤ len α → i ≤ J := fun {i} hi => by rw [hlen] at hi; exact_mod_cast hi
    have x1 := fun x => (Eq422_iff hL h1 hj b z l T H x).1 ((hS j h1 h2).1 x)
    have x2 := fun x => (Eq422_iff hL h1 hj b z l₀ T₀ H₀ x).1 (S₀.eq j h1 (hr.2 h2) x)
    have e : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ len α → l i =ᵐ[volume] l₀ i ∧ H i =ᵐ[volume] H₀ i := fun i h3 h4 =>
      ⟨(a1 i h3 (cast h4)).1.trans (a2 i h3 (cast h4)).1.symm, (a1 i h3 (cast h4)).2.2.trans (a2 i h3 (cast h4)).2.2.symm⟩
    have e1 : l j = l₀ j := funext fun x => by
      rw [(x1 x).1, (x2 x).1, KP_hP_ae z (L := l₀) (fun i h3 h4 => (e i h3 h4).1) h1 hj x]
    have e2 : T j = T₀ j := funext fun x => by
      rw [(x1 x).2.1, (x2 x).2.1, KPt_ae (H' := H₀) (fun i h3 h4 => (e i h3 h4).2) h1 hj x]
    exact ⟨e1, e2, funext fun x => by rw [(x1 x).2.2, (x2 x).2.2, e1, e2]⟩
  refine ⟨fun j h1 h2 => (hS j h1 (hr.1 h2)).1, fun j h1 h2 => ?_, ?_, fun j h1 h2 => ?_, fun j h1 h2 x => ?_⟩
  · rw [(q j h1 (hr.1 h2)).1]; exact S₀.meas j h1 h2
  · obtain ⟨c, hc⟩ := S₀.bdd
    exact ⟨c, fun j h1 h2 x => by rw [(q j h1 (hr.1 h2)).1]; exact hc j h1 h2 x⟩
  · rw [(q j h1 (hr.1 h2)).2.1]; exact S₀.int j h1 h2
  · rw [(q j h1 (hr.1 h2)).2.1]; exact S₀.nonneg j h1 h2 x

#print axioms particle_number_energy
#print axioms yang_yang_easyPlane
#print axioms proposition_4_6
#print axioms field_easyPlane
#print axioms holes_equil
#print axioms number_zero_field
#print axioms equil_iff_lemma_4_5
end XXZ.AnnalsGibbs.TBA.Main
end
