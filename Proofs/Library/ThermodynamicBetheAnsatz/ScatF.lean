import AnnalsGibbs.ClaudeTBAScatE

/-!
Theorem 7.1 for Δ < 1: in the class sup_i ‖ℓ_i - ℓ_i⁰‖_∞ < ∞ of Section 4.4 the sums in (7.6)
converge absolutely in L^∞, and the equations (7.6) for all species are equivalent to
ℓ_+ + ℓ_- = -sz together with the nearest-neighbour equations (4.22).
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane
open Species

variable {α : ℝ} {N : ℕ∞}

/-! ### Tools -/

theorem conv_sup_ae {f g : ℝ → ℝ} {M : ℝ} (hf : Integrable f) (hg : ∀ᵐ x, |g x| ≤ M) (x : ℝ) :
    |conv f g x| ≤ (∫ y, |f y|) * M := by
  have hM : 0 ≤ M := by
    obtain ⟨y, hy⟩ := hg.exists
    exact (abs_nonneg _).trans hy
  have e : g =ᵐ[volume] fun y => max (-M) (min M (g y)) := by
    filter_upwards [hg] with y hy
    rw [min_eq_right (abs_le.1 hy).2, max_eq_right (abs_le.1 hy).1]
  rw [conv_congr_ae e]
  refine conv_sup_le' hf (fun y => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩) x

theorem Exch.of_sup' {F : ℕ → ℝ → ℝ} (hm : ∀ j, LL (F j)) {M : ℕ → ℝ} (hM : Summable M)
    (hF : ∀ j y, |F j y| ≤ M j) : Exch F where
  int hk j x := (hm j).integrable hk.den x
  sum {k} hk x := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun y => abs_nonneg _) (fun j => ?_)
      (hM.mul_right (∫ y, k y))
    rw [← integral_const_mul, ← integral_sub_left_eq_self (fun y => M j * k y) volume x]
    refine integral_mono ((hm j).integrable hk.den x).abs
      ((hk.den.int.comp_sub_left x).const_mul _) fun y => ?_
    change |k (x - y) * F j y| ≤ M j * k (x - y)
    rw [abs_mul, abs_of_nonneg (hk.den.nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hF j y) (hk.den.nonneg _)

theorem rowF_congr_ae {g g' : ℕ → ℝ → ℝ} (h : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → g j =ᵐ[volume] g' j)
    (i j : ℕ) (x : ℝ) : rowF α N g i j x = rowF α N g' i j x := by
  unfold rowF
  by_cases hj : ((j+1:ℕ):ℕ∞) ≤ N
  · rw [ite_eq_left hj, ite_eq_left hj]; exact conv_congr_ae (h (j+1) (by omega) hj) x
  · rw [ite_eq_right hj, ite_eq_right hj]

/-- The majorant for (7.6). -/
theorem summable_BR_rat (hL : IsLen α ⊤) {i : ℕ} (hi : 1 ≤ i) {E : ℝ} (hE : 0 ≤ E) :
    Summable fun j => (∫ y, |BR α (j+1) i y|) * (E * rat (row α (j+1)).u (row α (j+1)).v) := by
  obtain ⟨K, hK0, hK⟩ := BR_norms hL hi
  refine summable_tail (summable_A_rat hL) (C := K * π * E) (i := i) fun j hj => ?_
  have h3 : 0 ≤ E * rat (row α (j+1)).u (row α (j+1)).v := mul_nonneg hE (by unfold rat; positivity)
  rw [abs_of_nonneg (mul_nonneg (integral_nonneg fun x => abs_nonneg _) h3)]
  refine (mul_le_mul_of_nonneg_right (hK (j+1) (by omega) le_top).2 h3).trans (le_of_eq ?_)
  ring

/-- Uniqueness almost everywhere for a finite table. -/
theorem unique_nl_fin {J : ℕ} (hL : IsLen α J) {b z : ℝ} {l : ℕ → ℝ → ℝ}
    (hm : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → LL fun x => l j x - lP0 α z j)
    (h : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ᵐ x, l j x =
      (if j = 1 then ampl α b * sP α x else 0) + KP α J (fun i y => hP α z i (l i y)) j x)
    {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ (J:ℕ∞)) : l j =ᵐ[volume] lE α b z j := by
  have hC : Complete α J := ⟨hL.adm (hL.last J rfl).1 le_rfl, (hL.last J rfl).2⟩
  have cast : ∀ {j : ℕ}, j ≤ J → (j:ℕ∞) ≤ (J:ℕ∞) := fun h => by exact_mod_cast h
  choose L hLe using exists_L hL (ampl α b) z hm
  have hl : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → l j =ᵐ[volume] L j := fun j h1 h2 => by
    filter_upwards [h j h1 h2] with x hx
    rw [hx, hLe j h1 h2 x]
  have hLnl : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x, L j x = (if j = 1 then ampl α b * sP α x else 0) +
      KP α J (fun i y => hP α z i (L i y)) j x := fun j h1 h2 x => by
    rw [hLe j h1 (cast h2) x, KP_hP_ae z (L := fun i => L i) hl h1 (cast h2) x]
  filter_upwards [hl j h1 h2] with x hx
  rw [hx]
  exact nl_unique hC hLnl (fun j h3 h4 x => lE_nl hL b z h3 (cast h4) x) h1 (by exact_mod_cast h2) x

/-! ### The class -/

/-- The constant solution ℓ_i⁰. -/
def ell0 (N : ℕ∞) (α z : ℝ) : Species → ℝ
  | U j => lP0 α z j - if (j:ℕ∞) = N then (row α j).gam z else 0
  | V j => -lP0 α z j - (row α j).gam z

theorem ell0_top (α z : ℝ) (j : ℕ) : ell0 ⊤ α z (U j) = lP0 α z j := by
  change lP0 α z j - (if (j:ℕ∞) = ⊤ then (row α j).gam z else 0) = lP0 α z j
  rw [ite_eq_right (ENat.natCast_ne_top j), sub_zero]

/-- The class of Section 4.4: measurable, sup_i ‖ℓ_i - ℓ_i⁰‖_∞ < ∞. -/
structure PotClass (N : ℕ∞) (α z : ℝ) (ℓ : Species → ℝ → ℝ) : Prop where
  meas : ∀ i : Sp N, AEStronglyMeasurable (ℓ i) volume
  bdd : ∃ C, ∀ i : Sp N, ∀ᵐ x, |ℓ i x - ell0 N α z i| ≤ C

/-- l_j in terms of the species: ℓ_j, and ℓ_+ + γ in the terminal row. -/
def lOf (N : ℕ∞) (α z : ℝ) (ℓ : Species → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ℓ (U j) x + if (j:ℕ∞) = N then (row α j).gam z else 0

variable {b z : ℝ} {ℓ : Species → ℝ → ℝ}

theorem PotClass.ll (h : PotClass N α z ℓ) (i : Sp N) : LL (ℓ i) := by
  obtain ⟨C, hC⟩ := h.bdd
  refine ⟨h.meas i, C + |ell0 N α z i|, fun _ => 0, integrable_zero _ _ _, ?_⟩
  filter_upwards [hC i] with x hx
  have h1 := abs_add_le (ℓ i x - ell0 N α z i) (ell0 N α z i)
  rw [sub_add_cancel] at h1
  linarith

theorem PotClass.ll_soft (h : PotClass N α z ℓ) (i : Sp N) : LL fun x => soft (-ℓ i x) := by
  refine (h.ll i).of_le (continuous_soft.comp_aestronglyMeasurable (h.meas i).neg) (A := Real.log 2)
    (B := 1) zero_le_one (Eventually.of_forall fun x => ?_)
  rw [abs_of_pos (soft_pos _), one_mul]
  have h1 := soft_lipschitz (-ℓ i x) 0
  have h2 : soft 0 = Real.log 2 := by unfold soft; rw [Real.exp_zero]; norm_num
  rw [h2, sub_zero, abs_neg] at h1
  linarith [(abs_le.1 h1).2]

/-- In the class the sums in (7.6) converge absolutely in L^∞. -/
theorem PotClass.abs (hL : IsLen α N) (h : PotClass N α z ℓ) (i : Sp N) : ∃ M : Sp N → ℝ, Summable M ∧
    ∀ (j : Sp N) x, |j.1.sg α * conv (B α i j) (fun y => soft (-ℓ j y)) x| ≤ M j := by
  obtain ⟨C, hC⟩ := h.bdd
  by_cases hN : N = ⊤
  · subst hN
    obtain ⟨i, hi⟩ := i
    cases i with
    | V i => exact absurd hi.2 (ENat.natCast_ne_top i)
    | U i =>
      refine ⟨fun j => (∫ y, |BR α (spTop.symm j + 1) i y|) *
        (Real.exp C * rat (row α (spTop.symm j + 1)).u (row α (spTop.symm j + 1)).v),
        spTop.symm.summable_iff.2 (summable_BR_rat hL hi.1 (Real.exp_pos C).le), fun j x => ?_⟩
      obtain ⟨n, rfl⟩ := spTop.surjective j
      change |(U (n+1)).sg α * conv (B α (U i) (U (n+1))) (fun y => soft (-ℓ (U (n+1)) y)) x| ≤
        (∫ y, |BR α (spTop.symm (spTop n) + 1) i y|) * (Real.exp C *
          rat (row α (spTop.symm (spTop n) + 1)).u (row α (spTop.symm (spTop n) + 1)).v)
      rw [Equiv.symm_apply_apply, BR_fun_symm, abs_mul, (U (n+1)).sg_abs, one_mul]
      refine conv_sup_ae (ci_BR hL (by omega) le_top hi.1 le_top).int ?_ x
      filter_upwards [hC (spTop n)] with y hy
      have h1 : |ℓ (U (n+1)) y - ell0 ⊤ α z (U (n+1))| ≤ C := hy
      have hd := (hL.d_pos (n+1) (by omega) (ENat.natCast_lt_top _)).ne'
      have e0 : ell0 ⊤ α z (U (n+1)) = (row α (n+1)).refL z :=
        (ell0_top α z (n+1)).trans (ite_eq_right hd)
      rw [e0] at h1
      rw [abs_of_pos (soft_pos _)]
      refine (soft_le_exp _).trans ?_
      calc Real.exp (-ℓ (U (n+1)) y) ≤ Real.exp (C + -(row α (n+1)).refL z) :=
            Real.exp_le_exp.2 (by linarith [(abs_le.1 h1).1])
        _ = Real.exp C * Real.exp (-(row α (n+1)).refL z) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_neg_refL z (u_pos α _ (by omega)) (v_pos α _))
          (Real.exp_pos _).le
  · have hb : ∀ j : Sp N, ∀ᵐ x, |soft (-ℓ j x)| ≤ Real.exp (C + |ell0 N α z j|) := fun j => by
      filter_upwards [hC j] with x hx
      rw [abs_of_pos (soft_pos _)]
      refine (soft_le_exp _).trans (Real.exp_le_exp.2 ?_)
      have h1 := (abs_le.1 hx).1
      have h2 := neg_abs_le (ell0 N α z j)
      linarith
    refine ⟨fun j => (∫ y, |B α i j y|) * Real.exp (C + |ell0 N α z j|), summable_fin' hL hN _,
      fun j x => ?_⟩
    rw [abs_mul, sg_abs, one_mul]
    exact conv_sup_ae (int_B hL i j) (hb j) x

theorem PotClass.ll_lOf (h : PotClass N α z ℓ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    LL (lOf N α z ℓ j) :=
  (h.ll ⟨U j, h1, h2⟩).add (LL.of_bdd (const ℝ (if (j:ℕ∞) = N then (row α j).gam z else 0)))

theorem PotClass.ll_sub (h : PotClass N α z ℓ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    LL fun x => lOf N α z ℓ j x - lP0 α z j :=
  ((h.ll_lOf h1 h2).add (LL.of_bdd (const ℝ (-lP0 α z j)))).congr
    (Eventually.of_forall fun x => by simp only [const_apply]; ring)

/-- R̃ in terms of the species. -/
theorem Rtil_ell (hL : IsLen α N) (z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) {x : ℝ}
    (ht : (j:ℕ∞) = N → ℓ (U j) x + ℓ (V j) x = -(((row α j).u + (row α j).v) * z)) :
    Rtil N α z (lOf N α z ℓ) j x = soft (-ℓ (U j) x) + if (j:ℕ∞) = N then soft (-ℓ (V j) x) else 0 := by
  unfold Rtil lOf
  by_cases h3 : (j:ℕ∞) = N
  · have hd := (hL.last j h3.symm).2
    simp only [ite_eq_left h3]
    have e0 : (row α j).gam z = ((row α j).u + (row α j).v) * z / 2 := by
      unfold Step.gam; push_cast; ring
    have h4 := ht h3
    generalize hg : (row α j).gam z = g at *
    have hv : ℓ (V j) x = -(ℓ (U j) x + g) - g := by linarith
    have e1 : hP α z j (ℓ (U j) x + g) = soft (ℓ (U j) x + g - g) +
        soft (-(ℓ (U j) x + g) - g) + (ℓ (U j) x + g) + g := by
      unfold hP; rw [ite_eq_left hd, hg]; exact terminal_soft _ _
    rw [e1, hv, ← soft_sub (ℓ (U j) x), ← soft_sub (-(ℓ (U j) x + g) - g), add_sub_cancel_right]
    ring
  · have hd : (row α j).d ≠ 0 := (hL.d_pos j h1 (lt_of_le_of_ne h2 h3)).ne'
    simp only [ite_eq_right h3, add_zero, sub_zero]
    have e1 : hP α z j (ℓ (U j) x) = soft (ℓ (U j) x) := by
      unfold hP; rw [ite_eq_right hd]; rfl
    rw [e1, soft_sub]

/-! ### The equivalence -/

/-- A solution in the class agrees almost everywhere with the equilibrium potentials. -/
theorem pot_unique (hL : IsLen α N) (b : ℝ) {z : ℝ} (hℓ : PotClass N α z ℓ)
    (hT : ∀ J : ℕ, (J:ℕ∞) = N → ∀ᵐ x, ℓ (U J) x + ℓ (V J) x = -(((row α J).u + (row α J).v) * z))
    (hnl : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, lOf N α z ℓ j x =
      (if j = 1 then ampl α b * sP α x else 0) +
        KP α N (fun i y => hP α z i (lOf N α z ℓ i y)) j x) :
    ∀ i : Sp N, ℓ i =ᵐ[volume] ellS N α b z i := by
  have hl : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → lOf N α z ℓ j =ᵐ[volume] lE α b z j := by
    intro j h1 h2
    induction N using ENat.recTopCoe with
    | coe J => exact unique_nl_fin hL (fun j a b' => hℓ.ll_sub a b') hnl h1 h2
    | top =>
      obtain ⟨C, hC⟩ := hℓ.bdd
      refine unique_nl_inf hL (C := C) (fun j a => (hℓ.ll_lOf a le_top).1) (fun j a => ?_)
        (fun j a => hnl j a le_top) h1
      filter_upwards [hC ⟨U j, a, le_top⟩] with x hx
      have e : lOf ⊤ α z ℓ j x - lP0 α z j = ℓ (U j) x - ell0 ⊤ α z (U j) := by
        rw [ell0_top]; unfold lOf
        rw [ite_eq_right (ENat.natCast_ne_top j)]; ring
      rw [e]; exact hx
  rintro ⟨i, hi⟩
  cases i with
  | U i =>
    filter_upwards [hl i hi.1 hi.2] with x hx
    change ℓ (U i) x = ellS N α b z (U i) x
    rw [ellS_U hL b z hi.1 hi.2]
    unfold ellU
    rw [← hx]; unfold lOf; ring
  | V i =>
    filter_upwards [hl i hi.1 hi.2.le, hT i hi.2] with x hx hx'
    change ℓ (V i) x = ellS N α b z (V i) x
    rw [ellS_V hL b z hi.1 hi.2]
    have h3 := ell_sum (α := α) b z hi.2 x
    have h4 : ellU N α b z i x = ℓ (U i) x := by
      unfold ellU; rw [← hx]; unfold lOf; ring
    rw [h4] at h3
    linarith

/-- **Theorem 7.1**, equivalence for the potentials: in the class sup_i ‖ℓ_i - ℓ_i⁰‖_∞ < ∞ the
equations (7.6) for all species hold if and only if ℓ_+ + ℓ_- = -sz and l satisfies the
nearest-neighbour equations (4.22). -/
theorem potentials_iff (hL : IsLen α N) (b : ℝ) {z : ℝ} (hz : z ≤ 0) (hℓ : PotClass N α z ℓ) :
    (∀ i : Sp N, ∀ᵐ x, HasSum (fun j : Sp N => j.1.sg α * conv (B α i j) (fun y => soft (-ℓ j y)) x)
      (ℓ i x + z * i.1.len α - ampl α b * i.1.a α x)) ↔
    (∀ J : ℕ, (J:ℕ∞) = N → ∀ᵐ x, ℓ (U J) x + ℓ (V J) x = -(((row α J).u + (row α J).v) * z)) ∧
      ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, lOf N α z ℓ j x =
        (if j = 1 then ampl α b * sP α x else 0) +
          KP α N (fun i y => hP α z i (lOf N α z ℓ i y)) j x := by
  have mV : ∀ J : ℕ, (J:ℕ∞) = N → 1 ≤ J := fun J hJ => (hL.last J hJ.symm).1
  constructor
  · intro h
    have hT : ∀ J : ℕ, (J:ℕ∞) = N →
        ∀ᵐ x, ℓ (U J) x + ℓ (V J) x = -(((row α J).u + (row α J).v) * z) := by
      intro J hJ
      filter_upwards [h ⟨U J, mV J hJ, hJ.le⟩, h ⟨V J, mV J hJ, hJ⟩] with x a1 a2
      have a3 := ((hasSum_minus hL hJ (fun j y => soft (-ℓ j y)) (Species.sg α) x _).1 a2).unique a1
      change -(ℓ (V J) x + z * ((row α J).v : ℝ) - ampl α b * (V J).a α x) =
        ℓ (U J) x + z * ((row α J).u : ℝ) - ampl α b * (U J).a α x at a3
      rw [a_minus (hL.last J hJ.symm).2] at a3
      linarith
    refine ⟨hT, fun j h1 h2 => ?_⟩
    -- the retained data
    have eR : ∀ l : ℕ, 1 ≤ l → (l:ℕ∞) ≤ N → (fun y => Species.sg α (U l) * soft (-ℓ (U l) y) +
        if (l:ℕ∞) = N then -Species.sg α (V l) * soft (-ℓ (V l) y) else 0) =ᵐ[volume]
        fun y => (row α l).σ * Rtil N α z (lOf N α z ℓ) l y := by
      intro l a b'
      have h3 : ∀ᵐ y, (l:ℕ∞) = N → ℓ (U l) y + ℓ (V l) y = -(((row α l).u + (row α l).v) * z) := by
        by_cases hl : (l:ℕ∞) = N
        · filter_upwards [hT l hl] with y hy _ using hy
        · exact Eventually.of_forall fun y hy => absurd hy hl
      filter_upwards [h3] with y hy
      rw [Rtil_ell hL z a b' hy]
      by_cases hl : (l:ℕ∞) = N
      · rw [ite_eq_left hl, ite_eq_left hl]; simp only [sg]; ring
      · rw [ite_eq_right hl, ite_eq_right hl]; simp only [sg]; ring
    have hR : ∀ l : ℕ, 1 ≤ l → (l:ℕ∞) ≤ N → LL (Rtil N α z (lOf N α z ℓ) l) := fun l a b' =>
      ((ll_hP z a (hℓ.ll_sub a b')).add (((hℓ.ll_lOf a b').add
        (LL.of_bdd (const ℝ (-(if (l:ℕ∞) = N then (row α l).gam z else 0))))).smul (-1))).congr
        (Eventually.of_forall fun y => by simp only [Rtil, const_apply]; ring)
    have key : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N →
        Exch (rowF α N (fun j y => (row α j).σ * Rtil N α z (lOf N α z ℓ) j y) i) := by
      intro i a b'
      induction N using ENat.recTopCoe with
      | coe J => exact exch_fin hL (fun j a b' => (hR j a b').smul _) a b'
      | top =>
        obtain ⟨M, hM, hM'⟩ := hℓ.abs hL ⟨U i, a, b'⟩
        refine Exch.of_sup' (M := fun j => M (spTop j))
          (fun j => ll_rowF hL (fun j a b' => (hR j a b').smul _) a b' j) (spTop.summable_iff.2 hM)
          fun j y => ?_
        rw [← rowF_congr_ae eR]
        have h4 := hM' (spTop j) y
        have hm : (U i).mem ⊤ := ⟨a, b'⟩
        change |Species.sg α (U (j+1)) * conv (B α (U i) (U (j+1))) (fun y => soft (-ℓ (U (j+1)) y)) y| ≤ _
          at h4
        refine le_trans (le_of_eq ?_) h4
        unfold rowF
        rw [ite_eq_left (le_top : ((j+1:ℕ):ℕ∞) ≤ ⊤), ← conv_mul_left]
        have e5 : (fun y => Species.sg α (U (j+1)) * soft (-ℓ (U (j+1)) y) +
            if ((j+1:ℕ):ℕ∞) = ⊤ then -Species.sg α (V (j+1)) * soft (-ℓ (V (j+1)) y) else 0) =
            fun y => Species.sg α (U (j+1)) * soft (-ℓ (U (j+1)) y) := funext fun y => by
          rw [ite_eq_right (ENat.natCast_ne_top _), add_zero]
        exact congrArg (fun f => |conv (BR α i (j+1)) f y|) e5
    have hsum : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → ∀ᵐ x,
        HasSum (fun j => rowF α N (fun j y => (row α j).σ * Rtil N α z (lOf N α z ℓ) j y) i j x)
          (lOf N α z ℓ i x - (if (i:ℕ∞) = N then (row α i).gam z else 0) + z * (row α i).u -
            ampl α b * (U i).a α x) := by
      intro i a b'
      filter_upwards [h ⟨U i, a, b'⟩] with x hx
      have h5 := (hasSum_rowF hL a b' (g := fun j y => soft (-ℓ j y)) (fun j => hℓ.ll_soft j)
        (Species.sg α) x _).1 hx
      have e5 := funext fun j => rowF_congr_ae (α := α) (N := N) eR i j x
      rw [e5] at h5
      have e6 : lOf N α z ℓ i x - (if (i:ℕ∞) = N then (row α i).gam z else 0) = ℓ (U i) x := by
        unfold lOf; ring
      rw [e6]
      exact h5
    exact rows_L hL b z (fun j a b' => hℓ.ll_lOf a b') hR key hsum h1 h2
  · rintro ⟨hT, hnl⟩
    have he := pot_unique hL b hℓ hT hnl
    intro i
    filter_upwards [he i] with x hx
    rw [hx]
    have h3 := coupledL hL b hz i x
    have e : (fun j : Sp N => j.1.sg α * conv (B α i j) (fun y => soft (-ℓ j y)) x) =
        fun j : Sp N => j.1.sg α * conv (B α i j) (RS N α b z j) x := funext fun j => by
      have e1 : (fun y => soft (-ℓ j y)) =ᵐ[volume] RS N α b z j := by
        filter_upwards [he j] with y hy
        rw [hy]; rfl
      rw [conv_congr_ae e1]
    rw [e]
    exact h3

#print axioms potentials_iff
end XXZ.AnnalsGibbs.TBA.Plane
end
