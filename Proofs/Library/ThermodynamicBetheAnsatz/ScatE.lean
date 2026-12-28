import AnnalsGibbs.ClaudeTBAScatS

/-!
Theorem 7.1 for Δ < 1, the converse: in the function classes of Section 4.4 the coupled equations
(7.5), (7.6) are equivalent to the nearest-neighbour equations (4.22), including the terminal
relations T_+ = T_- and ℓ_+ + ℓ_- = -sz.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane
open Species

variable {α : ℝ} {N : ℕ∞}

/-! ### Rows of the species sums -/

/-- The row sums of a species sum, for the row U_i. -/
theorem spc_rowF (hL : IsLen α N) {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ N) {f g : ℕ → ℝ → ℝ}
    (hf : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL (f j)) (hg : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) = N → LL (g j)) (x : ℝ) :
    spc N (fun l => conv (BR α i l) (f l) x) (fun l => conv (BR α i l) (g l) x) =
      fun j => rowF α N (fun l y => f l y + if (l:ℕ∞) = N then g l y else 0) i j x := by
  funext j
  unfold spc rowF
  by_cases h3 : ((j+1:ℕ):ℕ∞) ≤ N
  · rw [ite_eq_left h3, ite_eq_left h3]
    by_cases h4 : ((j+1:ℕ):ℕ∞) = N
    · simp only [ite_eq_left h4]
      rw [conv_add_LL (ci_BR hL h1 h2 (by omega) h3) (hf _ (by omega) h3) (hg _ (by omega) h4)]
    · simp only [ite_eq_right h4, add_zero]
  · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right fun h => h3 h.le, add_zero]

/-- The species sum for the row U_i, in retained rows, for signed data (s_+, s_-). -/
theorem hasSum_rowF (hL : IsLen α N) {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ N) {g : Species → ℝ → ℝ}
    (hg : ∀ j : Sp N, LL (g j)) (c : Species → ℝ) (x S : ℝ) :
    HasSum (fun j : Sp N => c j * conv (B α (U i) j) (g j) x) S ↔
      HasSum (fun j => rowF α N (fun l y => c (U l) * g (U l) y +
        if (l:ℕ∞) = N then -c (V l) * g (V l) y else 0) i j x) S := by
  have hm : (U i).mem N := ⟨h1, h2⟩
  rw [← spc_rowF hL h1 h2 (f := fun l y => c (U l) * g (U l) y) (g := fun l y => -c (V l) * g (V l) y)
    (fun j a b => (hg ⟨U j, a, b⟩).smul _) (fun j a b => (hg ⟨V j, a, b⟩).smul _) x,
    hasSum_sp (f := fun j => c j * conv (B α (U i) j) (g j) x)]
  refine Eq.to_iff (congrArg (HasSum · S) (spc_congr (fun j a b => ?_) fun j a b => ?_))
  · rw [conv_mul_left]; rfl
  · rw [conv_mul_left, conv_minus_right hL b hm]
    change c (V j) * -conv (B α (U i) (U j)) (g (V j)) x = -c (V j) * conv (B α (U i) (U j)) (g (V j)) x
    ring

/-- The species sum for V_J is minus the one for U_J. -/
theorem hasSum_minus (hL : IsLen α N) {J : ℕ} (hJ : (J:ℕ∞) = N) (g : Species → ℝ → ℝ)
    (c : Species → ℝ) (x S : ℝ) :
    HasSum (fun j : Sp N => c j * conv (B α (V J) j) (g j) x) S ↔
      HasSum (fun j : Sp N => c j * conv (B α (U J) j) (g j) x) (-S) := by
  have e : (fun j : Sp N => c j * conv (B α (V J) j) (g j) x) =
      fun j : Sp N => -(c j * conv (B α (U J) j) (g j) x) := funext fun j => by
    rw [conv_minus_left hL hJ j]; ring
  rw [e]
  constructor
  · intro h; simpa using h.neg
  · intro h; simpa using h.neg

theorem Exch.of_fin {F : ℕ → ℝ → ℝ} (n : ℕ) (hF : ∀ j, LL (F j)) (h0 : ∀ j, n ≤ j → F j = fun _ => 0) :
    Exch F where
  int hk j x := (hF j).integrable hk.den x
  sum {k} hk x := by
    refine summable_of_ne_finset_zero (s := Finset.range n) fun j hj => ?_
    rw [h0 j (by simpa using hj)]
    simp

theorem LL.conv_ci {k F : ℝ → ℝ} (hk : CI k) (hF : LL F) : LL (Plane.conv k F) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => k (p.1 - p.2) * F p.2) (volume.prod volume) :=
    ((hk.cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 - p.2)).aestronglyMeasurable).mul
      hF.1.comp_snd
  have hF' : LL fun x => |F x| := hF.of_le hF.1.norm (A := 0) (B := 1) zero_le_one
    (Eventually.of_forall fun x => by rw [abs_abs]; linarith)
  obtain ⟨C, hC⟩ := hF'.conv_bdd hk.abs
  refine ⟨hm.integral_prod_right', C, fun _ => 0, integrable_zero _ _ _, Eventually.of_forall fun x => ?_⟩
  rw [add_zero]
  refine le_trans ?_ ((le_abs_self _).trans (hC x))
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  exact integral_congr_ae (Eventually.of_forall fun y => abs_mul _ _)

theorem ll_rowF (hL : IsLen α N) {g : ℕ → ℝ → ℝ} (hg : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL (g j))
    {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ N) (j : ℕ) : LL (rowF α N g i j) := by
  unfold rowF
  by_cases hj : ((j+1:ℕ):ℕ∞) ≤ N
  · simp only [ite_eq_left hj]
    exact (hg (j+1) (by omega) hj).conv_ci (ci_BR hL h1 h2 (by omega) hj)
  · simp only [ite_eq_right hj]; exact LL.of_int (integrable_zero _ _ _)

theorem exch_fin {J : ℕ} (hL : IsLen α J) {g : ℕ → ℝ → ℝ}
    (hg : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → LL (g j)) {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ (J:ℕ∞)) :
    Exch (rowF α J g i) :=
  Exch.of_fin J (ll_rowF hL hg h1 h2) fun j hj => funext fun y => by
    unfold rowF
    rw [ite_eq_right]
    intro h
    have : j + 1 ≤ J := by exact_mod_cast h
    omega

/-! ### Densities -/

/-- **Theorem 7.1**, equivalence for the densities.  For integrable T_i, ρ_i with 0 ≤ ρ_i ≤ T_i the
equations (7.5), with absolute convergence in L¹, hold if and only if T_+ = T_- and
T = e₁ s_α + 𝒦ᵀ H. -/
theorem densities_iff (hL : IsLen α N) {T ρ : Species → ℝ → ℝ}
    (iT : ∀ i : Sp N, Integrable (T i)) (iρ : ∀ i : Sp N, Integrable (ρ i))
    (h0 : ∀ i : Sp N, ∀ᵐ x, 0 ≤ ρ i x ∧ ρ i x ≤ T i x) :
    (∀ i : Sp N, (Summable fun j : Sp N => ∫ x, |conv (B α i j) (ρ j) x|) ∧
      ∀ᵐ x, HasSum (fun j : Sp N => conv (B α i j) (ρ j) x) (i.1.a α x - i.1.sg α * T i x)) ↔
    (∀ J : ℕ, (J:ℕ∞) = N → T (V J) =ᵐ[volume] T (U J)) ∧
      ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, T (U j) x = (if j = 1 then sP α x else 0) +
        KPt α N (holes N (fun j => T (U j)) (fun j => ρ (U j)) (ρ (V N.toNat))) j x := by
  have hone : ∀ (i : Species) (x S : ℝ), HasSum (fun j : Sp N => conv (B α i j) (ρ j) x) S ↔
      HasSum (fun j : Sp N => (fun _ : Species => (1:ℝ)) j * conv (B α i j) (ρ j) x) S := fun i x S => by
    simp only [one_mul]
  have hσ : ∀ j, (row α j).σ ≠ 0 := fun j => by
    rcases sg_cases α j with h | h <;> rw [h] <;> norm_num
  have mV : ∀ J : ℕ, (J:ℕ∞) = N → 1 ≤ J := fun J hJ => (hL.last J hJ.symm).1
  constructor
  · intro h
    constructor
    · intro J hJ
      have hJ1 := mV J hJ
      filter_upwards [(h ⟨U J, hJ1, hJ.le⟩).2, (h ⟨V J, hJ1, hJ⟩).2] with x a1 a2
      have a3 := (hasSum_minus hL hJ ρ (fun _ => 1) x _).1 ((hone _ x _).1 a2)
      have a4 := ((hone _ x _).2 a3).unique a1
      change -((V J).a α x - (V J).sg α * T (V J) x) = (U J).a α x - (U J).sg α * T (U J) x at a4
      rw [a_minus (hL.last J hJ.symm).2] at a4
      have a5 : (row α J).σ * T (V J) x = (row α J).σ * T (U J) x := by
        simp only [sg] at a4; linarith
      exact mul_left_cancel₀ (hσ J) a5
    · intro j h1 h2
      have hN : ∀ l : ℕ, (l:ℕ∞) = N → N.toNat = l := fun l hl => by rw [← hl]; rfl
      -- the retained densities
      have e : ∀ l y, rtil N (fun j => ρ (U j)) (ρ (V N.toNat)) l y =
          (fun _ : Species => (1:ℝ)) (U l) * ρ (U l) y +
            if (l:ℕ∞) = N then -(fun _ : Species => (1:ℝ)) (V l) * ρ (V l) y else 0 := by
        intro l y
        unfold rtil
        by_cases h3 : (l:ℕ∞) = N
        · rw [ite_eq_left h3, ite_eq_left h3, hN l h3]; ring
        · rw [ite_eq_right h3, ite_eq_right h3]; ring
      have iR : ∀ l : ℕ, 1 ≤ l → (l:ℕ∞) ≤ N →
          Integrable (rtil N (fun j => ρ (U j)) (ρ (V N.toNat)) l) := by
        intro l a b
        unfold rtil
        refine (iρ ⟨U l, a, b⟩).sub ?_
        by_cases h3 : (l:ℕ∞) = N
        · simp only [ite_eq_left h3, hN l h3]; exact iρ ⟨V l, a, h3⟩
        · simp only [ite_eq_right h3]; exact integrable_zero _ _ _
      refine rows_D hL (T := fun j => T (U j)) (fun l a b => iT ⟨U l, a, b⟩) iR ?_ ?_ h1 h2
      · intro i a b
        have h3 := (h ⟨U i, a, b⟩).1
        induction N using ENat.recTopCoe with
        | top =>
          refine ((summable_sp (f := fun j => ∫ x, |conv (B α (U i) j) (ρ j) x|)).1 h3).congr fun j => ?_
          rw [spc_top]
          have e1 : rtil ⊤ (fun j => ρ (U j)) (ρ (V (⊤:ℕ∞).toNat)) (j+1) = ρ (U (j+1)) :=
            funext fun y => by
              unfold rtil; rw [ite_eq_right (ENat.natCast_ne_top _), sub_zero]
          unfold rowF
          simp only [ite_eq_left (show ((j+1:ℕ):ℕ∞) ≤ ⊤ from le_top), e1]
          rfl
        | coe J =>
          refine summable_of_ne_finset_zero (s := Finset.range J) fun j hj => ?_
          have h4 : ¬ ((j+1:ℕ):ℕ∞) ≤ (J:ℕ∞) := fun h => by
            have h5 : j + 1 ≤ J := by exact_mod_cast h
            have h6 : J ≤ j := by simpa using hj
            omega
          unfold rowF
          simp only [ite_eq_right h4, abs_zero, integral_zero]
      · intro i a b
        filter_upwards [(h ⟨U i, a, b⟩).2] with x hx
        have h3 := (hasSum_rowF hL a b (g := ρ) (fun j => LL.of_int (iρ j)) (fun _ => 1) x _).1
          ((hone _ x _).1 hx)
        rw [show rtil N (fun j => ρ (U j)) (ρ (V N.toNat)) = _ from funext fun l => funext fun y => e l y]
        exact h3
  · rintro ⟨hT, heq⟩
    have hN : ∀ l : ℕ, (l:ℕ∞) = N → N.toNat = l := fun l hl => by rw [← hl]; rfl
    have C : Competitor α N (fun j => T (U j)) (fun j => ρ (U j)) (ρ (V N.toNat)) := by
      refine ⟨fun j a b => iT ⟨U j, a, b⟩, fun j a b => iρ ⟨U j, a, b⟩, fun j hj => ?_,
        fun j a b => h0 ⟨U j, a, b⟩, fun j hj => ?_, heq⟩
      · rw [hN j hj]; exact iρ ⟨V j, mV j hj, hj⟩
      · rw [hN j hj]
        filter_upwards [h0 ⟨V j, mV j hj, hj⟩, hT j hj] with x a1 a2
        exact ⟨a1.1, a1.2.trans a2.le⟩
    have main : ∀ (i : ℕ) (a : 1 ≤ i) (b : (i:ℕ∞) ≤ N), ∀ᵐ x,
        HasSum (fun j : Sp N => conv (B α (U i) j) (ρ j) x) ((U i).a α x - (U i).sg α * T (U i) x) := by
      intro i a b
      filter_upwards [heq i a b] with x hx
      have h3 := C.hasSum_D hL a b x
      have h4 : Tst α N (holes N (fun j => T (U j)) (fun j => ρ (U j)) (ρ (V N.toNat))) i x = T (U i) x :=
        hx.symm
      rw [h4] at h3
      refine (hasSum_sp (f := fun j => conv (B α (U i) j) (ρ j) x)).2 ?_
      unfold Competitor.termD at h3
      have hm : (U i).mem N := ⟨a, b⟩
      refine (congrArg (HasSum · _) (spc_congr (fun j c d => ?_) (fun j c d => ?_))).mpr h3
      · rw [BR_fun_symm]
      · rw [conv_minus_right hL d hm, BR_fun_symm, hN j d]
    have hs : ∀ i : Sp N, Summable fun j : Sp N => ∫ x, |conv (B α i j) (ρ j) x| := by
      intro i
      by_cases hN' : N = ⊤
      · subst hN'
        obtain ⟨i, hi⟩ := i
        cases i with
        | V i => exact absurd hi.2 (ENat.natCast_ne_top i)
        | U i =>
          refine (summable_sp (f := fun j => ∫ x, |conv (B α (U i) j) (ρ j) x|)).2 ?_
          rw [spc_top]
          exact (C.summable_D hL hi.1).2.1.congr fun j => by rw [BR_fun_symm]
      · exact summable_fin' hL hN' _
    rintro ⟨i, hi⟩
    refine ⟨hs _, ?_⟩
    cases i with
    | U i => exact main i hi.1 hi.2
    | V i =>
      filter_upwards [main i hi.1 hi.2.le, hT i hi.2] with x a1 a2
      refine (hone _ x _).2 ((hasSum_minus hL hi.2 ρ (fun _ => 1) x _).2 ((hone _ x _).1 ?_))
      have e1 : -((V i).a α x - (V i).sg α * T (V i) x) = (U i).a α x - (U i).sg α * T (U i) x := by
        rw [a_minus (hL.last i hi.2.symm).2, a2]; simp only [sg]; ring
      change HasSum _ (-((V i).a α x - (V i).sg α * T (V i) x))
      rw [e1]
      exact a1

#print axioms densities_iff
end XXZ.AnnalsGibbs.TBA.Plane
end
