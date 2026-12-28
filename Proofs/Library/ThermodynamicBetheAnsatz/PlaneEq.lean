import AnnalsGibbs.ClaudeTBAPlaneL1

/-!
The equilibrium densities as a competitor, the equality criterion in (4.34), and the
subgradient inequality for P that it gives.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Equilibrium -/

/-- The total densities T_j at equilibrium. -/
def TE (α b z : ℝ) (j : ℕ) (x : ℝ) : ℝ := (tot α b z j).fn x

/-- The densities ρ_j = T_j θ̄_j of the ordinary and + species at equilibrium. -/
def rhoE (N : ℕ∞) (α b z : ℝ) (j : ℕ) (x : ℝ) : ℝ := (tot α b z j).fn x * thE N α b z j x

/-- The density ρ_- = T θ̄_- of the terminal row at equilibrium. -/
def tauE (N : ℕ∞) (α b z : ℝ) (x : ℝ) : ℝ :=
  (tot α b z N.toNat).fn x * thm α z N.toNat (lE α b z N.toNat x)

theorem inv_one_add_exp (t : ℝ) : 0 < (1 + Real.exp t)⁻¹ ∧ (1 + Real.exp t)⁻¹ < 1 := by
  have h := Real.exp_pos t
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩

theorem thE_mem (N : ℕ∞) (α b z : ℝ) (j : ℕ) (x : ℝ) :
    0 < thE N α b z j x ∧ thE N α b z j x < 1 := by
  unfold thE thp
  split_ifs <;> exact inv_one_add_exp _

theorem thm_mem (α z : ℝ) (j : ℕ) (t : ℝ) : 0 < thm α z j t ∧ thm α z j t < 1 := inv_one_add_exp _

theorem continuous_thE (N : ℕ∞) (α b z : ℝ) (j : ℕ) : Continuous (thE N α b z j) := by
  have h1 : ∀ {f : ℝ → ℝ}, Continuous f → Continuous fun x => (1 + Real.exp (f x))⁻¹ := fun hf =>
    (continuous_const.add (Real.continuous_exp.comp hf)).inv₀ fun x =>
      (add_pos one_pos (Real.exp_pos _)).ne'
  have h2 : Continuous (lE α b z j) := map_continuous _
  unfold thE thp
  split_ifs
  · exact h1 (h2.sub continuous_const)
  · exact h1 h2

theorem continuous_thm (α b z : ℝ) (j : ℕ) : Continuous fun x => thm α z j (lE α b z j x) := by
  have h2 : Continuous (lE α b z j) := map_continuous _
  unfold thm
  exact (continuous_const.add (Real.continuous_exp.comp (h2.neg.sub continuous_const))).inv₀
    fun x => (add_pos one_pos (Real.exp_pos _)).ne'

variable {α : ℝ} {N : ℕ∞}

theorem bm_of_mem {f : ℝ → ℝ} (hc : Continuous f) (h : ∀ x, 0 < f x ∧ f x < 1) : BM f :=
  ⟨hc.measurable, 1, fun x => by rw [Real.norm_of_nonneg (h x).1.le]; exact (h x).2.le⟩

/-- H = T - ρ₊ + ρ₋ at equilibrium. -/
theorem holes_eq (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    holes N (TE α b z) (rhoE N α b z) (tauE N α b z) j x = (hole α b z j).fn x := by
  have hN := hL.eq_len
  have h3 := (planeSol hL.pos hL.le_half b z).hole j h1 (hN ▸ h2) x
  rw [h3]
  change _ = qP α z j (lE α b z j x) * (tot α b z j).fn x
  unfold holes TE rhoE tauE qP
  by_cases h4 : (j:ℕ∞) = N
  · have hd := (hL.last j h4.symm).2
    have h5 : N.toNat = j := by rw [← h4]; rfl
    have h6 : thE N α b z j x = thp α z j (lE α b z j x) := ite_eq_left h4
    rw [ite_eq_left h4, ite_eq_left hd, h5, h6]; ring
  · have hd : (row α j).d ≠ 0 := (hL.d_pos j h1 (lt_of_le_of_ne h2 h4)).ne'
    have h6 : thE N α b z j x = (1 + Real.exp (lE α b z j x))⁻¹ := ite_eq_right h4
    have hp : 1 + Real.exp (lE α b z j x) ≠ 0 := by positivity
    rw [ite_eq_right h4, ite_eq_right hd, h6]
    field_simp
    ring

/-- The equilibrium densities are admissible. -/
theorem eqComp (hL : IsLen α N) (b z : ℝ) :
    Competitor α N (TE α b z) (rhoE N α b z) (tauE N α b z) where
  int_T j _ _ := (tot α b z j).integrable
  int_ρ j _ _ := mul_bdd_int (tot α b z j).integrable
    (bm_of_mem (continuous_thE N α b z j) (thE_mem N α b z j))
  int_τ j _ := mul_bdd_int (tot α b z N.toNat).integrable
    (bm_of_mem (continuous_thm α b z N.toNat) fun _ => thm_mem _ _ _ _)
  ρ_mem j _ _ := Eventually.of_forall fun x => by
    have h1 := tot_nonneg hL.pos hL.le_half b z j x
    have h2 := thE_mem N α b z j x
    exact ⟨mul_nonneg h1 h2.1.le, mul_le_of_le_one_right h1 h2.2.le⟩
  τ_mem j h := Eventually.of_forall fun x => by
    have h1 := tot_nonneg hL.pos hL.le_half b z j x
    have h2 := thm_mem α z j (lE α b z j x)
    have h5 : N.toNat = j := by rw [← h]; rfl
    unfold tauE TE
    rw [h5]
    exact ⟨mul_nonneg h1 h2.1.le, mul_le_of_le_one_right h1 h2.2.le⟩
  eq j h1 h2 := Eventually.of_forall fun x => by
    have hN := hL.eq_len
    have h3 := (planeSol hL.pos hL.le_half b z).lin j h1 (hN ▸ h2) x
    rw [← hN] at h3
    refine h3.trans (congrArg _ ?_)
    unfold KPt
    rw [KP_congr (h := fun i y => (row α i).σ * (hole α b z i).fn y)
      (h' := fun i y => (row α i).σ * holes N (TE α b z) (rhoE N α b z) (tauE N α b z) i y)
      (fun i h4 h5 y => by rw [holes_eq hL b z h4 h5 y]) h1 h2 x]

/-! ### Fillings determine the densities -/

/-- q_j at equilibrium. -/
def qE (α b z : ℝ) (j : ℕ) : ℝ →ᵇ ℝ := flB (wt_wt α j z) (dev α b z j).fn

theorem qE_apply (α b z : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    qE α b z j x = qP α z j (lE α b z j x) := by
  rw [qP_eq α z hj, lE_apply, add_sub_cancel_left]; rfl

namespace Competitor
variable {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

theorem holes_of_fill (hL : IsLen α N) (b z : ℝ)
    (hf : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, ρ j x = T j x * thE N α b z j x ∧
        ((j:ℕ∞) = N → τ x = T j x * thm α z j (lE α b z j x))) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) : holes N T ρ τ j =ᵐ[volume] fun x => qP α z j (lE α b z j x) * T j x := by
  filter_upwards [hf j h1 h2] with x hx
  unfold holes qP
  by_cases h4 : (j:ℕ∞) = N
  · have hd := (hL.last j h4.symm).2
    have h6 : thE N α b z j x = thp α z j (lE α b z j x) := ite_eq_left h4
    rw [ite_eq_left h4, ite_eq_left hd, hx.1, hx.2 h4, h6]; ring
  · have hd : (row α j).d ≠ 0 := (hL.d_pos j h1 (lt_of_le_of_ne h2 h4)).ne'
    have h6 : thE N α b z j x = (1 + Real.exp (lE α b z j x))⁻¹ := ite_eq_right h4
    have hp : 1 + Real.exp (lE α b z j x) ≠ 0 := by positivity
    rw [ite_eq_right h4, ite_eq_right hd, hx.1, h6]
    field_simp
    ring

/-- A competitor on a finite table with holes q T solves the equations almost everywhere. -/
theorem solAE {J : ℕ} (hL : IsLen α J) (b z : ℝ) (C : Competitor α J T ρ τ)
    (hH : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) →
      holes J T ρ τ j =ᵐ[volume] fun x => qP α z j (lE α b z j x) * T j x) :
    PlaneSolAE α J b z (fun j => lE α b z j) T (holes J T ρ τ) where
  l_mem j _ _ := by
    have e : (fun x => lE α b z j x - lP0 α z j) = (dev α b z j).fn := funext fun x => by
      rw [lE_apply, add_sub_cancel_left]
    rw [e]
    exact LL.of_bdd _
  T_mem j h1 h2 := LL.of_one (memLp_one_iff_integrable.2 (C.int_T j h1 h2))
  nl j h1 h2 := Eventually.of_forall fun x => by
    have hN := hL.eq_len
    have h3 := (planeSol hL.pos hL.le_half b z).nl j h1 (hN ▸ h2) x
    rw [← hN] at h3
    exact h3
  lin := C.eq
  hole := hH

/-- The equilibrium fillings determine the total densities. -/
theorem densities (hL : IsLen α N) (b z : ℝ) (C : Competitor α N T ρ τ)
    (hf : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, ρ j x = T j x * thE N α b z j x ∧
        ((j:ℕ∞) = N → τ x = T j x * thm α z j (lE α b z j x))) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) : T j =ᵐ[volume] TE α b z j := by
  have hH : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N →
      holes N T ρ τ j =ᵐ[volume] fun x => qP α z j (lE α b z j x) * T j x := fun j h1 h2 =>
    holes_of_fill hL b z hf h1 h2
  have hH' : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → holes N (TE α b z) (rhoE N α b z) (tauE N α b z) j
      =ᵐ[volume] fun x => qP α z j (lE α b z j x) * TE α b z j x := fun j h1 h2 =>
    Eventually.of_forall fun x => by
      have hN := hL.eq_len
      rw [holes_eq hL b z h1 h2 x]
      exact (planeSol hL.pos hL.le_half b z).hole j h1 (hN ▸ h2) x
  induction N using ENat.recTopCoe with
  | top =>
    have hi := hL.isInf
    refine C.unique_inf hL (eqComp hL b z) (q := qE α b z) (fun i x => fl_nonneg (wt_wt α i z) _)
      (fun i x => fl_le_one (wt_wt α i z) (hi.wt₂_zero hL.le_half i z) _) (fun i h3 => ?_) (fun i h3 => ?_) h1
    · filter_upwards [hH i h3 le_top] with x hx; rw [hx, qE_apply α b z h3]
    · filter_upwards [hH' i h3 le_top] with x hx; rw [hx, qE_apply α b z h3]
  | coe J =>
    have h3 : j ≤ J := by exact_mod_cast h2
    have a1 := (hL.complete.unique (C.solAE hL b z hH) h1 h3).2.1
    have a2 := (hL.complete.unique ((eqComp hL b z).solAE hL b z hH') h1 h3).2.1
    exact a1.trans a2.symm

/-- Equality in (4.34) holds precisely at equilibrium. -/
theorem eq_iff (hL : IsLen α N) (b z : ℝ) (hz : N = ⊤ → z ≤ 0) (C : Competitor α N T ρ τ) :
    entS N T ρ τ - b * enS α N ρ τ + z * (nuS α N ρ τ - 1/2) = Pr α b z ↔
      ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → T j =ᵐ[volume] TE α b z j ∧
        ρ j =ᵐ[volume] rhoE N α b z j ∧ ((j:ℕ∞) = N → τ =ᵐ[volume] tauE N α b z) := by
  rw [C.eq_iff_fill hL b z hz]
  constructor
  · intro hf j h1 h2
    have hT := C.densities hL b z hf h1 h2
    refine ⟨hT, ?_, fun h3 => ?_⟩
    · filter_upwards [hT, hf j h1 h2] with x h4 h5
      rw [h5.1, h4]; rfl
    · have h6 : N.toNat = j := by rw [← h3]; rfl
      filter_upwards [hT, hf j h1 h2] with x h4 h5
      rw [h5.2 h3, h4]; unfold tauE TE; rw [h6]
  · intro h j h1 h2
    obtain ⟨a1, a2, a3⟩ := h j h1 h2
    by_cases h3 : (j:ℕ∞) = N
    · have h6 : N.toNat = j := by rw [← h3]; rfl
      filter_upwards [a1, a2, a3 h3] with x h4 h5 h7
      refine ⟨by rw [h4, h5]; rfl, fun _ => ?_⟩
      rw [h4, h7]; unfold tauE TE; rw [h6]
    · filter_upwards [a1, a2] with x h4 h5
      exact ⟨by rw [h4, h5]; rfl, fun h => absurd h h3⟩

end Competitor

/-! ### Equilibrium values -/

/-- The particle number ν at equilibrium. -/
def nuE (N : ℕ∞) (α b z : ℝ) : ℝ := nuS α N (rhoE N α b z) (tauE N α b z)

/-- The energy e at equilibrium. -/
def enE (N : ℕ∞) (α b z : ℝ) : ℝ := enS α N (rhoE N α b z) (tauE N α b z)

/-- The entropy S_YY at equilibrium. -/
def entE (N : ℕ∞) (α b z : ℝ) : ℝ := entS N (TE α b z) (rhoE N α b z) (tauE N α b z)

/-- P = S_YY - b e + z (ν - 1/2). -/
theorem Pr_eq_equilibrium (hL : IsLen α N) (b z : ℝ) (hz : N = ⊤ → z ≤ 0) :
    entE N α b z - b * enE N α b z + z * (nuE N α b z - 1/2) = Pr α b z :=
  ((eqComp hL b z).eq_iff hL b z hz).2 fun _ _ _ =>
    ⟨EventuallyEq.rfl, EventuallyEq.rfl, fun _ => EventuallyEq.rfl⟩

/-- The equilibrium at (b, z) as a competitor at (b', z'). -/
theorem Pr_subgradient (hL : IsLen α N) (b z b' z' : ℝ) (hz : N = ⊤ → z ≤ 0) :
    Pr α b z - (b' - b) * enE N α b z + (z' - z) * (nuE N α b z - 1/2) ≤ Pr α b' z' := by
  have h1 := Pr_eq_equilibrium hL b z hz
  have h2 := (eqComp hL b z).le_Pr hL b' z'
  change entE N α b z - b' * enE N α b z + z' * (nuE N α b z - 1/2) ≤ _ at h2
  linarith

/-- (4.33) at equilibrium. -/
theorem enE_eq (hL : IsLen α N) (b z : ℝ) : enE N α b z =
    eStar α - 4 * π * Real.sin (π * α) * conv (sP α) (hole α b z 1).fn 0 := by
  have h1 := ((eqComp hL b z).energy_eq hL).2
  have h2 : (1:ℕ∞) ≤ N := by
    induction N using ENat.recTopCoe with
    | top => exact le_top
    | coe J => exact_mod_cast (hL.last J rfl).1
  have h3 : holes N (TE α b z) (rhoE N α b z) (tauE N α b z) 1 = (hole α b z 1).fn :=
    funext fun x => holes_eq hL b z le_rfl (by exact_mod_cast h2) x
  rw [h3] at h1
  exact h1

#print axioms Competitor.eq_iff
#print axioms Pr_subgradient
#print axioms enE_eq
end XXZ.AnnalsGibbs.TBA.Plane
end
