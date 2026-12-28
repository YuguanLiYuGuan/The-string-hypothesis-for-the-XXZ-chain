import AnnalsGibbs.ClaudeTBAMainE2
import AnnalsGibbs.ClaudeTBAScatS

/-!
The easy plane, 0 < α ≤ 1/2: the pressure P, the densities ρ_j of the recorded types and the functionals ν', e', S'_YY of
08_easyplane.tex, l. 156-161 and 335-361, as explicit formulas.

The rows j = 1, 2, … are the stages of Definition 1.1, `pair α j` = (u_j, A_j, σ_j, v_j, B_j), c_j = B_j, d_j = A_j - B_j.
The recorded types are `entry α j` for the numbers j with `Listed α j`; in the last row J, d_J = 0, the types + and - have the
numbers J and J + 1.  Densities ρ_j are indexed by the types, so ρ_+ = ρ_J and ρ_- = ρ_{J+1}.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Classical

namespace XXZ.AnnalsGibbs.TBA.Main
open Plane

/-! ### The pressure and the densities of the recorded types -/

/-- e_* = 4π sin(πα) (s_α * K_{1-α})(0); (s_α * f)(0) = ∫ s_α(y)f(y)dy since s_α is even. -/
def eStarP (α : ℝ) : ℝ := 4*π*Real.sin (π*α) * ∫ y, sK α y * KK₀ (1-α) y

/-- (4.27): P = (s_α * h_1)(0) - b e_* for a solution l of (4.22) at α, b, z. -/
def pressP (α b z : ℝ) (l : ℕ → ℝ → ℝ) : ℝ := (∫ y, sK α y * hP₀ α z 1 (l 1 y)) - b * eStarP α

/-- The total density of the j-th recorded type: T_j; the types J and J+1 of the last row J share T_J. -/
def totP (α : ℝ) (T : ℕ → ℝ → ℝ) (j : ℕ) : ℝ → ℝ := if Reached α j then T j else T (j-1)

/-- The filling ϑ_j of the j-th recorded type: 1/(1+e^{l_j}) in an ordinary row, and (4.23), ϑ_+ and ϑ_-, for the types J and
J+1 of the last row. -/
def fillP (α z : ℝ) (l : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if Reached α j then (if (pair α j).B < (pair α j).A then (1 + Real.exp (l j x))⁻¹ else thetaP α z 1 j (l j x))
  else thetaP α z (-1) (j-1) (l (j-1) x)

/-- The density ρ_j = T_jϑ_j of the j-th recorded type. -/
def rhoP (α z : ℝ) (l T : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ := totP α T j x * fillP α z l j x

/-- H_j = T_j - ρ_j in an ordinary row and H_J = T_J - ρ_J + ρ_{J+1} in the last row. -/
def holeP (α : ℝ) (T ρ : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  T j x - ρ j x + if (pair α j).B < (pair α j).A then 0 else ρ (j+1) x

/-- The competitors of 08_easyplane.tex, l. 336-338: integrable densities with 0 ≤ ρ_j ≤ T_j for every recorded type, and
T = e₁s_α + 𝒦ᵀH. -/
structure CompetesP (α : ℝ) (T ρ : ℕ → ℝ → ℝ) : Prop where
  int_T : ∀ j, 1 ≤ j → Reached α j → Integrable (T j)
  int_ρ : ∀ j, Listed α j → Integrable (ρ j)
  mem : ∀ j, Listed α j → ∀ᵐ x, 0 ≤ ρ j x ∧ ρ j x ≤ totP α T j x
  eq : ∀ j, 1 ≤ j → Reached α j → ∀ᵐ x, T j x =
    (if j = 1 then sK α x else 0) + (pair α j).σ * KopP α (fun i y => (pair α i).σ * holeP α T ρ i y) j x

/-- ν' = Σ_j u_j ∫ρ_j over the recorded types. -/
def numP (α : ℝ) (ρ : ℕ → ℝ → ℝ) : ℝ := ∑' j : {j // Listed α j}, (entry α j).u * ∫ x, ρ j x

/-- (4.33): e' = 4π sin(πα) Σ_j σ_j ∫K_{A_j}ρ_j over the recorded types. -/
def enerP (α : ℝ) (ρ : ℕ → ℝ → ℝ) : ℝ :=
  4*π*Real.sin (π*α) * ∑' j : {j // Listed α j}, (entry α j).σ * ∫ x, KK₀ (entry α j).A x * ρ j x

/-- H₂(v) = -v log v - (1-v) log(1-v), with 0 log 0 = 0. -/
def H2P (v : ℝ) : ℝ := -v * Real.log v - (1-v) * Real.log (1-v)

/-- S'_YY = Σ_j ∫T_jH₂(ρ_j/T_j) over the recorded types. -/
def entrP (α : ℝ) (T ρ : ℕ → ℝ → ℝ) : ℝ := ∑' j : {j // Listed α j}, ∫ x, totP α T j x * H2P (ρ j x / totP α T j x)

/-! ### Comparison with the library -/

theorem sK_neg (c x : ℝ) : sK c (-x) = sK c x := by unfold sK; rw [neg_div, Real.cosh_neg]

theorem conv_zero (c : ℝ) (f : ℝ → ℝ) : Plane.conv (sP c) f 0 = ∫ y, sK c y * f y := by
  unfold Plane.conv
  exact integral_congr_ae (Eventually.of_forall fun y => by
    change sK c (0 - y) * f y = _
    rw [zero_sub, sK_neg])

theorem eStarP_eq (α : ℝ) : eStarP α = eStar α := by unfold eStarP eStar; rw [conv_zero]; rfl

theorem H2P_eq (v : ℝ) : H2P v = Real.binEntropy v := by
  unfold H2P; rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring

theorem sum_Icc_shift (f : ℕ → ℝ) (t : ℕ) : ∑ j ∈ Finset.range t, f (j+1) = ∑ i ∈ Finset.Icc 1 t, f i := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

section Compare
variable {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2)

/-- ρ_- as a function: the density of the last recorded type. -/
def lastP (α : ℝ) (ρ : ℕ → ℝ → ℝ) : ℝ → ℝ := ρ ((len α).toNat + 1)

include h0 h

theorem listed_reached {j : ℕ} (hj : 1 ≤ j) (hr : Reached α j) : Listed α j := ⟨hj, fun i h1 h2 => hr i h1 (by omega)⟩

theorem spd_kind {j : ℕ} (hj : Listed α j) (ρ : ℕ → ℝ → ℝ) : spd ρ (lastP α ρ) (kind α j) = ρ j := by
  have h1 := listed_mem h0 h hj
  unfold kind at h1 ⊢
  split_ifs with hr
  · rfl
  · rw [ite_eq_right hr] at h1
    have h2 : ((j-1 : ℕ) : ℕ∞) = len α := h1.2
    have h3 : 1 ≤ j - 1 := h1.1
    change ρ ((len α).toNat + 1) = ρ j
    rw [← h2, ENat.toNat_natCast]
    congr 1; omega

theorem hasSum_listed {F : Species → ℝ} {S : ℝ} : HasSum (fun j : {j // Listed α j} => F (kind α j)) S ↔
    HasSum (spc (len α) (fun j => F (.U j)) (fun j => F (.V j))) S := by
  rw [← hasSum_sp]
  exact (listEquiv h0 h).hasSum_iff (f := fun i : Sp (len α) => F i.1)

theorem tsum_listed {F : Species → ℝ} (hF : Summable (spc (len α) (fun j => F (.U j)) (fun j => F (.V j)))) :
    ∑' j : {j // Listed α j}, F (kind α j) = ∑' j, spc (len α) (fun j => F (.U j)) (fun j => F (.V j)) j :=
  ((hasSum_listed h0 h).2 hF.hasSum).tsum_eq

theorem row_iff {j : ℕ} (hj : 1 ≤ j) (hr : Reached α j) :
    ((pair α j).B < (pair α j).A ↔ ¬ (j:ℕ∞) = len α) := by
  have h1 := (reached_iff h0 h j).1 hr
  rw [(lt_iff_row (isLen_len h0 h) hj h1).2]
  exact ⟨fun h => h.ne, fun h => lt_of_le_of_ne h1 h⟩

theorem holeP_eq {j : ℕ} (hj : 1 ≤ j) (hr : Reached α j) (T ρ : ℕ → ℝ → ℝ) :
    holeP α T ρ j = Plane.holes (len α) T ρ (lastP α ρ) j := by
  funext x
  unfold holeP Plane.holes
  by_cases h1 : (pair α j).B < (pair α j).A
  · rw [ite_eq_left h1, ite_eq_right ((row_iff h0 h hj hr).1 h1)]
  · have h2 : (j:ℕ∞) = len α := not_not.1 fun h2 => h1 ((row_iff h0 h hj hr).2 h2)
    rw [ite_eq_right h1, ite_eq_left h2]
    unfold lastP
    rw [← h2, ENat.toNat_natCast]

theorem totP_eq {j : ℕ} (hj : Listed α j) (T : ℕ → ℝ → ℝ) : totP α T j = T (kind α j).idx := by
  unfold totP kind; split_ifs <;> rfl

theorem last_cases {j : ℕ} (hj : (j:ℕ∞) = len α) :
    1 ≤ j ∧ Listed α j ∧ Listed α (j+1) ∧ ¬ Reached α (j+1) ∧ lastP α = fun ρ => ρ (j+1) := by
  have h1 : 1 ≤ j := by
    have := (isLen_len h0 h).one_le
    rw [← hj] at this
    exact_mod_cast this
  have h2 : Reached α j := (reached_iff h0 h j).2 hj.le
  refine ⟨h1, listed_reached h0 h h1 h2, ⟨Nat.succ_pos j, by rwa [Nat.add_sub_cancel]⟩, fun h3 => ?_, ?_⟩
  · have h4 := (reached_iff h0 h (j+1)).1 h3
    rw [← hj] at h4
    have : j + 1 ≤ j := by exact_mod_cast h4
    omega
  · funext ρ; unfold lastP; rw [← hj, ENat.toNat_natCast]

theorem competesP_iff {T ρ : ℕ → ℝ → ℝ} : CompetesP α T ρ ↔ Plane.Competitor α (len α) T ρ (lastP α ρ) := by
  have hL := isLen_len h0 h
  have hr : ∀ {j : ℕ}, (j:ℕ∞) ≤ len α → Reached α j := fun {j} hj => (reached_iff h0 h j).2 hj
  have key : ∀ (j : ℕ), 1 ≤ j → (j:ℕ∞) ≤ len α → ∀ x, (if j = 1 then sK α x else 0) +
      (pair α j).σ * KopP α (fun i y => (pair α i).σ * holeP α T ρ i y) j x =
        (if j = 1 then sP α x else 0) + KPt α (len α) (Plane.holes (len α) T ρ (lastP α ρ)) j x := fun j h1 h2 x => by
    have k2 := KP_congr' hL h1 h2 (h := fun i y => (pair α i).σ * holeP α T ρ i y)
      (h' := fun i y => (row α i).σ * Plane.holes (len α) T ρ (lastP α ρ) i y)
      (fun i h3 h4 => by rw [(pair_eq α i h3).2.2.1, holeP_eq h0 h h3 (hr h4)]) x
    unfold KPt
    rw [KopP_eq hL h1 h2, (pair_eq α j h1).2.2.1, k2, sK_eq]
  constructor
  · intro C
    refine ⟨fun j h1 h2 => C.int_T j h1 (hr h2), fun j h1 h2 => C.int_ρ j (listed_reached h0 h h1 (hr h2)), fun j h1 => ?_,
      fun j h1 h2 => ?_, fun j h1 => ?_, fun j h1 h2 => ?_⟩
    · obtain ⟨-, -, a3, -, a5⟩ := last_cases h0 h h1
      rw [a5]; exact C.int_ρ _ a3
    · have := C.mem j (listed_reached h0 h h1 (hr h2))
      unfold totP at this
      rwa [ite_eq_left (hr h2)] at this
    · obtain ⟨-, -, a3, a4, a5⟩ := last_cases h0 h h1
      have := C.mem _ a3
      unfold totP at this
      rw [ite_eq_right a4, Nat.add_sub_cancel] at this
      rw [a5]; exact this
    · filter_upwards [C.eq j h1 (hr h2)] with x hx
      rw [hx, key j h1 h2]
  · intro C
    refine ⟨fun j h1 h2 => C.int_T j h1 ((reached_iff h0 h j).1 h2), fun j hj => ?_, fun j hj => ?_, fun j h1 h2 => ?_⟩
    · by_cases h2 : Reached α j
      · exact C.int_ρ j hj.1 ((reached_iff h0 h j).1 h2)
      · have h3 := listed_mem h0 h hj
        unfold kind at h3
        rw [ite_eq_right h2] at h3
        obtain ⟨-, -, -, -, a5⟩ := last_cases h0 h h3.2
        have h4 := C.int_τ _ h3.2
        have h5 : j - 1 + 1 = j := by have := hj.1; omega
        rwa [a5, h5] at h4
    · by_cases h2 : Reached α j
      · unfold totP
        rw [ite_eq_left h2]
        exact C.ρ_mem j hj.1 ((reached_iff h0 h j).1 h2)
      · have h3 := listed_mem h0 h hj
        unfold kind at h3
        rw [ite_eq_right h2] at h3
        obtain ⟨-, -, -, -, a5⟩ := last_cases h0 h h3.2
        have h4 := C.τ_mem _ h3.2
        have h5 : j - 1 + 1 = j := by have := hj.1; omega
        unfold totP
        rw [ite_eq_right h2]
        rwa [a5, h5] at h4
    · have h3 := (reached_iff h0 h j).1 h2
      filter_upwards [C.eq j h1 h3] with x hx
      rw [hx, key j h1 h3]

/-! ### The equilibrium solution -/

variable {b z : ℝ} {l T H : ℕ → ℝ → ℝ}

theorem pressP_eq (hS : Equil α b z l T H) : pressP α b z l = Pr α b z := by
  have hL := isLen_len h0 h
  rw [Pr_eq, conv_zero, ← eStarP_eq]
  unfold pressP
  rw [(hS.eq_lib h0 h le_rfl hL.one_le).1, hP₀_eq hL le_rfl hL.one_le]
  simp only [hE_apply α b z le_rfl, lE_apply]

theorem rhoP_eq (hS : Equil α b z l T H) {j : ℕ} (hj : Listed α j) :
    rhoP α z l T j = spd (rhoE (len α) α b z) (tauE (len α) α b z) (kind α j) := by
  funext x
  unfold rhoP totP fillP kind
  by_cases hr : Reached α j
  · have h1 := (reached_iff h0 h j).1 hr
    obtain ⟨e1, e2, -⟩ := hS.eq_lib h0 h hj.1 h1
    rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left hr, e1, e2, (thetaP_eq hj.1 _ _).1]
    change _ = TE α b z j x * thE (len α) α b z j x
    unfold thE
    by_cases h2 : (pair α j).B < (pair α j).A
    · rw [ite_eq_left h2, ite_eq_right ((row_iff h0 h hj.1 hr).1 h2)]
    · rw [ite_eq_right h2, ite_eq_left (not_not.1 fun h3 => h2 ((row_iff h0 h hj.1 hr).2 h3))]
  · have h1 := listed_mem h0 h hj
    unfold kind at h1
    rw [ite_eq_right hr] at h1
    have h2 : ((j-1 : ℕ) : ℕ∞) = len α := h1.2
    obtain ⟨e1, e2, -⟩ := hS.eq_lib h0 h h1.1 h2.le
    rw [ite_eq_right hr, ite_eq_right hr, ite_eq_right hr, e1, e2, (thetaP_eq h1.1 _ _).2]
    change _ = (tot α b z (len α).toNat).fn x * thm α z (len α).toNat (lE α b z (len α).toNat x)
    rw [← h2, ENat.toNat_natCast]
    rfl

/-- The sums over the recorded types for a competitor. -/
theorem sums_eq {T ρ : ℕ → ℝ → ℝ} (C : CompetesP α T ρ) :
    (Summable (fun j : {j // Listed α j} => (entry α j).u * ∫ x, ρ j x) ∧ numP α ρ = nuS α (len α) ρ (lastP α ρ)) ∧
    (Summable (fun j : {j // Listed α j} => (entry α j).σ * ∫ x, KK₀ (entry α j).A x * ρ j x) ∧
      enerP α ρ = enS α (len α) ρ (lastP α ρ)) ∧
    Summable (fun j : {j // Listed α j} => ∫ x, totP α T j x * H2P (ρ j x / totP α T j x)) ∧
      entrP α T ρ = entS (len α) T ρ (lastP α ρ) := by
  have hL := isLen_len h0 h
  have hC := (competesP_iff h0 h).1 C
  let F1 : Species → ℝ := fun i => i.len α * ∫ x, spd ρ (lastP α ρ) i x
  let F2 : Species → ℝ := fun i => i.sg α * ∫ x, KK (i.wid α) x * spd ρ (lastP α ρ) i x
  let F3 : Species → ℝ := fun i => ∫ x, ent (T i.idx x) (spd ρ (lastP α ρ) i x)
  have e1 : (fun j : {j // Listed α j} => (entry α j).u * ∫ x, ρ j x) =
      fun j : {j // Listed α j} => F1 (kind α j) := funext fun j => by
    change _ = ((kind α j).len α : ℝ) * ∫ x, spd ρ (lastP α ρ) (kind α j) x
    rw [spd_kind h0 h j.2, (entry_eq j.2).1]
  have e2 : (fun j : {j // Listed α j} => (entry α j).σ * ∫ x, KK₀ (entry α j).A x * ρ j x) =
      fun j : {j // Listed α j} => F2 (kind α j) := funext fun j => by
      change _ = (kind α j).sg α * ∫ x, KK ((kind α j).wid α) x * spd ρ (lastP α ρ) (kind α j) x
      rw [spd_kind h0 h j.2, (entry_eq j.2).2.1, (entry_eq j.2).2.2]; rfl
  have e3 : (fun j : {j // Listed α j} => ∫ x, totP α T j x * H2P (ρ j x / totP α T j x)) =
      fun j : {j // Listed α j} => F3 (kind α j) := funext fun j => by
      change _ = ∫ x, T (kind α j).idx x * Real.binEntropy (spd ρ (lastP α ρ) (kind α j) x / T (kind α j).idx x)
      rw [spd_kind h0 h j.2, totP_eq h0 h j.2]
      simp only [H2P_eq]
  have s1 := hC.summable_nu hL
  have s2 := (hC.energy_eq hL).1
  have s3 := (hC.identity hL 0 0).1
  have t1 : Summable (spc (len α) (fun j => F1 (.U j)) fun j => F1 (.V j)) := s1
  have t2 : Summable (spc (len α) (fun j => F2 (.U j)) fun j => F2 (.V j)) := s2
  have t3 : Summable (spc (len α) (fun j => F3 (.U j)) fun j => F3 (.V j)) := s3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [e1]; exact ⟨_, (hasSum_listed h0 h).2 t1.hasSum⟩
  · unfold numP; rw [e1]; exact tsum_listed h0 h t1
  · rw [e2]; exact ⟨_, (hasSum_listed h0 h).2 t2.hasSum⟩
  · unfold enerP; rw [e2]; exact congrArg (4*π*Real.sin (π*α) * ·) (tsum_listed h0 h t2)
  · rw [e3]; exact ⟨_, (hasSum_listed h0 h).2 t3.hasSum⟩
  · unfold entrP; rw [e3]; exact tsum_listed h0 h t3

/-- The densities of the solution are a competitor, and its functionals are those of the library. -/
theorem equil_functionals (hS : Equil α b z l T H) : CompetesP α T (rhoP α z l T) ∧
    numP α (rhoP α z l T) = nuE (len α) α b z ∧ enerP α (rhoP α z l T) = enE (len α) α b z ∧
    entrP α T (rhoP α z l T) = entE (len α) α b z ∧
    (∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → T j = TE α b z j ∧ rhoP α z l T j = rhoE (len α) α b z j) ∧
    ∀ j : ℕ, (j:ℕ∞) = len α → rhoP α z l T (j+1) = tauE (len α) α b z := by
  have hL := isLen_len h0 h
  have hr : ∀ {j : ℕ}, (j:ℕ∞) ≤ len α → Reached α j := fun {j} hj => (reached_iff h0 h j).2 hj
  have e1 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → T j = TE α b z j := fun j h1 h2 => (hS.eq_lib h0 h h1 h2).2.1
  have e2 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → rhoP α z l T j = rhoE (len α) α b z j := fun j h1 h2 => by
    rw [rhoP_eq h0 h hS (listed_reached h0 h h1 (hr h2))]
    unfold kind; rw [ite_eq_left (hr h2)]; rfl
  have e3 : ∀ j : ℕ, (j:ℕ∞) = len α → rhoP α z l T (j+1) = tauE (len α) α b z := fun j h1 => by
    obtain ⟨-, -, a3, a4, -⟩ := last_cases h0 h h1
    rw [rhoP_eq h0 h hS a3]
    unfold kind; rw [ite_eq_right a4]; rfl
  have e4 : ∀ j : ℕ, (j:ℕ∞) = len α → lastP α (rhoP α z l T) = tauE (len α) α b z := fun j h1 => by
    rw [(last_cases h0 h h1).2.2.2.2]; exact e3 j h1
  have C : CompetesP α T (rhoP α z l T) := (competesP_iff h0 h).2 (by
    have A := eqComp hL b z
    refine ⟨fun j h1 h2 => ?_, fun j h1 h2 => ?_, fun j h1 => ?_, fun j h1 h2 => ?_, fun j h1 => ?_, fun j h1 h2 => ?_⟩
    · rw [e1 j h1 h2]; exact A.int_T j h1 h2
    · rw [e2 j h1 h2]; exact A.int_ρ j h1 h2
    · rw [e4 j h1]; exact A.int_τ j h1
    · rw [e1 j h1 h2, e2 j h1 h2]; exact A.ρ_mem j h1 h2
    · rw [e4 j h1, e1 j (last_cases h0 h h1).1 h1.le]; exact A.τ_mem j h1
    · filter_upwards [A.eq j h1 h2] with x hx
      rw [e1 j h1 h2, hx]
      refine congrArg _ (KPt_ae (fun i h3 h4 => Eventually.of_forall fun y => ?_) h1 h2 x)
      unfold Plane.holes
      rw [e1 i h3 h4, e2 i h3 h4]
      by_cases h5 : (i:ℕ∞) = len α
      · rw [ite_eq_left h5, ite_eq_left h5, e4 i h5]
      · rw [ite_eq_right h5, ite_eq_right h5])
  obtain ⟨⟨-, s2⟩, ⟨-, s4⟩, -, s6⟩ := sums_eq h0 h C
  refine ⟨C, ?_, ?_, ?_, fun j h1 h2 => ⟨e1 j h1 h2, e2 j h1 h2⟩, e3⟩
  · rw [s2]; unfold nuE nuS
    rw [spc_congr (fun j h1 h2 => by rw [e2 j h1 h2]) fun j _ h2 => by rw [e4 j h2]]
  · rw [s4]; unfold enE enS
    rw [spc_congr (fun j h1 h2 => by rw [e2 j h1 h2]) fun j _ h2 => by rw [e4 j h2]]
  · rw [s6]; unfold entE entS
    rw [spc_congr (fun j h1 h2 => by rw [e1 j h1 h2, e2 j h1 h2]) fun j h1 h2 => by rw [e1 j h1 h2.le, e4 j h2]]

end Compare

#print axioms competesP_iff
#print axioms rhoP_eq
#print axioms sums_eq
#print axioms equil_functionals
end XXZ.AnnalsGibbs.TBA.Main
end
