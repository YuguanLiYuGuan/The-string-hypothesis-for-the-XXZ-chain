import AnnalsGibbs.ClaudeTBAMainG

/-!
Statement file for the equivalence in Theorem 7.1 (thermal/14o_scattering.tex, l. 59-62) at Δ = cos πα, 0 < α ≤ 1/2: in the
function classes of Section 4.4 the equations (7.5), (7.6) are equivalent to the nearest-neighbour equations (4.22), and they
have only the equilibrium densities as solution.  T_i and ρ_i are indexed by the recorded types, so that T_+ = T_J and
T_- = T_{J+1} are two unknown functions in the last row J.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Main
open Plane

/-- ℓ_i in terms of l: ℓ_j = l_j in an ordinary row, and ℓ_+ = l_J - γ, ℓ_- = -l_J - γ with γ = (u_J+v_J)z/2 for the types J and
J+1 of the last row, since ϑ_± = (1 + e^{±l_J-γ})⁻¹ by (4.23). -/
def ellOf (α z : ℝ) (l : ℕ → ℝ) (i : ℕ) : ℝ :=
  if Reached α i then (if (pair α i).B < (pair α i).A then l i else l i - ((pair α i).u + (pair α i).v : ℕ) * z / 2)
  else -l (i-1) - ((pair α (i-1)).u + (pair α (i-1)).v : ℕ) * z / 2

/-- l_j in terms of ℓ: ℓ_j in an ordinary row and ℓ_+ + γ with γ = (u_J+v_J)z/2 in the last row. -/
def rowOf (α z : ℝ) (ℓ : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ℓ j x + if (pair α j).B < (pair α j).A then 0 else ((pair α j).u + (pair α j).v : ℕ) * z / 2

/-! ### Comparison with the library -/

/-- A family over the types as a family over the species of the library. -/
def onSp (f : ℕ → ℝ → ℝ) : Species → ℝ → ℝ
  | .U j => f j
  | .V j => f (j+1)

variable {α : ℝ}

theorem onSp_kind (f : ℕ → ℝ → ℝ) {j : ℕ} (hj : Listed α j) : onSp f (kind α j) = f j := by
  unfold kind
  split_ifs
  · rfl
  · change f (j - 1 + 1) = f j
    rw [Nat.sub_add_cancel hj.1]

section Compare
variable (h0 : 0 < α) (h : α ≤ 1/2)
include h0 h

theorem forall_types {P : Sp (len α) → Prop} :
    (∀ i, P i) ↔ ∀ j (hj : Listed α j), P ⟨kind α j, listed_mem h0 h hj⟩ :=
  ⟨fun k j hj => k _, fun k i => by
    obtain ⟨j, rfl⟩ := (listEquiv h0 h).surjective i
    exact k j.1 j.2⟩

theorem ell0_eq (z : ℝ) {j : ℕ} (hj : Listed α j) : ell0 (len α) α z (kind α j) = ellOf α z (l0P α z) j := by
  have hL := isLen_len h0 h
  have h1 := listed_mem h0 h hj
  unfold ellOf
  unfold kind at h1 ⊢
  split_ifs at h1 ⊢ with hr h2 h2
  · change lP0 α z j - (if (j:ℕ∞) = len α then (row α j).gam z else 0) = _
    rw [ite_eq_right ((row_iff h0 h hj.1 hr).1 h2), sub_zero, l0P_eq hL h1.1 h1.2]
  · change lP0 α z j - (if (j:ℕ∞) = len α then (row α j).gam z else 0) = _
    unfold Step.gam
    rw [ite_eq_left (not_not.1 fun h3 => h2 ((row_iff h0 h hj.1 hr).2 h3)), l0P_eq hL h1.1 h1.2,
      (pair_eq α j hj.1).1, (pair_eq α j hj.1).2.2.2.1]
  · change -lP0 α z (j-1) - (row α (j-1)).gam z = _
    unfold Step.gam
    rw [l0P_eq hL h1.1 h1.2.le, (pair_eq α (j-1) h1.1).1, (pair_eq α (j-1) h1.1).2.2.2.1]

theorem ellD_kind (T ρ : ℕ → ℝ → ℝ) {j : ℕ} (hj : Listed α j) : ellD (onSp T) (onSp ρ) (kind α j) = ellP T ρ j := by
  funext x; unfold ellD ellP; rw [onSp_kind T hj, onSp_kind ρ hj]

theorem lOf_eq (z : ℝ) (T ρ : ℕ → ℝ → ℝ) {j : ℕ} (hj : 1 ≤ j) (hr : Reached α j) :
    lOf (len α) α z (ellD (onSp T) (onSp ρ)) j = rowOf α z (ellP T ρ) j := by
  funext x
  have e1 : ellD (onSp T) (onSp ρ) (.U j) = ellP T ρ j := rfl
  unfold lOf rowOf
  rw [e1]
  by_cases h2 : (pair α j).B < (pair α j).A
  · rw [ite_eq_left h2, ite_eq_right ((row_iff h0 h hj hr).1 h2)]
  · rw [ite_eq_right h2, ite_eq_left (not_not.1 fun h3 => h2 ((row_iff h0 h hj hr).2 h3))]
    unfold Step.gam
    rw [(pair_eq α j hj).1, (pair_eq α j hj).2.2.2.1]

/-- The last row of a finite list. -/
theorem stops_iff {J : ℕ} : StopsAt α J ↔ (J:ℕ∞) = len α := by
  rw [stopsAt_iff h0 h J]
  constructor
  · intro hC; exact (hC.isLen).eq_len
  · intro hJ
    have hL := isLen_len h0 h
    rw [← hJ] at hL
    exact hL.complete

variable {z : ℝ} {T ρ : ℕ → ℝ → ℝ}

theorem class_types (iT : ∀ i, Listed α i → Integrable (T i)) (iρ : ∀ i, Listed α i → Integrable (ρ i))
    (hgrow : ∃ C, ∀ i, Listed α i → ∀ᵐ x, |ellP T ρ i x - ellOf α z (l0P α z) i| ≤ C) :
    PotClass (len α) α z (ellD (onSp T) (onSp ρ)) := by
  refine ⟨(forall_types h0 h).2 fun j hj => ?_, ?_⟩
  · change AEStronglyMeasurable (ellD (onSp T) (onSp ρ) (kind α j)) volume
    rw [ellD_kind h0 h T ρ hj]
    have h1 := (iT j hj).aestronglyMeasurable.aemeasurable
    have h2 := (iρ j hj).aestronglyMeasurable.aemeasurable
    exact (Real.measurable_log.comp_aemeasurable ((h1.sub h2).div h2)).aestronglyMeasurable
  · obtain ⟨C, hC⟩ := hgrow
    refine ⟨C, (forall_types h0 h).2 fun j hj => ?_⟩
    change ∀ᵐ x, |ellD (onSp T) (onSp ρ) (kind α j) x - ell0 (len α) α z (kind α j)| ≤ C
    rw [ellD_kind h0 h T ρ hj, ell0_eq h0 h z hj]
    exact hC j hj

theorem eq_75 {i : ℕ} (hi : Listed α i) (x : ℝ) :
    HasSum (fun j : Sp (len α) => Plane.conv (Species.B α (kind α i) j) (onSp ρ j) x)
      (Species.a α (kind α i) x - (kind α i).sg α * onSp T (kind α i) x) ↔
    (Summable fun j : {j // Listed α j} => scatConv α i j (ρ j) x) ∧
      (entry α i).σ * T i x = scatOne α i x - ∑' j : {j // Listed α j}, scatConv α i j (ρ j) x := by
  rw [← hasSum_types h0 h (F := fun j : {j // Listed α j} => scatConv α i j (ρ j) x)
    fun j => by simp only [scatConv_eq hi j.2, ← onSp_kind ρ j.2]; rfl, onSp_kind T hi, ← scatOne_eq hi, (entry_eq hi).2.2]
  refine ⟨fun k => ⟨k.summable, by rw [k.tsum_eq]; ring⟩, fun k => ?_⟩
  have := k.1.hasSum
  rwa [show ∑' j : {j // Listed α j}, scatConv α i j (ρ j) x = scatOne α i x - (kind α i).sg α * T i x by linarith [k.2]] at this

theorem eq_76 (b : ℝ) {i : ℕ} (hi : Listed α i) (x : ℝ) :
    HasSum (fun j : Sp (len α) => j.1.sg α * Plane.conv (Species.B α (kind α i) j)
        (fun y => Real.log (1 + Real.exp (-ellD (onSp T) (onSp ρ) j y))) x)
      (ellD (onSp T) (onSp ρ) (kind α i) x -
        (4 * π * b * Real.sin (π * α) * Species.a α (kind α i) x - z * (kind α i).len α)) ↔
    (Summable fun j : {j // Listed α j} => (entry α j).σ * scatConv α i j (softP T ρ j) x) ∧
      ellP T ρ i x = 4 * π * b * Real.sin (π * α) * scatOne α i x - z * (entry α i).u +
        ∑' j : {j // Listed α j}, (entry α j).σ * scatConv α i j (softP T ρ j) x := by
  rw [← hasSum_types h0 h (F := fun j : {j // Listed α j} => (entry α j).σ * scatConv α i j (softP T ρ j) x)
    fun j => by
      have e : (fun y => Real.log (1 + Real.exp (-ellD (onSp T) (onSp ρ) (kind α j) y))) = softP T ρ j := by
        rw [ellD_kind h0 h T ρ j.2]; rfl
      simp only [scatConv_eq hi j.2, ← e, (entry_eq j.2).2.2]; rfl, ellD_kind h0 h T ρ hi, ← scatOne_eq hi, (entry_eq hi).1]
  refine ⟨fun k => ⟨k.summable, by rw [k.tsum_eq]; ring⟩, fun k => ?_⟩
  have := k.1.hasSum
  rwa [show ∑' j : {j // Listed α j}, (entry α j).σ * scatConv α i j (softP T ρ j) x =
    ellP T ρ i x - (4 * π * b * Real.sin (π * α) * scatOne α i x - z * (kind α i).len α) by linarith [k.2]] at this

/-- The equations of row j of 𝒦ᵀ in terms of the functions indexed by the types. -/
theorem row_43 {j : ℕ} (hj : 1 ≤ j) (hr : Reached α j) (x : ℝ) :
    KPt α (len α) (Plane.holes (len α) (fun j => onSp T (.U j)) (fun j => onSp ρ (.U j)) (onSp ρ (.V (len α).toNat))) j x =
      (pair α j).σ * KopP α (fun i y => (pair α i).σ * holeP α T ρ i y) j x := by
  have hL := isLen_len h0 h
  have h2 := (reached_iff h0 h j).1 hr
  have k2 := KP_congr' hL hj h2 (h := fun i y => (pair α i).σ * holeP α T ρ i y)
    (h' := fun i y => (row α i).σ * Plane.holes (len α) T ρ (lastP α ρ) i y)
    (fun i h3 h4 => by rw [(pair_eq α i h3).2.2.1, holeP_eq h0 h h3 ((reached_iff h0 h i).2 h4)]) x
  unfold KPt
  rw [KopP_eq hL hj h2, (pair_eq α j hj).2.2.1, k2]
  rfl

theorem row_42 {j : ℕ} (hj : 1 ≤ j) (hr : Reached α j) (x : ℝ) :
    KP α (len α) (fun i y => hP α z i (lOf (len α) α z (ellD (onSp T) (onSp ρ)) i y)) j x =
      KopP α (fun i y => hP₀ α z i (rowOf α z (ellP T ρ) i y)) j x := by
  have hL := isLen_len h0 h
  have h2 := (reached_iff h0 h j).1 hr
  rw [KopP_eq hL hj h2]
  exact KP_congr' hL hj h2 (fun i h3 h4 => by
    rw [hP₀_eq hL h3 h4, lOf_eq h0 h z T ρ h3 ((reached_iff h0 h i).2 h4)]) x

end Compare

/-! ### Theorem 7.1, the equivalence -/

/-- For the equilibrium densities ℓ_i = l_i in an ordinary row and ℓ_± = ±l_J - γ in the last row; in particular
sup_i ‖ℓ_i - ℓ_i⁰‖_∞ < ∞. -/
theorem equilibrium_potentials (h0 : 0 < α) (h : α ≤ 1/2) {b z : ℝ} {l T H : ℕ → ℝ → ℝ} (hS : Equil α b z l T H) :
    (∀ i, Listed α i → ∀ x, ellP (totP α T) (rhoP α z l T) i x = ellOf α z (fun j => l j x) i) ∧
      ∃ C, ∀ i, Listed α i → ∀ x, |ellP (totP α T) (rhoP α z l T) i x - ellOf α z (l0P α z) i| ≤ C := by
  have e : ∀ i, Listed α i → ∀ x, ellP (totP α T) (rhoP α z l T) i x = ellOf α z (fun j => l j x) i := fun i hi x => by
    have hT : 0 < totP α T i x := by
      rw [totP_lib h0 h hS hi]
      exact (rS_pos (isLen_len h0 h) b z ⟨kind α i, listed_mem h0 h hi⟩ x).1.trans
        (rS_pos (isLen_len h0 h) b z ⟨kind α i, listed_mem h0 h hi⟩ x).2
    unfold ellP rhoP fillP ellOf thetaP
    split_ifs with hr h2
    · exact log_fill hT _
    · rw [log_fill hT, one_mul]
    · rw [log_fill hT, neg_one_mul]
  refine ⟨e, ?_⟩
  obtain ⟨C, hC⟩ := hS.bdd
  refine ⟨C, fun i hi x => ?_⟩
  rw [e i hi x]
  unfold ellOf
  split_ifs with hr h2
  · exact hC i hi.1 hr x
  · rw [sub_sub_sub_cancel_right]; exact hC i hi.1 hr x
  · have h3 : 1 ≤ i - 1 := by
      by_contra h4
      exact hr fun k h5 h6 => absurd h6 (by have := hi.1; omega)
    rw [sub_sub_sub_cancel_right, neg_sub_neg, abs_sub_comm]
    exact hC (i-1) h3 hi.2 x

/-- **Theorem 7.1** (thm:coupled, thermal/14o_scattering.tex, l. 59-62) at Δ = cos πα, 0 < α ≤ 1/2, the equivalence.
Let z ≤ 0 and let T_i, ρ_i be integrable, 0 < ρ_i < T_i almost everywhere, with sup_i ‖ℓ_i - ℓ_i⁰‖_∞ < ∞, where ℓ_i⁰ are the
constants of the solution at b = 0.  Then
(7.5) for all types i, with convergence in L¹, holds if and only if T_+ = T_- in the last row and T = e₁s_α + 𝒦ᵀH, and
(7.6) for all types i holds if and only if ℓ_+ + ℓ_- = -(u_J+v_J)z in the last row and l = 4πb sin(πα)e₁s_α + 𝒦h(l).
The equations hold for almost every x. -/
theorem thm_7_1_equivalence_easyPlane (h0 : 0 < α) (h : α ≤ 1/2) {b z : ℝ} (hz : z ≤ 0) {T ρ : ℕ → ℝ → ℝ}
    (iT : ∀ i, Listed α i → Integrable (T i)) (iρ : ∀ i, Listed α i → Integrable (ρ i))
    (hpos : ∀ i, Listed α i → ∀ᵐ x, 0 < ρ i x ∧ ρ i x < T i x)
    (hgrow : ∃ C, ∀ i, Listed α i → ∀ᵐ x, |ellP T ρ i x - ellOf α z (l0P α z) i| ≤ C) :
    ((∀ i, Listed α i → (Summable fun j : {j // Listed α j} => ∫ x, |scatConv α i j (ρ j) x|) ∧
        ∀ᵐ x, (Summable fun j : {j // Listed α j} => scatConv α i j (ρ j) x) ∧
          (entry α i).σ * T i x = scatOne α i x - ∑' j : {j // Listed α j}, scatConv α i j (ρ j) x) ↔
      (∀ J, StopsAt α J → ∀ᵐ x, T (J+1) x = T J x) ∧
        ∀ j, 1 ≤ j → Reached α j → ∀ᵐ x, T j x = (if j = 1 then sK α x else 0) +
          (pair α j).σ * KopP α (fun i y => (pair α i).σ * holeP α T ρ i y) j x) ∧
    ((∀ i, Listed α i → ∀ᵐ x, (Summable fun j : {j // Listed α j} => (entry α j).σ * scatConv α i j (softP T ρ j) x) ∧
        ellP T ρ i x = 4 * π * b * Real.sin (π * α) * scatOne α i x - z * (entry α i).u +
          ∑' j : {j // Listed α j}, (entry α j).σ * scatConv α i j (softP T ρ j) x) ↔
      (∀ J, StopsAt α J → ∀ᵐ x, ellP T ρ J x + ellP T ρ (J+1) x = -((((pair α J).u + (pair α J).v : ℕ) : ℝ) * z)) ∧
        ∀ j, 1 ≤ j → Reached α j → ∀ᵐ x, rowOf α z (ellP T ρ) j x =
          (if j = 1 then 4 * π * b * Real.sin (π * α) * sK α x else 0) +
            KopP α (fun i y => hP₀ α z i (rowOf α z (ellP T ρ) i y)) j x) := by
  have S := scattering (isLen_len h0 h) b hz
  have hc := class_types h0 h iT iρ hgrow
  have k1 := S.density_iff (onSp T) (onSp ρ)
    ((forall_types h0 h).2 fun j hj => by change Integrable (onSp T (kind α j)); rw [onSp_kind T hj]; exact iT j hj)
    ((forall_types h0 h).2 fun j hj => by change Integrable (onSp ρ (kind α j)); rw [onSp_kind ρ hj]; exact iρ j hj)
    ((forall_types h0 h).2 fun j hj => by
      change ∀ᵐ x, 0 ≤ onSp ρ (kind α j) x ∧ onSp ρ (kind α j) x ≤ onSp T (kind α j) x
      rw [onSp_kind T hj, onSp_kind ρ hj]
      exact (hpos j hj).mono fun x hx => ⟨hx.1.le, hx.2.le⟩)
  have k2 := S.potential_iff _ hc
  refine ⟨?_, ?_⟩
  · refine Iff.trans ?_ (k1.trans ?_)
    · rw [forall_types h0 h]
      refine forall₂_congr fun i hi => and_congr ?_ ?_
      · exact summable_types h0 h (G := fun j => ∫ x, |Plane.conv (Species.B α (kind α i) j) (onSp ρ j) x|)
          fun j => by simp only [scatConv_eq hi j.2, ← onSp_kind ρ j.2]; rfl
      · exact Filter.eventually_congr (Eventually.of_forall fun x => (eq_75 h0 h hi x).symm)
    · refine and_congr ⟨fun k J hJ => k J ((stops_iff h0 h).1 hJ), fun k J hJ => k J ((stops_iff h0 h).2 hJ)⟩ ?_
      refine forall₂_congr fun j hj => ?_
      rw [← reached_iff h0 h j]
      refine forall_congr' fun hr => Filter.eventually_congr (Eventually.of_forall fun x => ?_)
      rw [row_43 h0 h hj hr]; exact Iff.rfl
  · refine Iff.trans ?_ (k2.trans ?_)
    · rw [forall_types h0 h]
      refine forall₂_congr fun i hi => Filter.eventually_congr (Eventually.of_forall fun x => (eq_76 h0 h b hi x).symm)
    · refine and_congr ?_ ?_
      · refine forall_congr' fun J => ?_
        rw [stops_iff h0 h]
        refine forall_congr' fun hJ => Filter.eventually_congr (Eventually.of_forall fun x => ?_)
        have h1 := (last_cases h0 h hJ).1
        rw [(pair_eq α J h1).1, (pair_eq α J h1).2.2.2.1, Nat.cast_add]; exact Iff.rfl
      · refine forall₂_congr fun j hj => ?_
        rw [← reached_iff h0 h j]
        refine forall_congr' fun hr => Filter.eventually_congr (Eventually.of_forall fun x => ?_)
        rw [row_42 h0 h hj hr, lOf_eq h0 h z T ρ hj hr]; exact Iff.rfl

/-- **Theorem 7.1** at Δ = cos πα, 0 < α ≤ 1/2, uniqueness.  In the class of `thm_7_1_equivalence_easyPlane` the equations (7.5),
with convergence in L¹, and (7.6) hold almost everywhere if and only if T_i and ρ_i are, for every type i, almost everywhere equal
to the equilibrium densities. -/
theorem thm_7_1_unique_easyPlane (h0 : 0 < α) (h : α ≤ 1/2) {b z : ℝ} (hz : z ≤ 0) {l₀ T₀ H₀ : ℕ → ℝ → ℝ}
    (hS : Equil α b z l₀ T₀ H₀) {T ρ : ℕ → ℝ → ℝ}
    (iT : ∀ i, Listed α i → Integrable (T i)) (iρ : ∀ i, Listed α i → Integrable (ρ i))
    (hpos : ∀ i, Listed α i → ∀ᵐ x, 0 < ρ i x ∧ ρ i x < T i x)
    (hgrow : ∃ C, ∀ i, Listed α i → ∀ᵐ x, |ellP T ρ i x - ellOf α z (l0P α z) i| ≤ C) :
    (∀ i, Listed α i → (Summable fun j : {j // Listed α j} => ∫ x, |scatConv α i j (ρ j) x|) ∧
      (∀ᵐ x, (Summable fun j : {j // Listed α j} => scatConv α i j (ρ j) x) ∧
        (entry α i).σ * T i x = scatOne α i x - ∑' j : {j // Listed α j}, scatConv α i j (ρ j) x) ∧
      ∀ᵐ x, (Summable fun j : {j // Listed α j} => (entry α j).σ * scatConv α i j (softP T ρ j) x) ∧
        ellP T ρ i x = 4 * π * b * Real.sin (π * α) * scatOne α i x - z * (entry α i).u +
          ∑' j : {j // Listed α j}, (entry α j).σ * scatConv α i j (softP T ρ j) x) ↔
    ∀ i, Listed α i → ∀ᵐ x, T i x = totP α T₀ i x ∧ ρ i x = rhoP α z l₀ T₀ i x := by
  have S := scattering (isLen_len h0 h) b hz
  have hc := class_types h0 h iT iρ hgrow
  have k1 := S.solution (onSp T) (onSp ρ)
    ((forall_types h0 h).2 fun j hj => by change Integrable (onSp T (kind α j)); rw [onSp_kind T hj]; exact iT j hj)
    ((forall_types h0 h).2 fun j hj => by change Integrable (onSp ρ (kind α j)); rw [onSp_kind ρ hj]; exact iρ j hj)
    ((forall_types h0 h).2 fun j hj => by
      change ∀ᵐ x, 0 < onSp ρ (kind α j) x ∧ onSp ρ (kind α j) x < onSp T (kind α j) x
      rw [onSp_kind T hj, onSp_kind ρ hj]; exact hpos j hj) hc
  refine Iff.trans ?_ (k1.trans ?_)
  · rw [forall_types h0 h]
    refine forall₂_congr fun i hi => and_congr ?_ (and_congr ?_ ?_)
    · exact summable_types h0 h (G := fun j => ∫ x, |Plane.conv (Species.B α (kind α i) j) (onSp ρ j) x|)
        fun j => by simp only [scatConv_eq hi j.2, ← onSp_kind ρ j.2]; rfl
    · exact Filter.eventually_congr (Eventually.of_forall fun x => (eq_75 h0 h hi x).symm)
    · exact Filter.eventually_congr (Eventually.of_forall fun x => (eq_76 h0 h b hi x).symm)
  · rw [forall_types h0 h]
    refine forall₂_congr fun i hi => ?_
    change onSp T (kind α i) =ᵐ[volume] TS α b z (kind α i) ∧ onSp ρ (kind α i) =ᵐ[volume] rS (len α) α b z (kind α i) ↔ _
    rw [onSp_kind T hi, onSp_kind ρ hi, ← totP_lib h0 h hS hi, ← rhoP_lib h0 h hS hi]
    exact eventually_and.symm

#print axioms equilibrium_potentials
#print axioms thm_7_1_equivalence_easyPlane
#print axioms thm_7_1_unique_easyPlane
end XXZ.AnnalsGibbs.TBA.Main
end
