import Bridge.Turn

/-!
Theorem A(i), (ii) for the finite chains, 1/2 < α < 1.

By `Turn.lean` the chain at Δ = cos πα and b is the chain at cos π(1-α) and -b in a rotated basis, and the root w corresponds to
iπ - w.  The limit measure is therefore the image of the string measure at (1-α, -b, z), and this image is the measure (1.6) with
the lengths, angles and densities of Definition 1.1 at α (01_statement.tex:103-107).  The premises are those of `Final.lean` at
(1-α, -b, z).  At rational angles the eigenvectors and Baxter polynomials are those of 02_spectrum.tex:268-284: the images of the
prescribed ones at 1-α (`Turned`).

Main results: `theoremA_irrational_large`, `theoremA_rational_large`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rows
open Axis Ang Plane Seg Lim
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Rellich Frame Values Coeff Fixed)
open XXZ.StringsIX (Prob.large Prob.fail)
open XXZ.StringsIX.Resonance.Opp XXZ.StringsIX.Resonance.Opp.Absolute
open XXZ.StringsIX.LineMeasures.Cylinder (Base embed)
open XXZ.StringsIX.LineMeasures (Rows.model Rows.row)
open XXZ.AnnalsGibbs.Gibbs.Bond (pressure)
open XXZ.StringsIX.Resonance.Model (uniformBulk)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Convergence of the root measures -/

section Weak
variable {per : Bool} {t a g t₀ a₀ g₀ t₁ a₁ g₁ b ν : ℝ} {σ : FiniteMeasure (OnePoint ℂ)}

/-- If at every length L the frame G is the rotation of G₀ or of G₁ and the root measures of these converge at -b, those of G
converge at b to the image of the limit under w ↦ iπ - w. -/
theorem weak_of_turn {G : General.Frames per t a g} {G₀ : General.Frames per t₀ a₀ g₀} {G₁ : General.Frames per t₁ a₁ g₁}
    (h : ∀ L, (∀ k, Turn G₀ G L k) ∨ ∀ k, Turn G₁ G L k) (h₀ : Weak ν (-b) σ G₀) (h₁ : Weak ν (-b) σ G₁) :
    Weak ν b (σ.map turnS) G := by
  intro m hm hn U hU
  have hV : (fun ρ : FiniteMeasure (OnePoint ℂ) => ρ.map turnS) ⁻¹' U ∈ 𝓝 σ :=
    (FiniteMeasure.continuous_map turnS.continuous).tendsto σ hU
  have e₀ : Tendsto (Prob.fail (sectorW G₀ m hm (-b)) (roots G₀ ⁻¹' ((fun ρ => ρ.map turnS) ⁻¹' U))) atTop (𝓝 0) :=
    h₀ m hm hn hV
  have e₁ : Tendsto (Prob.fail (sectorW G₁ m hm (-b)) (roots G₁ ⁻¹' ((fun ρ => ρ.map turnS) ⁻¹' U))) atTop (𝓝 0) :=
    h₁ m hm hn hV
  change Tendsto (Prob.fail (sectorW G m hm b) (roots G ⁻¹' U)) atTop (𝓝 0)
  refine squeeze_zero' (Eventually.of_forall fun L => ?_) ?_ (by simpa only [add_zero] using e₀.add e₁)
  · rw [fail_single]; exact (sectorLoss_unit G _ _ L (m L)).1
  · filter_upwards [eventually_gt_atTop 0] with L hL
    rw [fail_single, fail_single, fail_single]
    rcases h L with h | h
    · rw [(h (m L)).loss hL b U]
      exact le_add_of_nonneg_right (sectorLoss_unit G₁ _ _ L (m L)).1
    · rw [(h (m L)).loss hL b U]
      exact le_add_of_nonneg_left (sectorLoss_unit G₀ _ _ L (m L)).1

theorem twist_step (a : ℝ) : Q.twist (a + π) = -Q.twist a := by
  have h := Q.Generic.ABA.Limit.Negative.twist_length a 1
  rw [Nat.cast_one, mul_one, pow_one, mul_neg_one] at h
  exact h

/-- The twist a - πL is a or a + π modulo 2π. -/
theorem twist_cases (a : ℝ) (L : ℕ) : Q.twist a = Q.twist (a - π * L) ∨ Q.twist (a + π) = Q.twist (a - π * L) := by
  have h := Q.Generic.ABA.Limit.Negative.twist_length (a - π * L) L
  rw [sub_add_cancel] at h
  rcases Nat.even_or_odd L with hL | hL
  · left; rw [h, hL.neg_one_pow, mul_one]
  · right; rw [twist_step, h, hL.neg_one_pow, mul_neg_one, neg_neg]

theorem weak_turn_open {G : General.Frames false t a g} (ht : t₀ = π - t)
    (H : ∀ G₀ : General.Frames false t₀ (-a) (-g), Weak ν (-b) σ G₀) : Weak ν b (σ.map turnS) G := by
  obtain ⟨G₀, h⟩ := turn_open G ht rfl rfl
  exact weak_of_turn (fun L => Or.inl fun k => (h L k).symm) (H G₀) (H G₀)

theorem weak_turn_twisted {P : General.Frames true t a 0} (ht : t₀ = π - t)
    (H : ∀ (a₀ : ℝ) (P₀ : General.Frames true t₀ a₀ 0), Weak ν (-b) σ P₀) : Weak ν b (σ.map turnS) P := by
  obtain ⟨P₀, h₀⟩ := turn_twisted P ht a
  obtain ⟨P₁, h₁⟩ := turn_twisted P ht (a + π)
  refine weak_of_turn (fun L => ?_) (H _ P₀) (H _ P₁)
  rcases twist_cases a L with h | h
  · exact Or.inl fun k => (h₀ L h k).symm
  · exact Or.inr fun k => (h₁ L h k).symm
end Weak

/-! ### The measure (1.6) for 0 < α < 1 -/

section Target
variable {α b z : ℝ}

/-- The phase of the member 0 of a string of the species i of Definition 1.1 at α: the members have the phases
φ_i + (2k-1-l_i)πα = startR α i + k·2πα, 1 ≤ k ≤ l_i. -/
def startR (α : ℝ) (i : Sp (rowsR α)) : Circ := ((phaseR α i.1 - (lenR α i.1 + 1) * (π*α) : ℝ) : Circ)

/-- The length of the species i of Definition 1.1 at α. -/
abbrev lengR (α : ℝ) (i : Sp (rowsR α)) : ℕ := lenR α i.1

/-- The centre measure ρ_i(x)dx of the species i with the densities of Definition 1.1 at (α,b,z). -/
abbrev centR (α b z : ℝ) (i : Sp (rowsR α)) : Measure Base := rowM (spd (rhoR α b z) (tauR α b z) i.1)

theorem startR_member (i : Sp (rowsR α)) {k : ℕ} (hk : k < lengR α i) :
    startR α i + (k+1) • stepS α = ((angleR α i.1 (k+1) : ℝ) : Circ) := by
  rw [angleR_eq i.1 (Nat.succ_pos k) hk]
  unfold startR stepS
  rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add]
  congr 1
  rw [nsmul_eq_mul]
  push_cast
  ring

/-- A string measure in the two notations. -/
theorem strT_rows {I : Type} (l : I → ℕ) (ang : I → ℕ → ℝ) (D : I → ℝ → ℝ) (u : I → Circ) (step : Circ)
    (h : ∀ i k, k < l i → u i + (k+1) • step = ((ang i (k+1) : ℝ) : Circ)) :
    ((Raw.strT volume l (fun i r x => ((x, ((ang i r : ℝ) : Circ)) : ℝ × Circ)) D).map fun p => toSph (Sum.inl (p.2, p.1))) =
      Rows.model embed u step l fun i => rowM (D i) := by
  have hm : Measurable fun p : ℝ × Circ => toSph (Sum.inl (p.2, p.1)) := toSph_meas.comp (measurable_inl.comp measurable_swap)
  have hpt : ∀ (i : I) (k : ℕ), Measurable fun x : ℝ => ((x, ((ang i k : ℝ) : Circ)) : ℝ × Circ) := fun i k => by fun_prop
  rw [Asg.strT_map _ _ _ hpt hm]
  unfold Raw.strT Rows.model
  congr 1
  funext i
  unfold Rows.row
  rw [Measure.sum_fintype]
  have e : ∀ k : Fin (l i), (rowM (D i)).map (embed (u i + (k.val+1) • step)) =
      (volume.withDensity fun x => ENNReal.ofReal (D i x)).map fun x => toSph (Sum.inl (((ang i (k.val+1) : ℝ) : Circ), x)) :=
    fun k => by rw [h i k.val k.isLt, row_term]
  rw [Finset.sum_congr rfl fun k _ => e k, Fin.sum_univ_eq_sum_range (fun k => (volume.withDensity fun x =>
    ENNReal.ofReal (D i x)).map fun x => toSph (Sum.inl (((ang i (k+1) : ℝ) : Circ), x))) (l i)]
  refine Finset.sum_nbij' (fun k => k - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro k hk; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [show k - 1 + 1 = k by omega]

/-- The measure (1.6) of Definition 1.1 at (α,b,z), 0 < α < 1, on the sphere. -/
abbrev stringR (α b z : ℝ) : Measure (OnePoint ℂ) := ((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl)).map toSph

theorem stringR_model : stringR α b z = Rows.model embed (startR α) (stepS α) (lengR α) (centR α b z) := by
  have h : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  unfold stringR
  rw [Measure.map_map toSph_meas h]
  exact strT_rows (lengR α) (fun i r => angleR α i.1 r) (fun i => spd (rhoR α b z) (tauR α b z) i.1) (startR α) (stepS α)
    fun i k hk => startR_member i hk

theorem stringR_small (h : α ≤ 1/2) : stringS (len α) α b z = stringR α b z := by
  unfold stringS stringR
  rw [targetE_small h]

/-- 01_statement.tex:103-107 and 02_spectrum.tex:277: the image of the measure at (1-α,-b,z) under w ↦ iπ - w. -/
theorem stringR_turn (h : 1/2 < α) (h1 : α < 1) : (stringR (1-α) (-b) z).map turnS = stringR α b z := by
  have hj : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  have hs : Measurable fun p : ℝ × Circ => (p.1, p.2 + ((π:ℝ) : Circ)) := measurable_fst.prodMk (measurable_snd.add_const _)
  have e1 : (turnS : OnePoint ℂ → OnePoint ℂ) ∘ toSph = toSph ∘ (shiftCyl ∘ negCyl) := funext turnS_toSph
  unfold stringR
  rw [Measure.map_map turnS.continuous.measurable toSph_meas, e1,
    ← Measure.map_map toSph_meas (meas_shiftCyl.comp meas_negCyl), ← Measure.map_map meas_shiftCyl meas_negCyl,
    targetE_neg (by linarith) (by linarith), targetE_reflect h, Measure.map_map meas_shiftCyl hj, Measure.map_map hj hs]
  rfl

theorem lengR_pos (h : 1/2 < α) (i : Sp (rowsR α)) : 0 < lengR α i := by
  have e1 : rowsR α = len (1-α) := ite_eq_right (not_le.2 h)
  have e2 : lengR α i = i.1.len (1-α) := ite_eq_right (not_le.2 h)
  rw [e2]
  exact len_pos (Λ := len (1-α)) ⟨i.1, by rw [← e1]; exact i.2⟩

theorem centR_fin (h : 1/2 < α) (h1 : α < 1) (b z : ℝ) (i : Sp (rowsR α)) : IsFiniteMeasure (centR α b z i) := by
  have hL := isLen_len (α := 1-α) (by linarith) (by linarith)
  have e1 : rowsR α = len (1-α) := ite_eq_right (not_le.2 h)
  have e2 : rhoR α b z = rhoE (len (1-α)) (1-α) (-b) z := ite_eq_right (not_le.2 h)
  have e3 : tauR α b z = tauE (len (1-α)) (1-α) (-b) z := ite_eq_right (not_le.2 h)
  have h2 := rowM_fin hL (eqComp hL (-b) z) ⟨i.1, by rw [← e1]; exact i.2⟩
  unfold centR
  rw [e2, e3]
  exact h2
end Target

/-! ### The prescribed frames at Δ < 0 -/

section Turned
variable {per : Bool} {t a g φ : ℝ} {c : XXZ.StringsIX.Resonance.Model}

/-- At every length the polynomials of G are multiples of Q(iπ - w) with the polynomials Q of prescribed frames at the angle c.t,
and the energies are the negatives (`Turn`; 02_spectrum.tex:268-284).  For periodic ends the twist of the chain at c.t depends on
the parity of L, so there are two of them. -/
def Turned (c : XXZ.StringsIX.Resonance.Model) (G : General.Frames per t a g) : Prop :=
  ∃ (a₀ g₀ a₁ g₁ : ℝ) (G₀ : General.Frames per c.t a₀ g₀) (G₁ : General.Frames per c.t a₁ g₁),
    Preset c G₀ ∧ Preset c G₁ ∧ ∀ L, (∀ k, Turn G₀ G L k) ∨ ∀ k, Turn G₁ G L k

theorem Turn.congr {t' a' g' : ℝ} {G : General.Frames per t a g} {R R' : General.Frames per t' a' g'} {L : ℕ} {k : Fin (L+1)}
    (h : Turn G R L k) (hV : R'.V L k = R.V L k) (hQ : R'.Q L k = R.Q L k) : Turn G R' L k where
  poly i := by rw [hQ]; exact h.poly i
  energy i := by
    rw [← h.energy i]
    change (Gibbs.Bond.FlipIX.diagonalValue (Q.Generic.spinBasis (R'.V L k)) (Gibbs.Bond.reduced (Real.cos t')
      (if per then 0 else a') (if per then 0 else g') (if per then a' else 0) per L) i).re =
        (Gibbs.Bond.FlipIX.diagonalValue (Q.Generic.spinBasis (R.V L k)) (Gibbs.Bond.reduced (Real.cos t')
          (if per then 0 else a') (if per then 0 else g') (if per then a' else 0) per L) i).re
    rw [hV]

/-- One frame from two, according to the length of the chain. -/
theorem glue (S : ℕ → Prop) (R₀ R₁ : General.Frames per t a g) : ∃ R : General.Frames per t a g, ∀ L,
    (S L → ∀ k, R.V L k = R₀.V L k ∧ R.Q L k = R₀.Q L k) ∧ (¬ S L → ∀ k, R.V L k = R₁.V L k ∧ R.Q L k = R₁.Q L k) := by
  have h : ∀ L (k : Fin (L+1)), ∃ (V : Frame L k) (F : Values L k) (q : Coeff L k), Fixed per L k t a g V F q ∧
      (S L → V = R₀.V L k ∧ q = R₀.Q L k) ∧ (¬ S L → V = R₁.V L k ∧ q = R₁.Q L k) := by
    intro L k
    by_cases h : S L
    · exact ⟨_, _, _, R₀.fixed L k, fun _ => ⟨rfl, rfl⟩, fun h' => (h' h).elim⟩
    · exact ⟨_, _, _, R₁.fixed L k, fun h' => (h h').elim, fun _ => ⟨rfl, rfl⟩⟩
  choose V F q h1 h2 h3 using h
  exact ⟨⟨V, F, q, h1⟩, fun L => ⟨fun h k => h2 L k h, fun h k => h3 L k h⟩⟩

/-- Rotated prescribed frames exist for all end fields. -/
theorem exists_turned_open (hr : ∀ L (k : Fin (L+1)), Rellich (XXZ.Sector L k)) (ht : t = π - c.t) (a g : ℝ) :
    ∃ G : General.Frames false t a g, Turned c G := by
  obtain ⟨G₀, h₀⟩ := General.Frames.select hr c.hn false (-a) (-g) c.p c.s c.hs
  obtain ⟨G, h⟩ := turn_open G₀ ht (a' := a) (g' := g) (neg_neg a).symm (neg_neg g).symm
  exact ⟨G, _, _, _, _, G₀, G₀, h₀, h₀, fun L => Or.inl (h L)⟩

/-- Rotated prescribed frames exist for all twists. -/
theorem exists_turned_twisted (hr : ∀ L (k : Fin (L+1)), Rellich (XXZ.Sector L k)) (ht : t = π - c.t) (φ : ℝ) :
    ∃ P : General.Frames true t φ 0, Turned c P := by
  obtain ⟨P₀, h₀⟩ := General.Frames.select hr c.hn true φ 0 c.p c.s c.hs
  obtain ⟨P₁, h₁⟩ := General.Frames.select hr c.hn true (φ + π) 0 c.p c.s c.hs
  obtain ⟨R₀, k₀⟩ := turn_twisted P₀ ht φ
  obtain ⟨R₁, k₁⟩ := turn_twisted P₁ ht φ
  obtain ⟨R, hR⟩ := glue (fun L : ℕ => Q.twist φ = Q.twist (φ - π * L)) R₀ R₁
  refine ⟨R, _, _, _, _, P₀, P₁, h₀, h₁, fun L => ?_⟩
  by_cases e : Q.twist φ = Q.twist (φ - π * L)
  · exact Or.inl fun k => (k₀ L e k).congr ((hR L).1 e k).1 ((hR L).1 e k).2
  · have e' : Q.twist φ = Q.twist (φ + π - π * L) := by
      have h := (twist_cases φ L).resolve_left e
      rw [show φ + π - π * L = φ - π * L + π by ring, twist_step, ← h, twist_step, neg_neg]
    exact Or.inr fun k => (k₁ L e' k).congr ((hR L).2 e k).1 ((hR L).2 e k).2

theorem weak_turned {b ν : ℝ} {σ : FiniteMeasure (OnePoint ℂ)}
    (H : ∀ {a₀ g₀ : ℝ} {G₀ : General.Frames per c.t a₀ g₀}, Preset c G₀ → Weak ν (-b) σ G₀) {G : General.Frames per t a g}
    (hG : Turned c G) : Weak ν b (σ.map turnS) G := by
  obtain ⟨_, _, _, _, G₀, G₁, h₀, h₁, h⟩ := hG
  exact weak_of_turn h (H h₀) (H h₁)
end Turned

/-! ### The theorems -/

section Theorems
variable {α b z ν : ℝ} {J : ℕ} {c : XXZ.StringsIX.Resonance.Model}

theorem cos_turn (α : ℝ) : Real.cos (π * (1-α)) = -Real.cos (π*α) := by
  rw [show π * (1-α) = π - π*α by ring, Real.cos_pi_sub]

/-- p(b,z) at Δ is p(-b,z) at -Δ, so the condition on z is the same for both chains. -/
theorem field_turn : HasDerivAt (pressure (-b) (Real.cos (π * (1-α)))) (ν-1/2) z ↔
    HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z := by
  rw [cos_turn, show pressure (-b) (-Real.cos (π*α)) = pressure b (Real.cos (π*α)) from
    funext fun y => XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_pressure b _ y]

theorem mass_turn (σ : FiniteMeasure (OnePoint ℂ)) :
    (σ.map turnS : Measure (OnePoint ℂ)).real univ = (σ : Measure (OnePoint ℂ)).real univ := by
  rw [measureReal_def, FiniteMeasure.toMeasure_map, Measure.map_apply turnS.continuous.measurable MeasurableSet.univ,
    preimage_univ, ← measureReal_def]

/-- **Theorem A(i), (ii) for the finite chains, Δ = cos πα, 1/2 < α < 1 irrational.**  Let z satisfy p_z(b,z) = ν - 1/2,
0 < ν ≤ 1/2.  The joint eigenvectors and the Baxter polynomials are arbitrary.  The measure σ of (1.6) with the lengths, angles
and densities of Definition 1.1 at (α,b,z) is the limit of the root measures for the open and the periodic chains, and the roots
are assigned to these strings, for all laws with N/L → ν and for the full Gibbs law.  Premises, at the point (1-α,-b,z) only: `hu`
clustering, `hP` p = P near z, `hmid` (P3). -/
theorem theoremA_irrational_large (h : 1/2 < α) (h1 : α < 1) (hi : Irrational α) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) (hu : uniformBulk (-b) z (Real.cos (π * (1-α))))
    (hP : ∀ᶠ y in 𝓝 z, pressure (-b) (Real.cos (π * (1-α))) y = Pr (1-α) (-b) y) (hmid : Mid428 (1-α) ⊤ (-b) z) :
    ∃ σ : FiniteMeasure (OnePoint ℂ), (σ : Measure (OnePoint ℂ)).real univ = ν ∧
      (σ : Measure (OnePoint ℂ)) = Rows.model embed (startR α) (stepS α) (lengR α) (centR α b z) ∧
      ∀ (a g φ : ℝ) (G : General.Frames false (π*α) a g) (P : General.Frames true (π*α) φ 0)
        (F : General.Frames false (π*α) (-a) (-g)) (R : General.Frames true (π*α) (-φ) 0),
          StringLimit (startR α) (stepS α) (lengR α) (centR α b z) b z ν σ G P F R := by
  have h0 : (0:ℝ) < 1 - α := by linarith
  have h12 : 1 - α ≤ 1/2 := by linarith
  have hi' : Irrational (1 - α) := by simpa using hi.natCast_sub 1
  have ht : π * (1-α) = π - π*α := by ring
  have hz' := field_turn.2 hz
  obtain ⟨σ, hm, hs, -⟩ := theoremA_irrational h0 h12 hi' hν hν' hz' hu hP hmid
  have hs' : (σ : Measure (OnePoint ℂ)) = stringS ⊤ (1-α) (-b) z := hs.trans stringS_model.symm
  have key : ∀ {per : Bool} {a g : ℝ} (G : General.Frames per (π * (1-α)) a g), Weak ν (-b) σ G :=
    fun G => weak_irrational h0 h12 hi' hν hν' hz' hu hP hmid hs' G
  have e : ((σ.map turnS : FiniteMeasure (OnePoint ℂ)) : Measure (OnePoint ℂ)) =
      Rows.model embed (startR α) (stepS α) (lengR α) (centR α b z) := by
    rw [FiniteMeasure.toMeasure_map, hs', ← (len_eq_top_iff h0 h12).2 hi', stringR_small h12, stringR_turn h h1, stringR_model]
  have : ∀ i, IsFiniteMeasure (centR α b z i) := centR_fin h h1 b z
  exact ⟨σ.map turnS, (mass_turn σ).trans hm, e, fun a g φ G P F R => limit_of_weak hν hν' hz ((mass_turn σ).trans hm) e
    (lengR_pos h) (weak_turn_open ht fun G₀ => key G₀) (weak_turn_twisted ht fun _ P₀ => key P₀)
    (weak_turn_open ht fun G₀ => key G₀) (weak_turn_twisted ht fun _ P₀ => key P₀)⟩

/-- **Theorem A(i), (ii) for the finite chains, Δ = cos πα, 1/2 < α < 1 rational.**  Let c.t = π(1-α) = πp/s with p, s coprime
(`exists_model`), and let z satisfy p_z(b,z) = ν - 1/2, 0 < ν ≤ 1/2.  The eigenvectors and Baxter polynomials are the images of
the prescribed ones at 1-α (`Turned`, 02_spectrum.tex:268-284; they exist, `exists_turned_open`, `exists_turned_twisted`).  The
conclusion is that of `theoremA_irrational_large`.  Premises: `hr` Rellich's theorem; at the point (1-α,-b,z) only `hu`
clustering, `hP` p = P near z, `hmid` (P3), `h524` (5.24). -/
theorem theoremA_rational_large (h : 1/2 < α) (h1 : α < 1) (hs : c.strip) (hJ : Complete (1-α) J) (hα : c.t = π * (1-α))
    (hsJ : c.s = Src.dimD (1-α) J) (hν : 0 < ν) (hν' : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
    (hr : ∀ L (k : Fin (L+1)), Rellich (XXZ.Sector L k)) (hu : uniformBulk (-b) z (Real.cos c.t))
    (hP : ∀ᶠ y in 𝓝 z, pressure (-b) (Real.cos c.t) y = Pr (1-α) (-b) y) (hmid : Mid428 (1-α) J (-b) z)
    (h524 : Returns524 c (1-α) J (-b) z) :
    ∃ σ : FiniteMeasure (OnePoint ℂ), (σ : Measure (OnePoint ℂ)).real univ = ν ∧
      (σ : Measure (OnePoint ℂ)) = Rows.model embed (startR α) (stepS α) (lengR α) (centR α b z) ∧
      ∀ (a g φ : ℝ) (G : General.Frames false (π*α) a g) (P : General.Frames true (π*α) φ 0)
        (F : General.Frames false (π*α) (-a) (-g)) (R : General.Frames true (π*α) (-φ) 0),
          Turned c G → Turned c P → Turned c F → Turned c R →
            StringLimit (startR α) (stepS α) (lengR α) (centR α b z) b z ν σ G P F R := by
  have h12 : 1 - α ≤ 1/2 := by linarith
  have hz' : HasDerivAt (pressure (-b) (Real.cos c.t)) (ν-1/2) z := by rw [hα]; exact field_turn.2 hz
  obtain ⟨σ, hm, hs₁, -⟩ := theoremA_rational hs hJ hα hsJ hν hν' hz' hr hu hP hmid h524
  have hs' : (σ : Measure (OnePoint ℂ)) = stringS J (1-α) (-b) z := hs₁.trans stringS_model.symm
  have key : ∀ {per : Bool} {a g : ℝ} {G : General.Frames per c.t a g}, Preset c G → Weak ν (-b) σ G :=
    fun hG => weak_rational hJ hs hα hsJ hν hν' hz' hr hu hP hmid h524 hs' hG
  have e : ((σ.map turnS : FiniteMeasure (OnePoint ℂ)) : Measure (OnePoint ℂ)) =
      Rows.model embed (startR α) (stepS α) (lengR α) (centR α b z) := by
    rw [FiniteMeasure.toMeasure_map, hs', hJ.isLen.eq_len, stringR_small h12, stringR_turn h h1, stringR_model]
  have : ∀ i, IsFiniteMeasure (centR α b z i) := centR_fin h h1 b z
  exact ⟨σ.map turnS, (mass_turn σ).trans hm, e, fun a g φ G P F R hG hQ hF hR => limit_of_weak hν hν' hz
    ((mass_turn σ).trans hm) e (lengR_pos h) (weak_turned key hG) (weak_turned key hQ) (weak_turned key hF) (weak_turned key hR)⟩
end Theorems

#print axioms weak_of_turn
#print axioms stringR_model
#print axioms stringR_turn
#print axioms exists_turned_open
#print axioms exists_turned_twisted
#print axioms theoremA_irrational_large
#print axioms theoremA_rational_large
end XXZ.AnnalsGibbs.TBA.Bridge.Rows
end
