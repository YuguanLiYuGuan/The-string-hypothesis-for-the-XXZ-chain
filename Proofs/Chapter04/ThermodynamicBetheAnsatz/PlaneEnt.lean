import AnnalsGibbs.ClaudeTBAPlaneVar

/-!
The variational identity for the easy-plane tables: S' - b e' + z (ν' - 1/2) equals P minus a sum
of nonnegative losses, one for each row.  In the terminal row the tangents for both species sum to
T h - H l + γ (T - ρ₊ - ρ₋).
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Entropy and tangents -/

/-- The entropy density T H₂(ρ/T) of a species with densities T and ρ. -/
def ent (T ρ : ℝ) : ℝ := T * Real.binEntropy (ρ / T)

theorem ent_tangent {T ρ : ℝ} (l : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ T) :
    ent T ρ ≤ T * soft l - (T - ρ) * l ∧
      (ent T ρ = T * soft l - (T - ρ) * l ↔ ρ = T * (1 + Real.exp l)⁻¹) := by
  have h2 := entropy_tangent (T := T) (H := T - ρ) l (by linarith) (by linarith)
  rw [sub_sub_cancel] at h2
  refine ⟨h2.1, fun e => ?_, fun e => ?_⟩
  · have h3 := h2.2 e
    rw [← one_sub_fill]; linarith
  · have h3 := entropy_tangent_eq T l
    rw [← one_sub_fill] at e
    have h4 : T - fill l * T = ρ := by rw [e]; ring
    rw [h4] at h3
    rw [ent, h3, ← h4]; ring

theorem ent_nonneg {T ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ T) : 0 ≤ ent T ρ :=
  mul_nonneg (h0.trans h1) (Real.binEntropy_nonneg (div_nonneg h0 (h0.trans h1))
    (div_le_one_of_le₀ h1 (h0.trans h1)))

theorem ent_int {T ρ : ℝ → ℝ} (hT : Integrable T) (hρ : Integrable ρ)
    (h : ∀ᵐ x, 0 ≤ ρ x ∧ ρ x ≤ T x) : Integrable fun x => ent (T x) (ρ x) := by
  refine (hT.const_mul (Real.log 2)).mono' (hT.aestronglyMeasurable.mul
    (Real.binEntropy_continuous.comp_aestronglyMeasurable
      (hρ.aemeasurable.div hT.aemeasurable).aestronglyMeasurable)) ?_
  filter_upwards [h] with x hx
  have h3 := hx.1.trans hx.2
  rw [Real.norm_of_nonneg (ent_nonneg hx.1 hx.2), mul_comm]
  exact mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two h3

/-- The terminal h in terms of the two species. -/
theorem terminal_soft (g t : ℝ) : Real.log (1 + 2 * Real.cosh g * Real.exp t + Real.exp (2*t)) =
    soft (t - g) + soft (-t - g) + t + g := by
  have e : 1 + 2 * Real.cosh g * Real.exp t + Real.exp (2*t) =
      (1 + Real.exp (t - g)) * (1 + Real.exp (-t - g)) * Real.exp (t + g) := by
    have h1 : Real.exp (t - g) = Real.exp t / Real.exp g := Real.exp_sub t g
    have h2 : Real.exp (-t - g) = 1 / (Real.exp t * Real.exp g) := by
      rw [show -t - g = -(t + g) by ring, Real.exp_neg, Real.exp_add, one_div]
    have h3 : Real.exp (2*t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1, h2, h3, Real.exp_add, Real.cosh_eq, Real.exp_neg]
    field_simp
    ring
  have p1 : 0 < 1 + Real.exp (t - g) := by positivity
  have p2 : 0 < 1 + Real.exp (-t - g) := by positivity
  rw [e, Real.log_mul (mul_pos p1 p2).ne' (Real.exp_pos _).ne', Real.log_mul p1.ne' p2.ne',
    Real.log_exp, soft, soft]
  ring

/-! ### The loss in a row -/

/-- The equilibrium filling of the ordinary or + species of row j. -/
def thE (N : ℕ∞) (α b z : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if (j:ℕ∞) = N then thp α z j (lE α b z j x) else (1 + Real.exp (lE α b z j x))⁻¹

/-- The loss of a competitor in row j against the tangent at the equilibrium fillings. -/
def loss (N : ℕ∞) (α b z : ℝ) (T ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  T j x * hE α b z j x - holes N T ρ τ j x * lE α b z j x +
    (if (j:ℕ∞) = N then (row α j).gam z * (T j x - ρ j x - τ x) else 0) - ent (T j x) (ρ j x) -
      if (j:ℕ∞) = N then ent (T j x) (τ x) else 0

variable {α : ℝ} {N : ℕ∞} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

theorem loss_row (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) {x : ℝ}
    (hρ : 0 ≤ ρ j x ∧ ρ j x ≤ T j x) (hτ : (j:ℕ∞) = N → 0 ≤ τ x ∧ τ x ≤ T j x) :
    0 ≤ loss N α b z T ρ τ j x ∧ (loss N α b z T ρ τ j x = 0 ↔
      ρ j x = T j x * thE N α b z j x ∧
        ((j:ℕ∞) = N → τ x = T j x * thm α z j (lE α b z j x))) := by
  have hh := hE_apply α b z h1 x
  by_cases h3 : (j:ℕ∞) = N
  · have hd := (hL.last j h3.symm).2
    have e1 : hP α z j (lE α b z j x) = soft (lE α b z j x - (row α j).gam z) +
        soft (-lE α b z j x - (row α j).gam z) + lE α b z j x + (row α j).gam z := by
      unfold hP; rw [ite_eq_left hd]; exact terminal_soft _ _
    obtain ⟨a1, a2⟩ := ent_tangent (lE α b z j x - (row α j).gam z) hρ.1 hρ.2
    obtain ⟨b1, b2⟩ := ent_tangent (-lE α b z j x - (row α j).gam z) (hτ h3).1 (hτ h3).2
    have e2 : loss N α b z T ρ τ j x =
        (T j x * soft (lE α b z j x - (row α j).gam z) -
          (T j x - ρ j x) * (lE α b z j x - (row α j).gam z) - ent (T j x) (ρ j x)) +
        (T j x * soft (-lE α b z j x - (row α j).gam z) -
          (T j x - τ x) * (-lE α b z j x - (row α j).gam z) - ent (T j x) (τ x)) := by
      unfold loss holes
      rw [hh, e1, ite_eq_left h3, ite_eq_left h3, ite_eq_left h3]; ring
    have e3 : thE N α b z j x = (1 + Real.exp (lE α b z j x - (row α j).gam z))⁻¹ :=
      ite_eq_left h3
    have e4 : thm α z j (lE α b z j x) = (1 + Real.exp (-lE α b z j x - (row α j).gam z))⁻¹ := rfl
    rw [e2, e3, e4, ← a2, ← b2]
    refine ⟨by linarith, fun h => ⟨by linarith, fun _ => by linarith⟩, fun h => ?_⟩
    have := h.2 h3
    linarith [h.1]
  · have hd : (row α j).d ≠ 0 := (hL.d_pos j h1 (lt_of_le_of_ne h2 h3)).ne'
    have e1 : hP α z j (lE α b z j x) = soft (lE α b z j x) := by
      unfold hP; rw [ite_eq_right hd]; rfl
    obtain ⟨a1, a2⟩ := ent_tangent (lE α b z j x) hρ.1 hρ.2
    have e2 : loss N α b z T ρ τ j x = T j x * soft (lE α b z j x) -
        (T j x - ρ j x) * lE α b z j x - ent (T j x) (ρ j x) := by
      unfold loss holes
      rw [hh, e1, ite_eq_right h3, ite_eq_right h3, ite_eq_right h3]; ring
    have e3 : thE N α b z j x = (1 + Real.exp (lE α b z j x))⁻¹ := ite_eq_right h3
    rw [e2, e3, ← a2]
    exact ⟨by linarith, fun h => ⟨by linarith, fun h4 => absurd h4 h3⟩, fun h => by linarith [h.1]⟩

theorem five {f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ} (i₁ : Integrable f₁) (i₂ : Integrable f₂)
    (i₃ : Integrable f₃) (i₄ : Integrable f₄) (i₅ : Integrable f₅) :
    Integrable (fun x => f₁ x - f₂ x + f₃ x - f₄ x - f₅ x) ∧
      ∫ x, (f₁ x - f₂ x + f₃ x - f₄ x - f₅ x) =
        (∫ x, f₁ x) - (∫ x, f₂ x) + (∫ x, f₃ x) - (∫ x, f₄ x) - ∫ x, f₅ x := by
  refine ⟨(((i₁.sub i₂).add i₃).sub i₄).sub i₅, ?_⟩
  refine (integral_sub (((i₁.sub i₂).add i₃).sub i₄) i₅).trans ?_
  refine (congrArg (· - ∫ x, f₅ x) (integral_sub ((i₁.sub i₂).add i₃) i₄)).trans ?_
  refine (congrArg (· - (∫ x, f₄ x) - ∫ x, f₅ x) (integral_add (i₁.sub i₂) i₃)).trans ?_
  exact congrArg (· + (∫ x, f₃ x) - (∫ x, f₄ x) - ∫ x, f₅ x) (integral_sub i₁ i₂)

theorem ite_int {p : Prop} [Decidable p] {f : ℝ → ℝ} (h : p → Integrable f) :
    Integrable (fun x => if p then f x else 0) ∧
      ∫ x, (if p then f x else 0) = if p then ∫ x, f x else 0 := by
  by_cases hp : p
  · simp only [hp, ite_true]; exact ⟨h hp, trivial⟩
  · simp only [hp, ite_false]; exact ⟨integrable_zero _ _ _, integral_zero _ _⟩

namespace Competitor

theorem loss_int (C : Competitor α N T ρ τ) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    Integrable (loss N α b z T ρ τ j) ∧ ∫ x, loss N α b z T ρ τ j x =
      (∫ x, T j x * hE α b z j x) - (∫ x, holes N T ρ τ j x * lE α b z j x) +
        (if (j:ℕ∞) = N then (row α j).gam z * ∫ x, (T j x - ρ j x - τ x) else 0) -
          (∫ x, ent (T j x) (ρ j x)) - if (j:ℕ∞) = N then ∫ x, ent (T j x) (τ x) else 0 := by
  have hb : ∀ φ : ℝ →ᵇ ℝ, BM φ := fun φ =>
    ⟨(map_continuous φ).measurable, ‖φ‖, φ.norm_coe_le_norm⟩
  have i3 := ite_int (p := (j:ℕ∞) = N) (f := fun x => (row α j).gam z * (T j x - ρ j x - τ x))
    fun h3 => (((C.int_T j h1 h2).sub (C.int_ρ j h1 h2)).sub (C.int_τ j h3)).const_mul _
  have i5 := ite_int (p := (j:ℕ∞) = N) (f := fun x => ent (T j x) (τ x))
    fun h3 => ent_int (C.int_T j h1 h2) (C.int_τ j h3) (C.τ_mem j h3)
  have h4 := five (mul_bdd_int (C.int_T j h1 h2) (hb (hE α b z j)))
    (mul_bdd_int (C.int_H h1 h2) (hb (lE α b z j))) i3.1
    (ent_int (C.int_T j h1 h2) (C.int_ρ j h1 h2) (C.ρ_mem j h1 h2)) i5.1
  rw [i3.2, i5.2, integral_const_mul] at h4
  exact h4

theorem loss_ae (hL : IsLen α N) (C : Competitor α N T ρ τ) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) : ∀ᵐ x, 0 ≤ loss N α b z T ρ τ j x ∧ (loss N α b z T ρ τ j x = 0 ↔
      ρ j x = T j x * thE N α b z j x ∧
        ((j:ℕ∞) = N → τ x = T j x * thm α z j (lE α b z j x))) := by
  by_cases h3 : (j:ℕ∞) = N
  · filter_upwards [C.ρ_mem j h1 h2, C.τ_mem j h3] with x hx hy
    exact loss_row hL b z h1 h2 hx fun _ => hy
  · filter_upwards [C.ρ_mem j h1 h2] with x hx
    exact loss_row hL b z h1 h2 hx fun h => absurd h h3

end Competitor

/-! ### The identity -/

/-- S'_YY = Σ ∫ T_j H₂(ρ_j/T_j) over all species. -/
def entS (N : ℕ∞) (T ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : ℝ :=
  ∑' j, spc N (fun i => ∫ x, ent (T i x) (ρ i x)) (fun i => ∫ x, ent (T i x) (τ x)) j

/-- The total loss in row j+1. -/
def lossS (N : ℕ∞) (α b z : ℝ) (T ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (j : ℕ) : ℝ :=
  if ((j+1:ℕ):ℕ∞) ≤ N then ∫ x, loss N α b z T ρ τ (j+1) x else 0

/-- Nonnegative series whose partial sums converge along a filter of large indices. -/
theorem hasSum_of_filter {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop)
    {L : ℝ} (h : Tendsto (fun t => ∑ j ∈ Finset.range t, f j) F (𝓝 L)) : HasSum f L := by
  have hs : Summable f := summable_of_sum_range_le (c := L) hf fun n =>
    ge_of_tendsto h (((eventually_ge_atTop n).filter_mono hF).mono fun t ht =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 ht) fun j _ _ => hf j)
  rw [tendsto_nhds_unique h (hs.hasSum.tendsto_sum_nat.mono_left hF)]
  exact hs.hasSum

namespace Competitor

theorem lossS_nonneg (hL : IsLen α N) (C : Competitor α N T ρ τ) (b z : ℝ) (j : ℕ) :
    0 ≤ lossS N α b z T ρ τ j := by
  unfold lossS
  split_ifs with h2
  · exact integral_nonneg_of_ae ((C.loss_ae hL b z (by omega) h2).mono fun _ hx => hx.1)
  · exact le_rfl

theorem ent_spc_nonneg (C : Competitor α N T ρ τ) (j : ℕ) :
    0 ≤ spc N (fun i => ∫ x, ent (T i x) (ρ i x)) (fun i => ∫ x, ent (T i x) (τ x)) j :=
  spc_nonneg (fun j h1 h2 => integral_nonneg_of_ae ((C.ρ_mem j h1 h2).mono fun _ hx =>
    ent_nonneg hx.1 hx.2)) (fun j _ h2 => integral_nonneg_of_ae ((C.τ_mem j h2).mono fun _ hx =>
      ent_nonneg hx.1 hx.2)) j

theorem lossS_eq (C : Competitor α N T ρ τ) (b z : ℝ) {j : ℕ} (h2 : ((j+1:ℕ):ℕ∞) ≤ N) :
    lossS N α b z T ρ τ j = ((∫ x, T (j+1) x * hE α b z (j+1) x) -
      ∫ x, holes N T ρ τ (j+1) x * lE α b z (j+1) x) +
        (if ((j+1:ℕ):ℕ∞) = N then (row α (j+1)).gam z * ∫ x, (T (j+1) x - ρ (j+1) x - τ x) else 0) -
          spc N (fun i => ∫ x, ent (T i x) (ρ i x)) (fun i => ∫ x, ent (T i x) (τ x)) j := by
  unfold lossS spc
  rw [ite_eq_left h2, ite_eq_left h2, (C.loss_int b z (by omega) h2).2]
  ring

theorem linear_prefix' (hN : N = len α) (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ)
    (C : Competitor α N T ρ τ) (t : ℕ) (ht : ((t+1:ℕ):ℕ∞) ≤ N) :
    ∑ j ∈ Finset.range (t+1), ((∫ x, T (j+1) x * hE α b z (j+1) x) -
      ∫ x, holes N T ρ τ (j+1) x * lE α b z (j+1) x) =
        conv (sP α) (hE α b z 1) 0 - ampl α b * conv (sP α) (holes N T ρ τ 1) 0 -
          if ((t+1:ℕ):ℕ∞) < N then bdy α (holes N T ρ τ) (hE α b z) (t+1+1) else 0 := by
  subst hN; exact C.linear_prefix h0 h b z t ht

/-- The variational identity.  On an infinite table the last term vanishes for z ≤ 0. -/
theorem identity (hL : IsLen α N) (b z : ℝ) (C : Competitor α N T ρ τ) :
    Summable (spc N (fun i => ∫ x, ent (T i x) (ρ i x)) (fun i => ∫ x, ent (T i x) (τ x))) ∧
    Summable (lossS N α b z T ρ τ) ∧
    entS N T ρ τ - b * enS α N ρ τ + z * (nuS α N ρ τ - 1/2) = Pr α b z -
      (∑' j, lossS N α b z T ρ τ j) -
        if N = ⊤ then (|z| + z) / 2 * (1 - 2 * nuS α N ρ τ) else 0 := by
  have h0 := hL.pos
  have h := hL.le_half
  have hN := hL.eq_len
  have hen := (C.energy_eq hL).2
  have hA : ampl α b = 4 * π * b * Real.sin (π * α) := rfl
  have hP := Pr_eq α b z
  induction N using ENat.recTopCoe with
  | top =>
    -- the sum of the tangents
    set LI : ℕ → ℝ := fun j => (∫ x, T (j+1) x * hE α b z (j+1) x) -
      ∫ x, holes ⊤ T ρ τ (j+1) x * lE α b z (j+1) x with hLI
    set EI : ℕ → ℝ := spc ⊤ (fun i => ∫ x, ent (T i x) (ρ i x)) (fun i => ∫ x, ent (T i x) (τ x))
      with hEI
    have e1 : ∀ j, lossS ⊤ α b z T ρ τ j = LI j - EI j := fun j => by
      rw [C.lossS_eq b z le_top, ite_eq_right (ENat.natCast_ne_top _), add_zero]
    have hle : ∀ j, EI j ≤ LI j := fun j => by
      have := C.lossS_nonneg hL b z j
      rw [e1] at this; linarith
    have hE0 : ∀ j, 0 ≤ EI j := C.ent_spc_nonneg
    haveI := hL.isInf.swf_neBot h0 h
    have hs : HasSum LI (conv (sP α) (hE α b z 1) 0 - ampl α b * conv (sP α) (holes ⊤ T ρ τ 1) 0 -
        |z| / 2 * (1 - 2 * nuS α ⊤ ρ τ)) := by
      refine hasSum_of_filter (fun j => (hE0 j).trans (hle j)) (swf_le (α := α)) ?_
      refine ((C.bdy_tendsto hL b z).const_sub _).congr' ?_
      filter_upwards [swf_ge 1] with t h7
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [C.linear_prefix' hN h0 h b z s le_top, ite_eq_left (ENat.natCast_lt_top _)]
    have hsE : Summable EI := Summable.of_nonneg_of_le hE0 hle hs.summable
    have hsL : lossS ⊤ α b z T ρ τ = fun j => LI j - EI j := funext e1
    refine ⟨hsE, by rw [hsL]; exact hs.summable.sub hsE, ?_⟩
    have e2 : ∑' j, lossS ⊤ α b z T ρ τ j = (∑' j, LI j) - ∑' j, EI j := by
      rw [hsL]; exact hs.summable.tsum_sub hsE
    have e3 : entS ⊤ T ρ τ = ∑' j, EI j := rfl
    rw [ite_eq_left rfl, e2, hs.tsum_eq, e3, hen, hP, hA, eStar]
    ring
  | coe J =>
    obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := (hL.last J rfl).1; omega⟩
    have hz1 : ∀ j, j ∉ Finset.range (t+1) → ((t+1:ℕ):ℕ∞) < ((j+1:ℕ):ℕ∞) := fun j hj => by
      have : t + 1 ≤ j := by simpa using hj
      exact_mod_cast Nat.lt_succ_of_le this
    have hsE : HasSum (spc ((t+1:ℕ):ℕ∞) (fun i => ∫ x, ent (T i x) (ρ i x))
        (fun i => ∫ x, ent (T i x) (τ x))) (∑ j ∈ Finset.range (t+1),
          spc ((t+1:ℕ):ℕ∞) (fun i => ∫ x, ent (T i x) (ρ i x)) (fun i => ∫ x, ent (T i x) (τ x)) j) :=
      hasSum_sum_of_ne_finset_zero fun j hj => spc_gt (hz1 j hj)
    have hsL : HasSum (lossS ((t+1:ℕ):ℕ∞) α b z T ρ τ) (∑ j ∈ Finset.range (t+1),
        lossS ((t+1:ℕ):ℕ∞) α b z T ρ τ j) :=
      hasSum_sum_of_ne_finset_zero fun j hj => ite_eq_right (hz1 j hj).not_ge
    refine ⟨hsE.summable, hsL.summable, ?_⟩
    have e1 : ∑ j ∈ Finset.range (t+1), lossS ((t+1:ℕ):ℕ∞) α b z T ρ τ j =
        ∑ j ∈ Finset.range (t+1), ((∫ x, T (j+1) x * hE α b z (j+1) x) -
          ∫ x, holes ((t+1:ℕ):ℕ∞) T ρ τ (j+1) x * lE α b z (j+1) x) +
        (row α (t+1)).gam z * (∫ x, (T (t+1) x - ρ (t+1) x - τ x)) -
        ∑ j ∈ Finset.range (t+1), spc ((t+1:ℕ):ℕ∞) (fun i => ∫ x, ent (T i x) (ρ i x))
          (fun i => ∫ x, ent (T i x) (τ x)) j := by
      rw [Finset.sum_congr rfl fun j hj => C.lossS_eq b z
        (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)),
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 2
      rw [Finset.sum_eq_single_of_mem t (Finset.self_mem_range_succ t) fun j _ hj =>
        ite_eq_right fun h => hj (by have : j + 1 = t + 1 := by exact_mod_cast h
                                     omega), ite_eq_left rfl]
    have e2 := C.linear_prefix' hN h0 h b z t le_rfl
    rw [ite_eq_right (lt_irrefl _), sub_zero] at e2
    have e3 := C.nu_terminal hL
    have e4 : entS ((t+1:ℕ):ℕ∞) T ρ τ = ∑ j ∈ Finset.range (t+1),
      spc ((t+1:ℕ):ℕ∞) (fun i => ∫ x, ent (T i x) (ρ i x)) (fun i => ∫ x, ent (T i x) (τ x)) j :=
        hsE.tsum_eq
    have e5 : (row α (t+1)).gam z = ((row α (t+1)).u + (row α (t+1)).v) * z / 2 := by
      unfold Step.gam; push_cast; ring
    rw [ite_eq_right (ENat.natCast_ne_top _), hsL.tsum_eq, e1, e2, e4, hen, hP, hA, eStar, e5]
    linear_combination (-(z/2)) * e3

/-- (4.34). -/
theorem le_Pr (hL : IsLen α N) (b z : ℝ) (C : Competitor α N T ρ τ) :
    entS N T ρ τ - b * enS α N ρ τ + z * (nuS α N ρ τ - 1/2) ≤ Pr α b z := by
  rw [(C.identity hL b z).2.2]
  have h1 : 0 ≤ ∑' j, lossS N α b z T ρ τ j := tsum_nonneg (C.lossS_nonneg hL b z)
  have h2 : 0 ≤ if N = ⊤ then (|z| + z) / 2 * (1 - 2 * nuS α N ρ τ) else 0 := by
    split_ifs with h3
    · subst h3
      have h4 := C.nu_le hL
      exact mul_nonneg (by linarith [neg_abs_le z]) (by linarith)
    · exact le_rfl
  linarith

/-- Equality in (4.34) holds precisely for the equilibrium fillings. -/
theorem eq_iff_fill (hL : IsLen α N) (b z : ℝ) (hz : N = ⊤ → z ≤ 0) (C : Competitor α N T ρ τ) :
    entS N T ρ τ - b * enS α N ρ τ + z * (nuS α N ρ τ - 1/2) = Pr α b z ↔
      ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, ρ j x = T j x * thE N α b z j x ∧
        ((j:ℕ∞) = N → τ x = T j x * thm α z j (lE α b z j x)) := by
  obtain ⟨_, hS, e⟩ := C.identity hL b z
  have h2 : (if N = ⊤ then (|z| + z) / 2 * (1 - 2 * nuS α N ρ τ) else 0) = 0 := by
    split_ifs with h3
    · rw [abs_of_nonpos (hz h3)]; ring
    · rfl
  rw [e, h2, sub_zero, sub_eq_self]
  have h0 : ∑' j, lossS N α b z T ρ τ j = 0 ↔ ∀ j, lossS N α b z T ρ τ j = 0 := by
    constructor
    · intro h j
      have h1 := hS.hasSum
      rw [h] at h1
      exact congrFun ((hasSum_zero_iff_of_nonneg (C.lossS_nonneg hL b z)).1 h1) j
    · intro h; simp [h]
  rw [h0]
  have h3 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ((∫ x, loss N α b z T ρ τ j x) = 0 ↔
      ∀ᵐ x, ρ j x = T j x * thE N α b z j x ∧
        ((j:ℕ∞) = N → τ x = T j x * thm α z j (lE α b z j x))) := by
    intro j h4 h5
    have h6 := C.loss_ae hL b z h4 h5
    rw [integral_eq_zero_iff_of_nonneg_ae (h6.mono fun _ hx => hx.1) (C.loss_int b z h4 h5).1]
    constructor
    · intro h7; filter_upwards [h6, h7] with x hx hy using hx.2.1 hy
    · intro h7; filter_upwards [h6, h7] with x hx hy using hx.2.2 hy
  constructor
  · intro h j h4 h5
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h6 := h i
    unfold lossS at h6
    rw [ite_eq_left h5] at h6
    exact (h3 _ h4 h5).1 h6
  · intro h j
    unfold lossS
    split_ifs with h5
    · exact (h3 _ (by omega) h5).2 (h _ (by omega) h5)
    · rfl

end Competitor

#print axioms Competitor.identity
#print axioms Competitor.eq_iff_fill
end XXZ.AnnalsGibbs.TBA.Plane
end
