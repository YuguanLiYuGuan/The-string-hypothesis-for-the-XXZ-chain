import AnnalsGibbs.ClaudeTBAMainHb
import AnnalsGibbs.ClaudeTBAFrac

/-!
Corollary 1.2 (cor:fraction, sections/01_introduction.tex, l. 90-96; proof in 14_limits.tex, l. 34-65) for an arbitrary sequence
of laws: the input from Theorems 6.1 and 6.2, the conclusion, and the passage from one to the other.  The regime of the
anisotropy, the root sets, the choice of strings and Theorem A(ii) are those of `ClaudeTBAMainH`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Main

/-- The strings s ∈ A of the choice S. -/
def Choice.sub {ι : Type*} {u : ι → ℕ} {m : ℕ} (S : Choice u m) (A : Finset (Fin S.num)) : Choice u m where
  num := A.card
  typ s := S.typ (A.orderEmbOfFin rfl s)
  cen s := S.cen (A.orderEmbOfFin rfl s)
  mem s k := S.mem (A.orderEmbOfFin rfl s) k
  pos s := S.pos _
  inj := by
    rintro ⟨s, k⟩ ⟨s', k'⟩ h
    have h1 := S.inj (a₁ := ⟨A.orderEmbOfFin rfl s, k⟩) (a₂ := ⟨A.orderEmbOfFin rfl s', k'⟩) h
    have h2 : s = s' := (A.orderEmbOfFin rfl).injective (Sigma.mk.inj h1).1
    subst h2
    have h3 := eq_of_heq (Sigma.mk.inj h1).2
    rw [h3]

theorem Choice.sub_sum {ι : Type*} {u : ι → ℕ} {m : ℕ} (S : Choice u m) (A : Finset (Fin S.num)) :
    ∑ s, (u ((S.sub A).typ s) : ℝ) = ∑ s ∈ A, (u (S.typ s) : ℝ) := by
  change ∑ s : Fin A.card, (u (S.typ (A.orderEmbOfFin rfl s)) : ℝ) = _
  rw [← Finset.sum_image (f := fun s => (u (S.typ s) : ℝ)) (s := Finset.univ) (g := A.orderEmbOfFin rfl)
    fun a _ b _ h => (A.orderEmbOfFin rfl).injective h]
  congr 1
  ext s
  simp

namespace Regime

section Statements
variable (R : Regime) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) (e : Bdry) {m : ∀ n, Ω n → ℕ}
  (w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E) {ι : Type*} (u : ι → ℕ) (θ : ι → ℕ → ℝ)

/-- **The input**: the conclusion of Theorem 6.2 (thm:fixed, 13c_distinct.tex, l. 2-7), and at rational angles that of the second
sentence of Theorem 6.1 (thm:strong, 13b_precision.tex, l. 5-14), for the strings S.  For every type j and every compact interval
[a₁,a₂] of centres of physical roots that does not contain 0 and, on the circle, π (the points x with 2x ∈ ℤ Re p) there is c > 0
such that with probability tending to one every string of the type j with centre in [a₁,a₂] has a deviation at most e^{-cL}. -/
def FixedTypes (S : ∀ n ω, Choice u (m n ω)) : Prop :=
  ∀ j, 1 ≤ u j → ∀ a₁ a₂ : ℝ, (∀ x ∈ Icc a₁ a₂, x ∈ R.centres e ∧ ∀ k : ℤ, 2 * x ≠ k * R.p.re) → ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n => P n {ω | ¬ ∀ s, (S n ω).typ s = j → (S n ω).cen s ∈ Icc a₁ a₂ → ∀ k, ∃ x,
      w n ω ((S n ω).mem s k) = .inl x ∧ ∃ l : ℤ,
        ‖x - ((S n ω).cen s + (θ ((S n ω).typ s) (k+1) : ℂ) * Complex.I) - l * R.p‖ ≤ Real.exp (-(c * (n+2 : ℕ)))})
      atTop (𝓝 0)

/-- **The conclusion of Corollary 1.2** with the constants ε and c: with probability tending to one there are disjoint strings
that contain at least (1-ε)M of the M = m/r physical roots, all centres are centres of physical roots, and every member is a
physical root at a distance at most e^{-cL}, modulo the period p, from its ideal position. -/
def FractionCovered (ε c : ℝ) : Prop :=
  Tendsto (fun n => P n {ω | ¬ ∃ S : Choice u (m n ω),
    (∀ s, S.cen s ∈ R.centres e ∧ ∀ k, ∃ x, w n ω (S.mem s k) = .inl x ∧ R.Phys e x ∧
      ∃ l : ℤ, ‖x - (S.cen s + (θ (S.typ s) (k+1) : ℂ) * Complex.I) - l * R.p‖ ≤ Real.exp (-(c * (n+2 : ℕ)))) ∧
    (1 - ε) * ((m n ω : ℝ) / e.r) ≤ ∑ s, (u (S.typ s) : ℝ)}) atTop (𝓝 0)

end Statements

section Proof
variable {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
  {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {S : ∀ n ω, Choice u (m n ω)}

/-- Every member of the s-th string has a distance at most δ from its ideal position. -/
def Tight (R : Regime) (θ : ι → ℕ → ℝ) {m : ℕ} (r : Fin m → ℂ ⊕ R.E) (S : Choice u m) (δ : ℝ) (s : Fin S.num) : Prop :=
  ∀ k, ∃ x, r (S.mem s k) = .inl x ∧ ∃ l : ℤ, ‖x - (S.cen s + (θ (S.typ s) (k+1) : ℂ) * Complex.I) - l * R.p‖ ≤ δ

theorem Tight.mono {m : ℕ} {r : Fin m → ℂ ⊕ R.E} {S : Choice u m} {δ δ' : ℝ} {s : Fin S.num} (h : R.Tight θ r S δ s)
    (hδ : δ ≤ δ') : R.Tight θ r S δ' s := fun k => let ⟨x, h1, l, h2⟩ := h k; ⟨x, h1, l, h2.trans hδ⟩

/-- The strings whose type and centre belong to W have an exponentially small deviation. -/
def AccOn (P : ∀ n, Measure (Ω n)) (w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E) (θ : ι → ℕ → ℝ) (S : ∀ n ω, Choice u (m n ω))
    (W : Set (ι × ℝ)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => P n {ω | ¬ ∀ s, ((S n ω).typ s, (S n ω).cen s) ∈ W →
    R.Tight θ (w n ω) (S n ω) (Real.exp (-(c * (n+2 : ℕ)))) s}) atTop (𝓝 0)

theorem AccOn.mono {W W' : Set (ι × ℝ)} (h : AccOn P w θ S W) (hW : W' ⊆ W) : AccOn P w θ S W' :=
  let ⟨c, hc, h1⟩ := h
  ⟨c, hc, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun _ =>
    measure_mono fun _ hω h2 => hω fun s hs => h2 s (hW hs)⟩

theorem AccOn.empty : AccOn P w θ S (∅ : Set (ι × ℝ)) := by
  refine ⟨1, one_pos, ?_⟩
  have h1 : ∀ n, {ω | ¬ ∀ s, ((S n ω).typ s, (S n ω).cen s) ∈ (∅ : Set (ι × ℝ)) →
      R.Tight θ (w n ω) (S n ω) (Real.exp (-(1 * (n+2 : ℕ)))) s} = ∅ := fun n => by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, false_imp_iff, implies_true, not_true_eq_false]
  simp only [h1, measure_empty]
  exact tendsto_const_nhds

theorem AccOn.union {W W' : Set (ι × ℝ)} (h : AccOn P w θ S W) (h' : AccOn P w θ S W') : AccOn P w θ S (W ∪ W') := by
  obtain ⟨c, hc, h1⟩ := h
  obtain ⟨c', hc', h2⟩ := h'
  refine ⟨min c c', lt_min hc hc', ?_⟩
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun n =>
    (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra h4
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h4
  have hL : (0:ℝ) ≤ (n+2 : ℕ) := Nat.cast_nonneg _
  refine hω fun s h5 => h5.elim (fun h6 => ?_) fun h6 => ?_
  · exact (h4.1 s h6).mono (Real.exp_le_exp.2 (by nlinarith [min_le_left c c']))
  · exact (h4.2 s h6).mono (Real.exp_le_exp.2 (by nlinarith [min_le_right c c']))

/-- The centres of physical roots without the points 0 and, on the circle, π. -/
def inner (R : Regime) (e : Bdry) : Set ℝ := {x | x ∈ R.centres e ∧ ∀ k : ℤ, 2 * x ≠ k * R.p.re}

/-- Finitely many intervals cover a compact set. -/
theorem FixedTypes.compact (h : R.FixedTypes P e w u θ S) (hU : IsOpen (R.inner e)) {i : ι} (hi : 1 ≤ u i) {K : Set ℝ}
    (hK : IsCompact K) (hKU : K ⊆ R.inner e) : AccOn P w θ S ({i} ×ˢ K) := by
  refine IsCompact.induction_on (p := fun K => AccOn P w θ S ({i} ×ˢ K)) hK (by rw [prod_empty]; exact AccOn.empty)
    (fun K K' hKK h1 => h1.mono (prod_mono_right hKK)) (fun K K' h1 h2 => by rw [prod_union]; exact h1.union h2) fun x hx => ?_
  obtain ⟨δ, hδ, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds (hKU hx))
  refine ⟨Metric.closedBall x δ, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hδ), ?_⟩
  rw [Real.closedBall_eq_Icc] at h1 ⊢
  obtain ⟨c, hc, h2⟩ := h i hi _ _ fun y hy => h1 hy
  refine ⟨c, hc, h2.congr fun n => ?_⟩
  congr 1
  ext ω
  refine not_congr (forall_congr' fun s => ?_)
  rw [mem_prod, mem_singleton_iff, and_imp]
  rfl

theorem FixedTypes.finite (h : R.FixedTypes P e w u θ S) (hU : IsOpen (R.inner e)) (I : Finset ι) (hI : ∀ i ∈ I, 1 ≤ u i)
    {K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ R.inner e) : AccOn P w θ S ((I : Set ι) ×ˢ K) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.coe_empty, empty_prod]; exact AccOn.empty
  | insert i I hi ih =>
    rw [Finset.coe_insert, insert_eq, union_prod]
    exact (h.compact hU (hI i (Finset.mem_insert_self i I)) hK hKU).union (ih fun k hk => hI k (Finset.mem_insert_of_mem hk))

/-- The properties of the regime and of the densities that are used in the proof of Corollary 1.2. -/
structure InnerData (R : Regime) (e : Bdry) (u : ι → ℕ) (ρ : ι → ℝ → ℝ) (ν : ℝ) : Prop where
  isOpen : IsOpen (R.inner e)
  null : volume (R.centres e \ R.inner e) = 0
  meas : MeasurableSet (R.centres e)
  ext : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, x ∉ R.inner e → f x = 0) →
    ∃ g : ℝ → ℝ, Continuous g ∧ (∃ C, ∀ x, |g x| ≤ C) ∧ (∀ x, g (x + R.p.re) = g x) ∧ ∀ x ∈ R.centres e, g x = f x
  int : ∀ j, 1 ≤ u j → IntegrableOn (ρ j) (R.centres e)
  nonneg : ∀ j, 1 ≤ u j → ∀ᵐ x ∂volume.restrict (R.centres e), 0 ≤ ρ j x
  sum : HasSum (fun j => (u j : ℝ) * (e.r * ∫ x in R.centres e, ρ j x)) ν

/-- Finitely many types, compact sets K₀ ⊂ int K, K ⊂ inner, and a test function between them. -/
theorem InnerData.choose {ρ : ι → ℝ → ℝ} {ν : ℝ} (D : R.InnerData e u ρ ν) {η : ℝ} (hη : 0 < η) :
    ∃ (I : Finset ι) (K : Set ℝ) (g : ℝ → ℝ), (∀ i ∈ I, 1 ≤ u i) ∧ IsCompact K ∧ K ⊆ R.inner e ∧ Continuous g ∧
      (∃ C, ∀ x, |g x| ≤ C) ∧ (∀ x, g (x + R.p.re) = g x) ∧
      (∀ x ∈ R.centres e, 0 ≤ g x ∧ g x ≤ 1 ∧ (x ∉ K → g x = 0)) ∧
      ν - η < ∑ i ∈ I, (u i : ℝ) * (e.r * ∫ x in R.centres e, g x * ρ i x) := by
  set C := R.centres e with hC
  set lam := volume.restrict C with hlam
  have hr : (0:ℝ) < e.r := by exact_mod_cast e.r_pos
  have hUC : R.inner e ⊆ C := fun x hx => hx.1
  have hae : R.inner e =ᵐ[volume] C := ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 hUC, measure_empty], D.null⟩
  have h1 : lam.restrict (R.inner e) = lam := by
    rw [hlam, Measure.restrict_restrict D.isOpen.measurableSet, inter_eq_self_of_subset_left hUC]
    exact Measure.restrict_congr_set hae
  have hD : Raw.Dn lam u fun i x => (e.r : ℝ) * ρ i x :=
    ⟨fun i hi => (D.int i hi).const_mul _, fun i hi => (D.nonneg i hi).mono fun x hx => mul_nonneg hr.le hx, by
      refine D.sum.summable.congr fun i => ?_
      rw [integral_const_mul]⟩
  obtain ⟨I, K₀, K, h2, h3, h4, h5, h6, h7⟩ := Asg.exists_types (r := 1) hD D.isOpen isClosed_empty measure_empty (ν := ν)
    (fun i _ => by rw [h1, Nat.cast_one, one_mul]) (by simpa only [integral_const_mul] using D.sum.tsum_eq) hη
  rw [sdiff_empty] at h6
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_bounded_zero_one_of_closed (isClosed_compl_iff.2 isOpen_interior) h3.isClosed
    (s := (interior K)ᶜ) (disjoint_compl_left_iff_subset.2 h5)
  obtain ⟨g, g1, g2, g3, g4⟩ := D.ext f f.continuous (fun x => hf01 x) fun x hx =>
    hf0 fun h8 => hx (h6 (interior_subset h8))
  refine ⟨I, K, g, h2, h4, h6, g1, g2, g3, fun x hx => ?_, h7.trans_le (Finset.sum_le_sum fun i hi => ?_)⟩
  · rw [g4 x hx]
    exact ⟨(hf01 x).1, (hf01 x).2, fun h8 => hf0 fun h9 => h8 (interior_subset h9)⟩
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Nat.cast_one, one_mul, ← integral_const_mul]
    have h8 : Integrable (fun x => (e.r : ℝ) * ρ i x) lam := hD.int i (h2 i hi)
    have h9 : ∫ x, (e.r : ℝ) * (g x * ρ i x) ∂lam = ∫ x, f x * ((e.r : ℝ) * ρ i x) ∂lam :=
      setIntegral_congr_fun D.meas fun x hx => by
        change (e.r : ℝ) * (g x * ρ i x) = f x * (e.r * ρ i x)
        rw [g4 x hx]; ring
    rw [h9]
    have h10 : Integrable (fun x => f x * ((e.r : ℝ) * ρ i x)) lam := h8.bdd_mul f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (f.norm_coe_le_norm x))
    calc ∫ x in K₀, (e.r : ℝ) * ρ i x ∂lam = ∫ x in K₀, f x * ((e.r : ℝ) * ρ i x) ∂lam :=
          setIntegral_congr_fun h3.measurableSet fun x hx => by
            change (e.r : ℝ) * ρ i x = f x * (e.r * ρ i x)
            rw [hf1 hx]; simp
      _ ≤ ∫ x, f x * ((e.r : ℝ) * ρ i x) ∂lam := setIntegral_le_integral h10
          ((hD.nonneg i (h2 i hi)).mono fun x hx => mul_nonneg (hf01 x).1 hx)

open Classical in
/-- The number of roots in the strings of the types I with centre in K, for a test function 0 ≤ g ≤ 1 that vanishes off K. -/
theorem count_ge {m : ℕ} (S : Choice u m) (I : Finset ι) {K C : Set ℝ} {g : ℝ → ℝ} (hC : ∀ s, S.cen s ∈ C)
    (hg : ∀ x ∈ C, 0 ≤ g x ∧ g x ≤ 1 ∧ (x ∉ K → g x = 0)) :
    ∑ i ∈ I, (u i : ℝ) * (∑ s, if S.typ s = i then g (S.cen s) else 0) ≤
      ∑ s ∈ Finset.univ.filter (fun s => S.typ s ∈ I ∧ S.cen s ∈ K), (u (S.typ s) : ℝ) := by
  have e1 : ∑ i ∈ I, (u i : ℝ) * (∑ s, if S.typ s = i then g (S.cen s) else 0) =
      ∑ s, if S.typ s ∈ I then (u (S.typ s) : ℝ) * g (S.cen s) else 0 := by
    have e2 : ∀ i, (u i : ℝ) * (∑ s, if S.typ s = i then g (S.cen s) else 0) =
        ∑ s, if S.typ s = i then (u i : ℝ) * g (S.cen s) else 0 := fun i => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [mul_ite, mul_zero]
    simp only [e2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_ite_eq I _ _
  rw [e1, Finset.sum_filter]
  refine Finset.sum_le_sum fun s _ => ?_
  obtain ⟨-, h2, h3⟩ := hg _ (hC s)
  by_cases h4 : S.typ s ∈ I
  · rw [ite_eq_left h4]
    by_cases h5 : S.cen s ∈ K
    · rw [ite_eq_left ⟨h4, h5⟩]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h2
    · rw [ite_eq_right fun h => h5 h.2, h3 h5, mul_zero]
  · rw [ite_eq_right h4, ite_eq_right fun h => h4 h.1]

/-- **Corollary 1.2 for a sequence of laws** (14_limits.tex, l. 34-65). -/
theorem fraction_covered {ρ : ι → ℝ → ℝ} {ν : ℝ} (D : R.InnerData e u ρ ν) (hν0 : 0 < ν) (hν : RootNumber P e m ν)
    (hS : R.StringsCover P e w u θ ρ S) (hF : R.FixedTypes P e w u θ S) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ R.FractionCovered P e w u θ ε c := by
  classical
  obtain ⟨I, K, g, hI, hK, hKU, g1, g2, g3, g4, hlow⟩ := D.choose (η := ε * ν / 3) (by positivity)
  obtain ⟨c, hc0, hc⟩ := hF.finite D.isOpen I hI hK hKU
  set A : ℝ := ∑ i ∈ I, (u i : ℝ) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  set δ : ℝ := ε * ν / (3 * (A + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδA : A * δ ≤ ε * ν / 3 := by
    rw [hδ, show A * (ε * ν / (3 * (A + 1))) = ε * ν / 3 * (A / (A + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  refine ⟨c, hc0, ?_⟩
  have hbad := (hc.add (tendsto_finsetSum I fun i hi => hS.cen i (hI i hi) g g1 g2 g3 δ hδ0)).add
    ((hS.dev 1 one_pos).add (hν (ε * ν / 3) (by positivity)))
  simp only [Finset.sum_const_zero, add_zero] at hbad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad (fun _ => zero_le) fun n => ?_
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le I _))) (measure_union_le _ _)))
  by_contra hω'
  simp only [mem_union, mem_iUnion, not_or, not_exists, mem_ofPred_eq, not_not, not_le] at hω'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hω'
  refine hω ⟨(S n ω).sub (Finset.univ.filter fun s => (S n ω).typ s ∈ I ∧ (S n ω).cen s ∈ K),
    fun s => ⟨(h3 _).1, fun k => ?_⟩, ?_⟩
  · have h5 := (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (Finset.univ.filter fun s =>
      (S n ω).typ s ∈ I ∧ (S n ω).cen s ∈ K) rfl s)).2
    obtain ⟨x, h6, h7⟩ := h1 _ (mk_mem_prod (Finset.mem_coe.2 h5.1) h5.2) k
    obtain ⟨x', h8, h9, -⟩ := (h3 _).2 k
    obtain rfl : x = x' := Sum.inl_injective (h6.symm.trans h8)
    exact ⟨x, h6, h9, h7⟩
  · rw [Choice.sub_sum]
    refine le_trans ?_ (count_ge (S n ω) I (fun s => (h3 s).1) g4)
    have hr : (0:ℝ) < e.r := by exact_mod_cast e.r_pos
    have hL : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
    have h5 : ν - ε * ν / 3 - A * δ ≤
        (∑ i ∈ I, (u i : ℝ) * (∑ s, if (S n ω).typ s = i then g ((S n ω).cen s) else 0)) / ((n+2 : ℕ) : ℝ) := by
      calc ν - ε * ν / 3 - A * δ ≤ ∑ i ∈ I, (u i : ℝ) * (e.r * ∫ x in R.centres e, g x * ρ i x) - A * δ := by linarith
        _ = ∑ i ∈ I, (u i : ℝ) * (e.r * (∫ x in R.centres e, g x * ρ i x) - δ) := by
            rw [hA, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ I, (u i : ℝ) * ((∑ s, if (S n ω).typ s = i then g ((S n ω).cen s) else 0) / ((n+2 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 (h2 i hi)).1]) (Nat.cast_nonneg _)
        _ = _ := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ => by ring
    rw [le_div_iff₀ hL] at h5
    have h6 : (m n ω : ℝ) / e.r < (ν + ε * ν / 3) * ((n+2 : ℕ) : ℝ) := by
      have h7 : (m n ω : ℝ) / (e.r * (n+2) : ℕ) < ν + ε * ν / 3 := by linarith [(abs_lt.1 h4).2]
      rw [Nat.cast_mul, ← div_div, div_lt_iff₀ hL] at h7
      exact h7
    have h7 := mul_le_mul_of_nonneg_left h6.le (by linarith : 0 ≤ 1 - ε)
    have h8 : (1 - ε) * ((ν + ε * ν / 3) * ((n+2 : ℕ) : ℝ)) ≤ (ν - ε * ν / 3 - A * δ) * ((n+2 : ℕ) : ℝ) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hL.le
      nlinarith [mul_pos (mul_pos hε hε) hν0]
    linarith

end Proof
end Regime

#print axioms Regime.fraction_covered
end XXZ.AnnalsGibbs.TBA.Main
end
