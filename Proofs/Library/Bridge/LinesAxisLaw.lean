import Bridge.LinesAxis
import Bridge.RowsAxis

/-!
From the frames of StringsIX to the laws of the statement files, |Δ| ≥ 1.

- `frame_existsZ`: the transformed vectors of the sector N = M form an orthonormal frame of the sector with min(M, L-M) down
  spins, with eigenvalue functions and polynomials that satisfy `FixedZ`, the hypothesis on eigenvectors in `Bridge.ThmAAxis`;
  their roots are the roots r_i.
- `law_eqZ`: the Gibbs law `gibbsD` of this frame at b is the law `JointBasis.sector` at ±b, conditioned on N = M.
- `sector_tendstoZ`: if an event for the root lists has vanishing probability for all frames, all boundary terms and all sequences
  m_L ≤ L with m_L/L → ν, then it has vanishing probability under `sector` for every joint eigenbasis with roots and every
  sequence M_n ≤ n+2 with M_n/(n+2) → ν ≤ 1/2.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix

namespace XXZ.AnnalsGibbs.TBA.Bridge.LinesAxis
open Main Q.Generic Lines
open Q.Generic.ABA.Limit (s c)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff)

/-! ### Boundary terms modulo 2π -/

section Shift
variable {L k : ℕ} {z : ℂ} {t : ℝ}

theorem transferZ_shift (ψ g : ℝ) (m : ℤ) : transferZ true L k z t (ψ + m * (2*π)) g = transferZ true L k z t ψ g := by
  simp only [transferZ, Q.Generic.ABA.Limit.periodicTransfer, twist_shift]

theorem equationZ_shift (ψ g : ℝ) (m : ℤ) : equationZ true L k z t (ψ + m * (2*π)) g = equationZ true L k z t ψ g := by
  funext τ
  simp only [equationZ, twist_shift]

/-- Joint eigenbases and their polynomials depend on the twist modulo 2π. -/
theorem fixedZ_same {d c : Boundary} (h : Same d c) {V : Frame L k} {f : Values L k} {q : Coeff L k}
    (h1 : FixedZ d.per L k z t d.fst d.snd V f q) : FixedZ c.per L k z t c.fst c.snd V f q := by
  cases d <;> cases c
  · obtain ⟨m, rfl⟩ := h
    intro i
    obtain ⟨h2, h3⟩ := h1 i
    simp only [Boundary.per, Boundary.fst, Boundary.snd, transferZ_shift, equationZ_shift] at h2 h3 ⊢
    exact ⟨h2, h3⟩
  · exact h.elim
  · exact h.elim
  · obtain ⟨rfl, rfl⟩ := h
    exact h1

theorem poly_same {s c : ℂ → ℂ} {d d' : Boundary} (h : Same d d') (q : Fin (k+1) → ℂ) (x : ℂ) :
    Bax.poly s c q (ends d.per d.fst d.snd) x = Bax.poly s c q (ends d'.per d'.fst d'.snd) x := by
  cases d <;> cases d' <;> first | rfl | exact h.elim
end Shift

/-! ### The frame of a sector -/

section Sectors
variable {J h' Δ b z ν : ℝ} {neg : Bool} {e : Boundary} {n : ℕ} {z₀ : ℂ} {R : Regime}

/-- **The frame of the sector N = M** for joint eigenvectors with the roots r. -/
theorem frame_existsZ (B : JointBasis J h' (turn neg Δ) e n) {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ R.E}
    (hr : RootsZ z₀ R B r) {M : ℕ} (hM : M ≤ n+2) :
    ∃ (σ : Sector (n+2) (min M (n+2-M)) ≃ {i // B.M i = M}) (V : Frame (n+2) (min M (n+2-M)))
      (f : Values (n+2) (min M (n+2-M))) (q : Coeff (n+2) (min M (n+2-M))),
      FixedZ ((e.conv J neg fun _ => M).at (n+2)).per (n+2) (min M (n+2-M)) z₀ R.t ((e.conv J neg fun _ => M).at (n+2)).fst
        ((e.conv J neg fun _ => M).at (n+2)).snd V f q ∧
      ∀ s', V s' = restr (min M (n+2-M)) (turned neg (decide (n+2 < 2*M)) (B.ψ (σ s'))) ∧
        ∃ C : ℂ, C ≠ 0 ∧ ∀ x, Bax.poly (s z₀) (c z₀) (q s') (ends ((e.conv J neg fun _ => M).at (n+2)).per
          ((e.conv J neg fun _ => M).at (n+2)).fst ((e.conv J neg fun _ => M).at (n+2)).snd) x = C * R.Q (r (σ s')) x := by
  classical
  have hl : ∀ i, B.M i = M → IsLineZ z₀ R (n+2) (min M (n+2-M)) ((e.conv J neg fun _ => M).at (n+2))
      (turned neg (decide (n+2 < 2*M)) (B.ψ i)) (r i) := by
    rintro i rfl
    exact hr i
  have hs : ∀ i, B.M i = M → ∀ σ, turned neg (decide (n+2 < 2*M)) (B.ψ i) σ ≠ 0 → Bethe.numberDown σ = min M (n+2-M) := by
    rintro i rfl
    exact turned_supp (basis_supp B i) hM neg
  let σ : Sector (n+2) (min M (n+2-M)) ≃ {i // B.M i = M} := Fintype.equivOfCardEq (sec_card B hM)
  let v : Sector (n+2) (min M (n+2-M)) → EuclideanSpace ℂ (Sector (n+2) (min M (n+2-M))) :=
    fun s' => restr (min M (n+2-M)) (turned neg (decide (n+2 < 2*M)) (B.ψ (σ s')))
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro s1 s2
    rw [← restr_inner (hs _ (σ s1).2), turned_inner, B.orth]
    exact if_congr (Subtype.val_injective.eq_iff.trans σ.injective.eq_iff) rfl rfl
  have hv := ho.linearIndependent.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm
  choose f q C hf hq hC hQ using fun s' => hl _ (σ s').2
  have h1 : ∀ s', OrthonormalBasis.mk ho hv.ge s' = v s' := fun s' => congrFun (OrthonormalBasis.coe_mk ho hv.ge) s'
  refine ⟨σ, OrthonormalBasis.mk ho hv.ge, fun s' => flipU _ R.t (f s'), q, fun s' => ⟨fun u => ?_, equation_of_tq (hq s')⟩,
    fun s' => ⟨h1 s', C s', hC s', fun x => ?_⟩⟩
  · rw [h1]
    exact joint_of_tau (hf s') u
  · rw [← hQ, eval_eqZ]

variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]

/-- The energies `levelsD` of the frame vectors are the energies of the eigenvectors, with the sign of the conjugation. -/
theorem levels_eqZ (hJ : J ≠ 0) (B : JointBasis J h' (turn neg Δ) e n) {M : ℕ} (hM : M ≤ n+2) (hk : m (n+2) = min M (n+2-M))
    {σ : Sector (n+2) (m (n+2)) ≃ {i // B.M i = M}} {V : ∀ L, Frame L (m L)}
    (hV : ∀ s', V (n+2) s' = restr (m (n+2)) (turned neg (decide (n+2 < 2*M)) (B.ψ (σ s')))) {d : Boundary}
    (hd : Same ((e.conv J neg fun _ => M).at (n+2)) d) (s' : Sector (n+2) (m (n+2))) :
    levelsD Δ d.per d.fst d.snd V (n+2) s' = turn neg (B.E (σ s')) := by
  have hs : ∀ τ, turned neg (decide (n+2 < 2*M)) (B.ψ (σ s')) τ ≠ 0 → Bethe.numberDown τ = m (n+2) := fun τ ht =>
    (turned_supp (M := M) (fun τ ht => (basis_supp B (σ s') τ ht).trans (σ s').2) hM neg τ ht).trans hk.symm
  have h1 : (Gibbs.Bond.liftVector (spinBasis (V (n+2)) s')).ofLp = turned neg (decide (n+2 < 2*M)) (B.ψ (σ s')) :=
    lift_frame hs (hV s')
  have h2 := boldH_turned (neg := neg) (M := fun _ => M) hJ (B.energy (σ s'))
  rw [hd.ham, boldH_sel one_ne_zero, unit_one] at h2
  have h3 : reducedD Δ d.per d.fst d.snd (n+2) = Gibbs.Bond.reduced Δ (if d.per then 0 else d.fst) (if d.per then 0 else d.snd)
      (if d.per then d.fst else 0) d.per (n+2) := by cases d <;> rfl
  unfold levelsD
  rw [h3, h1, h2, dotProduct_smul, turned_inner, B.orth, ite_eq_left rfl]
  simp

open Classical in
theorem lawM_real {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, MeasurableSpace (ι L)] [∀ L, DiscreteMeasurableSpace (ι L)]
    (w : StringsIX.Prob.Weights ι) (L : ℕ) (S : Set (ι L)) : (lawM w L).real S = ∑ i, if i ∈ S then w.p L i else 0 := by
  have h1 : lawM w L S = ∑ i, ENNReal.ofReal (if i ∈ S then w.p L i else 0) := by
    rw [← lintegral_indicator_one (MeasurableSet.of_discrete), lint_lawM]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ S
    · rw [indicator_of_mem h, ite_eq_left h, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem h, ite_eq_right h, mul_zero, ENNReal.ofReal_zero]
  have h2 : ∀ i ∈ Finset.univ, 0 ≤ if i ∈ S then w.p L i else 0 := fun i _ => by
    split_ifs
    · exact w.pos L i
    · exact le_rfl
  rw [measureReal_def, h1, ← ENNReal.ofReal_sum_of_nonneg h2, ENNReal.toReal_ofReal (Finset.sum_nonneg h2)]

open Classical in
/-- **The laws of the two formulations.**  The Gibbs law of the frame of the sector at the parameter b is the Gibbs law (1.2) at
±b conditioned on N = M. -/
theorem law_eqZ (hJ : J ≠ 0) (B : JointBasis J h' (turn neg Δ) e n) {M : ℕ} (hM : M ≤ n+2) (hk : m (n+2) = min M (n+2-M))
    {σ : Sector (n+2) (m (n+2)) ≃ {i // B.M i = M}} {V : ∀ L, Frame L (m L)}
    (hV : ∀ s', V (n+2) s' = restr (m (n+2)) (turned neg (decide (n+2 < 2*M)) (B.ψ (σ s')))) {d : Boundary}
    (hd : Same ((e.conv J neg fun _ => M).at (n+2)) d) (T : Set (Spins (n+2))) :
    gibbsD Δ d.per d.fst d.snd V b (n+2) {s' | (σ s').1 ∈ T} = B.sector (turn neg b) z M T := by
  have hw : ∀ s', -b * levelsD Δ d.per d.fst d.snd V (n+2) s' = -(turn neg b) * B.E (σ s') := fun s' => by
    rw [levels_eqZ hJ B hM hk hV hd s']
    cases neg <;> simp [turn]
  have hsum : ∀ F : Spins (n+2) → ℝ, ∑ i ∈ Chain.sec B.toLib M, F i = ∑ s', F (σ s') := fun F => by
    rw [Finset.sum_subtype (Chain.sec B.toLib M) (p := fun i => B.M i = M) (fun i => Chain.mem_sec B.toLib) F]
    exact (Equiv.sum_comp σ fun i => F i.1).symm
  have hp : IsProbabilityMeasure (B.sector (turn neg b) z M) := B.sector_prob _ _ hM
  have h1 : (gibbsD Δ d.per d.fst d.snd V b (n+2)).real {s' | (σ s').1 ∈ T} = (B.sector (turn neg b) z M).real T := by
    rw [B.sector_eq, Chain.secLaw_real]
    unfold Chain.secZ Chain.wsum
    rw [Finset.sum_filter, hsum, hsum, Finset.sum_div]
    refine (lawM_real _ _ _).trans (Finset.sum_congr rfl fun s' _ => ?_)
    change (if (σ s').1 ∈ T then Gibbs.boltzmann (fun j => -b * levelsD Δ d.per d.fst d.snd V (n+2) j) s' else 0) = _
    unfold Gibbs.boltzmann
    simp only [hw]
    by_cases hU : (σ s').1 ∈ T
    · rw [ite_eq_left hU, ite_eq_left hU]; rfl
    · rw [ite_eq_right hU, ite_eq_right hU, zero_div]
  rw [← ofReal_measureReal, h1, ofReal_measureReal]
end Sectors

/-! ### All lengths -/

section All
variable {J h' Δ b ν : ℝ} {neg : Bool} {e : Boundary} {z₀ : ℂ} {R : Regime}

/-- min(M_{L-2}, L - M_{L-2}), and 0 for L < 2. -/
def fewZ (M : ℕ → ℕ) (L : ℕ) : ℕ := min (min (M (L-2)) L) (L - min (M (L-2)) L)

theorem fewZ_le (M : ℕ → ℕ) (L : ℕ) : fewZ M L ≤ L := by unfold fewZ; omega

theorem fewZ_eq {M : ℕ → ℕ} (hM : ∀ n, M n ≤ n+2) (n : ℕ) : fewZ M (n+2) = min (M n) (n+2-M n) := by
  have h1 := hM n
  change min (min (M n) (n+2)) (n+2 - min (M n) (n+2)) = _
  rw [min_eq_left h1]

theorem fewZ_limit {M : ℕ → ℕ} (hν : ν ≤ 1/2) (hM2 : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν))
    (hM : ∀ n, M n ≤ n+2) : Tendsto (fun L => (fewZ M L : ℝ) / L) atTop (𝓝 ν) := by
  refine (tendsto_add_atTop_iff_nat 2).1 ?_
  have h1 : Tendsto (fun n => min ((M n : ℝ) / (n+2 : ℕ)) (1 - (M n : ℝ) / (n+2 : ℕ))) atTop (𝓝 (min ν (1 - ν))) :=
    hM2.min (tendsto_const_nhds.sub hM2)
  rw [min_eq_left (by linarith)] at h1
  refine h1.congr fun n => ?_
  have h2 : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
  rw [fewZ_eq hM, Nat.cast_min, Nat.cast_sub (hM n), ← min_div_div_right h2.le, sub_div, div_self h2.ne']

theorem bad_cast {E : Type} {L m m' : ℕ} (Bad : ∀ (_ : ℕ) {m : ℕ}, (Fin m → E) → Prop) (h : m = m') (r : Fin m → E) :
    Bad L (fun i => r (Fin.cast h.symm i)) ↔ Bad L r := by
  subst h; rfl

theorem poly_cast {m m' : ℕ} (h : m = m') (r : Fin m → ℂ ⊕ R.E) : R.Q (fun i => r (Fin.cast h.symm i)) = R.Q r := by
  subst h; rfl

/-- **The laws conditioned on N = M_L.**  Let `Bad L r` be an event for the root lists r of the chain with L sites.  Assume that
for all boundary terms d, all sequences m_L ≤ L with m_L/L → ν and all joint eigenbases V_L of the sectors N = m_L with roots r_L
its probability under the Gibbs law tends to 0.  Then this holds for the laws `sector` of every joint eigenbasis of the
statement files with roots, for every M_L ≤ L with M_L/L → ν ≤ 1/2, both signs of the anisotropy and all real boundary terms. -/
theorem sector_tendstoZ (W : Model z₀ R Δ) (hJ : J ≠ 0) (B : ∀ n, JointBasis J h' (turn neg Δ) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E} (hw : ∀ n, RootsZ z₀ R (B n) (w n)) (hν : ν ≤ 1/2) {M : ℕ → ℕ}
    (hM : ∀ n, M n ≤ n+2) (hM2 : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) (z : ℝ)
    (Bad : ∀ (_ : ℕ) {m : ℕ}, (Fin m → ℂ ⊕ R.E) → Prop)
    (H : ∀ (d : Boundary), (ends d.per d.fst d.snd).r = e.r → ∀ (m : ℕ → ℕ) [∀ L, Nonempty (Sector L (m L))]
      (V : ∀ L, Frame L (m L)) (f : ∀ L, Values L (m L)) (q : ∀ L, Coeff L (m L)),
      (∀ L, FixedZ d.per L (m L) z₀ R.t d.fst d.snd (V L) (f L) (q L)) → (∀ L, m L ≤ L) →
      Tendsto (fun L => (m L : ℝ) / L) atTop (𝓝 ν) →
      ∀ r : ∀ L (_ : Sector L (m L)), Fin ((ends d.per d.fst d.snd).r * m L) → ℂ ⊕ R.E,
        (∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ x, Bax.poly R.s R.c (q L i) (ends d.per d.fst d.snd) x = C * R.Q (r L i) x) →
        Tendsto (fun L => gibbsD Δ d.per d.fst d.snd V b L {i | Bad L (r L i)}) atTop (𝓝 0)) :
    Tendsto (fun n => (B n).sector (turn neg b) z (M n) {i | Bad (n+2) (w n i)}) atTop (𝓝 0) := by
  classical
  let m := fewZ M
  have hm : ∀ L, m L ≤ L := fewZ_le M
  have hne : ∀ L, Nonempty (Sector L (m L)) := fun L => sector_index_nonempty (hm L)
  let cls : ℕ → Bool × Bool := fun n => (decide (n+2 < 2 * M n), decide (Odd (n+2)))
  let d : Bool × Bool → Boundary := fun x => rep J neg e x.1 x.2
  have hd : ∀ n, Same ((e.conv J neg fun _ => M n).at (n+2)) (d (cls n)) := fun n => same_rep J neg (fun _ => M n) e (n+2)
  have hr0 : ∀ x, (ends (d x).per (d x).fst (d x).snd).r = e.r := fun x => by
    have h1 : (ends (d x).per (d x).fst (d x).snd).r = (d x).r := by cases d x <;> rfl
    have h2 : (d x).r = e.r := by
      obtain ⟨x1, x2⟩ := x
      cases e <;> cases neg <;> cases x1 <;> cases x2 <;> rfl
    exact h1.trans h2
  have pick : ∀ (x : Bool × Bool) (L : ℕ), ∃ (V : Frame L (m L)) (f : Values L (m L)) (q : Coeff L (m L))
      (r : Sector L (m L) → Fin ((ends (d x).per (d x).fst (d x).snd).r * m L) → ℂ ⊕ R.E),
      FixedZ (d x).per L (m L) z₀ R.t (d x).fst (d x).snd V f q ∧
      (∀ i, ∃ C : ℂ, C ≠ 0 ∧ ∀ y, Bax.poly R.s R.c (q i) (ends (d x).per (d x).fst (d x).snd) y = C * R.Q (r i) y) ∧
      ∀ n, L = n+2 → cls n = x → ∀ V' : ∀ L, Frame L (m L), V' L = V →
        gibbsD Δ (d x).per (d x).fst (d x).snd V' b L {i | Bad L (r i)} =
          (B n).sector (turn neg b) z (M n) {i | Bad (n+2) (w n i)} := by
    intro x L
    by_cases hh : ∃ n, L = n+2 ∧ cls n = x
    · obtain ⟨n, rfl, rfl⟩ := hh
      have hk : m (n+2) = min (M n) (n+2-M n) := fewZ_eq hM n
      obtain ⟨σ, V, f, q, h1, h2⟩ := frame_existsZ (B n) (hw n) (hM n)
      revert σ V f q
      rw [← hk]
      intro σ V f q h1 h2
      have hc : ∀ s', e.r * (B n).minority (σ s') = (ends (d (cls n)).per (d (cls n)).fst (d (cls n)).snd).r * m (n+2) :=
        fun s' => by
          have h4 : (B n).minority (σ s') = min (M n) (n+2-M n) := by
            unfold JointBasis.minority
            rw [(σ s').2]
          rw [hr0, h4, ← hk]
      refine ⟨V, f, q, fun s' i => w n (σ s') (Fin.cast (hc s').symm i), fixedZ_same (hd n) h1, fun s' => ?_, ?_⟩
      · obtain ⟨-, C, hC, h3⟩ := h2 s'
        refine ⟨C, hC, fun y => ?_⟩
        rw [← poly_same (hd n), ← W.s_eq, ← W.c_eq, h3, poly_cast (hc s')]
      · intro n' hn _ V' hV
        obtain rfl : n = n' := by omega
        rw [← law_eqZ (z := z) hJ (B n) (hM n) hk (σ := σ) (V := V') (fun s' => by rw [hV]; exact (h2 s').1) (hd n)]
        congr 1
        ext s'
        exact bad_cast Bad (hc s') (w n (σ s'))
    · obtain ⟨V, f, h1⟩ := exists_jointZ W.real (d x).per L (m L) R.t (d x).fst (d x).snd
      obtain ⟨q, h2⟩ := h1.fixed W.real
      have h3 : ∀ i, ∃ (r : Fin ((ends (d x).per (d x).fst (d x).snd).r * m L) → ℂ ⊕ R.E) (C : ℂ), C ≠ 0 ∧
          ∀ y, Bax.poly R.s R.c (q i) (ends (d x).per (d x).fst (d x).snd) y = C * R.Q r y := fun i => by
        refine W.list _ fun h0 => ?_
        have h4 := tq_of_equation (h2 i).2
        refine h4.1 (funext fun y => ?_)
        rw [eval_eqZ, W.s_eq, W.c_eq]
        exact congrFun h0 y
      choose r hr using h3
      exact ⟨V, f, q, r, h2, hr, fun n a1 a2 => (hh ⟨n, a1, a2⟩).elim⟩
  choose V f q r h1 h2 h3 using pick
  have hv : ∀ x, Tendsto (fun L => gibbsD Δ (d x).per (d x).fst (d x).snd (V x) b L {i | Bad L (r x L i)}) atTop (𝓝 0) :=
    fun x => H (d x) (hr0 x) m (V x) (f x) (q x) (h1 x) hm (fewZ_limit hν hM2 hM) (r x) (h2 x)
  have hs : Tendsto (fun n => ∑ x : Bool × Bool, gibbsD Δ (d x).per (d x).fst (d x).snd (V x) b (n+2)
      {i | Bad (n+2) (r x (n+2) i)}) atTop (𝓝 0) := by
    have h4 := tendsto_finsetSum Finset.univ fun x _ => (tendsto_add_atTop_iff_nat 2).2 (hv x)
    rwa [Finset.sum_const_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) fun n => ?_
  dsimp only
  rw [← h3 (cls n) (n+2) n rfl rfl (V (cls n)) rfl]
  exact Finset.single_le_sum (f := fun x => gibbsD Δ (d x).per (d x).fst (d x).snd (V x) b (n+2) {i | Bad (n+2) (r x (n+2) i)})
    (fun x _ => zero_le) (Finset.mem_univ _)
end All

#print axioms fixedZ_same
#print axioms frame_existsZ
#print axioms levels_eqZ
#print axioms law_eqZ
#print axioms sector_tendstoZ
end XXZ.AnnalsGibbs.TBA.Bridge.LinesAxis
end
