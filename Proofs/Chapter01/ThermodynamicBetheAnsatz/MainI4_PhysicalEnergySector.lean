import AnnalsGibbs.ClaudeTBAMainB2
import AnnalsGibbs.ClaudeTBAMainIb

/-!
Statement file for Theorem A(iii) (thm:main, 01_statement.tex, l. 122-127 and 144-160) at |Δ| ≥ 1: the field z ≤ 0 with the
particle density ν, the uniqueness of the equilibrium solution, the relations (1.7), and the Yang–Yang variational principle.

The chain, (1.1), (1.2) and the two Gibbs laws are in `ClaudeTBAMainI`, the equations (4.2)-(4.4) in `ClaudeTBAMainA`, the
pressure P of (4.8) and the competitors in `ClaudeTBAMainB`.  `YYSums` says that S_YY, e and ν are the sums of their series, with
integrable terms.  The only fact about the finite chain that enters as a hypothesis is L⁻¹ log Z_L → P for all real b, z.
`turn neg x` is x or -x: the chain has the anisotropy ±Δ, Δ ≥ 1, the parameter ±b in (1.2) and the energy ±e per site, (b,z) being
the transformed parameters of l. 30-38.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Matrix

namespace XXZ.AnnalsGibbs.TBA.Main

/-! ### The limits for the finite chain -/

/-- The limits in Theorem A(iii) for the chain with the parameters b, z of (1.2), the particle density ν, the pressure p and the
energy en per site in the normalization of 𝐇. -/
structure ChainLimits {J h Δ : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h Δ e n) (b z ν p en : ℝ) : Prop where
  /-- (1.7), third line: L⁻¹ log Tr_{N=M} e^{-b𝐇} → p - z(ν - 1/2) for every sequence M_L/L → ν. -/
  free : ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
    Tendsto (fun n => Real.log (sectorTr J h Δ e b n (M n)) / (n+2 : ℕ)) atTop (𝓝 (p - z * (ν - 1/2)))
  /-- N/L → ν in probability in the full ensemble. -/
  number : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs b z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0)
  /-- E/L → en in probability in the full ensemble. -/
  energy : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs b z {i | ε ≤ |(B n).E i / (n+2 : ℕ) - en|}) atTop (𝓝 0)
  /-- E/L → en in probability under the law conditioned on N = M_L, for every sequence M_L/L → ν. -/
  energyM : ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => (B n).sector b z (M n) {i | ε ≤ |(B n).E i / (n+2 : ℕ) - en|}) atTop (𝓝 0)

theorem chainLimits_of {J h Δ : ℝ} {e : Boundary} {neg : Bool} {P : ℝ → ℝ → ℝ}
    (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h Δ e (turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (P b z)))
    (B : ∀ n, JointBasis J h Δ e n) {b z en ν : ℝ} (hb : HasDerivAt (fun b => P b z) (-en) b)
    (hz : HasDerivAt (fun z => P b z) (ν - 1/2) z) (h0 : 0 < ν) (h1 : ν < 1) :
    ChainLimits B (turn neg b) z ν (P b z) (turn neg en) where
  free _ hM := (sector_limits hP B hb hz h0 h1 hM).1
  number := (gibbs_limits hP B hb hz).1
  energy := (gibbs_limits hP B hb hz).2
  energyM _ hM := (sector_limits hP B hb hz h0 h1 hM).2

/-- **The physical energy** (01_statement.tex, l. 159-160): ψ_i is an eigenvector of H with the eigenvalue
-JE_i/2 + h(M_i - L/2), and the eigenvalue divided by L tends to -J en/2 + h(ν - 1/2) in probability in the full ensemble.  For
en = ±e and J₀ = ±J this is -J₀e/2 + h(ν - 1/2), with the transformed parameter J₀. -/
theorem physical_energy {J h Δ : ℝ} (hJ : J ≠ 0) {e : Boundary} {B : ∀ n, JointBasis J h Δ e n} {b z ν p en : ℝ}
    (hL : ChainLimits B b z ν p en) :
    (∀ n i, chainH J h Δ e n *ᵥ (B n).ψ i =
      ((-J * (B n).E i / 2 + h * ((B n).M i - ((n+2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • (B n).ψ i) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs b z {i | ε ≤
      |(-J * (B n).E i / 2 + h * ((B n).M i - ((n+2 : ℕ) : ℝ) / 2)) / (n+2 : ℕ) - (-J * en / 2 + h * (ν - 1/2))|})
        atTop (𝓝 0) := by
  refine ⟨fun n i => ?_, fun ε hε => ?_⟩
  · have e1 : chainH J h Δ e n = (-(J:ℂ)/2) • boldH J h Δ e n + (h:ℂ) • (numN (n+2) - (((n+2 : ℕ) : ℂ)/2) • 1) := by
      unfold boldH
      rw [smul_smul, show (-(J:ℂ)/2) * (-2 / J) = 1 by have : (J:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hJ; field_simp, one_smul]
      abel
    rw [e1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, (B n).energy i, (B n).number i, smul_smul, ← sub_smul, smul_smul, ← add_smul]
    congr 1
    push_cast; ring
  · have c0 : 0 < 1 + |J| + |h| := by positivity
    have h1 := hL.energy (ε / (1 + |J| + |h|)) (by positivity)
    have h2 := hL.number (ε / (1 + |J| + |h|)) (by positivity)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun n => zero_le) fun n =>
      (measure_mono fun i hi => ?_).trans (measure_union_le _ _)
    by_contra hn
    rw [mem_union, not_or] at hn
    have k1 : |(B n).E i / (n+2 : ℕ) - en| < ε / (1 + |J| + |h|) := not_le.1 hn.1
    have k2 : |((B n).M i : ℝ) / (n+2 : ℕ) - ν| < ε / (1 + |J| + |h|) := not_le.1 hn.2
    have k3 : ε ≤ |(-J * (B n).E i / 2 + h * ((B n).M i - ((n+2 : ℕ) : ℝ) / 2)) / (n+2 : ℕ) - (-J * en / 2 + h * (ν - 1/2))| := hi
    have hn0 : (((n+2 : ℕ) : ℝ)) ≠ 0 := by positivity
    have e1 : (-J * (B n).E i / 2 + h * ((B n).M i - ((n+2 : ℕ) : ℝ) / 2)) / (n+2 : ℕ) - (-J * en / 2 + h * (ν - 1/2)) =
        -(J/2) * ((B n).E i / (n+2 : ℕ) - en) + h * (((B n).M i : ℝ) / (n+2 : ℕ) - ν) := by
      field_simp; ring
    rw [e1] at k3
    have k4 := k3.trans (abs_add_le _ _)
    rw [abs_mul, abs_mul, abs_neg, abs_div, abs_two] at k4
    have k5 : ε / (1 + |J| + |h|) * (1 + |J| + |h|) = ε := div_mul_cancel₀ _ c0.ne'
    have q : 0 < ε / (1 + |J| + |h|) := by positivity
    nlinarith [abs_nonneg J, abs_nonneg h, mul_le_mul_of_nonneg_left k1.le (abs_nonneg J),
      mul_le_mul_of_nonneg_left k2.le (abs_nonneg h), mul_nonneg (abs_nonneg J) (abs_nonneg ((B n).E i / (n+2 : ℕ) - en))]

/-- **The physical energy in the sectors** (01_statement.tex, l. 128-129 and 159-160): under the law conditioned on N = M_L the
eigenvalue of H divided by L tends to -J en/2 + h(ν - 1/2) in probability, for every sequence M_L/L → ν. -/
theorem physical_energy_sector {J h Δ : ℝ} {e : Boundary} {B : ∀ n, JointBasis J h Δ e n} {b z ν p en : ℝ}
    (hL : ChainLimits B b z ν p en) {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).sector b z (M n) {i | ε ≤
      |(-J * (B n).E i / 2 + h * ((B n).M i - ((n+2 : ℕ) : ℝ) / 2)) / (n+2 : ℕ) - (-J * en / 2 + h * (ν - 1/2))|})
        atTop (𝓝 0) := by
  intro ε hε
  have h1 := hL.energyM M hM (ε / (|J| + 1)) (by positivity)
  have h2 : ∀ᶠ n in atTop, |h * ((M n : ℝ) / (n+2 : ℕ) - ν)| < ε / 2 := by
    have h3 : Tendsto (fun n => h * ((M n : ℝ) / (n+2 : ℕ) - ν)) atTop (𝓝 0) := by
      simpa using (hM.sub_const ν).const_mul h
    simpa using (h3.abs).eventually (gt_mem_nhds (show |(0:ℝ)| < ε / 2 by simpa using half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun n => bot_le) ?_
  filter_upwards [h2] with n hn
  have h4 : (B n).sector b z (M n) {i | ε ≤ |(-J * (B n).E i / 2 + h * ((B n).M i - ((n+2 : ℕ) : ℝ) / 2)) / (n+2 : ℕ) -
      (-J * en / 2 + h * (ν - 1/2))|} ≤ (B n).sector b z (M n) ({i | ε / (|J| + 1) ≤ |(B n).E i / (n+2 : ℕ) - en|} ∪
        {i | (B n).M i ≠ M n}) := by
    refine measure_mono fun i hi => ?_
    by_cases h5 : (B n).M i = M n
    · left
      by_contra h6
      rw [mem_ofPred_eq, not_le] at h6
      have h7 : (0:ℝ) < (n+2 : ℕ) := by positivity
      have e1 : (-J * (B n).E i / 2 + h * ((B n).M i - ((n+2 : ℕ) : ℝ) / 2)) / (n+2 : ℕ) - (-J * en / 2 + h * (ν - 1/2)) =
          -J / 2 * ((B n).E i / (n+2 : ℕ) - en) + h * ((M n : ℝ) / (n+2 : ℕ) - ν) := by
        rw [h5]; field_simp; ring
      have h9 : |-J / 2 * ((B n).E i / (n+2 : ℕ) - en)| ≤ ε / 2 := by
        rw [abs_mul, abs_div, abs_neg, abs_two]
        have h10 : |J| * |(B n).E i / (n+2 : ℕ) - en| ≤ (|J| + 1) * (ε / (|J| + 1)) :=
          mul_le_mul (by linarith) h6.le (abs_nonneg _) (by positivity)
        rw [mul_div_cancel₀ _ (by positivity : |J| + 1 ≠ 0)] at h10
        linarith
      have h8 := (abs_add_le (-J / 2 * ((B n).E i / (n+2 : ℕ) - en)) (h * ((M n : ℝ) / (n+2 : ℕ) - ν))).trans_lt
        (show _ < ε by linarith)
      rw [← e1] at h8
      exact absurd hi (not_le.2 h8)
    · exact Or.inr h5
  refine h4.trans ((measure_union_le _ _).trans ?_)
  rw [sector_event B (G := {i | (B n).M i ≠ M n}) fun i hi => hi, add_zero]

/-! ### The series of (1.7) -/

/-- **S_YY, e and ν as convergent series**, for total densities T_j and densities ρ_j, j ≥ 1, at Δ ≥ 1: S = Σ_j ∫T_jH₂(ρ_j/T_j)
(1.7), e = 4πg Σ_j ∫a_jρ_j (4.8) and ν = Σ_j j∫ρ_j (4.7).  The integrands are integrable, and the series converge absolutely. -/
structure YYSums {X : Type*} [MeasureSpace X] (a : ℕ → X → ℝ) (g : ℝ) (T ρ : ℕ → X → ℝ) (S e ν : ℝ) : Prop where
  int_density : ∀ j, 1 ≤ j → Integrable (ρ j)
  int_entropy : ∀ j, 1 ≤ j → Integrable fun x => T j x * H2 (ρ j x / T j x)
  int_energy : ∀ j, 1 ≤ j → Integrable fun x => a j x * ρ j x
  entropy : HasSum (fun j : ℕ => ∫ x, T (j+1) x * H2 (ρ (j+1) x / T (j+1) x)) S
  energy : HasSum (fun j : ℕ => 4 * π * g * ∫ x, a (j+1) x * ρ (j+1) x) e
  number : HasSum (fun j : ℕ => ((j:ℝ) + 1) * ∫ x, ρ (j+1) x) ν

section Series
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X] [SFinite (volume : Measure X)]
  [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant]
  {s : X → ℝ} {a : ℕ → X → ℝ} {g : ℝ} {l T : ℝ → ℝ → ℕ → X → ℝ}

/-- For every competitor S', e' and ν' are the sums of convergent series with integrable terms, from the library's statement. -/
theorem series_of (h : VariationalStatement volume s a g l T) {H' T' : ℕ → X → ℝ} (hc : Competes s H' T') :
    YYSums a g T' (fun j x => T' j x - H' j x) (entropyS H' T') (energyE a g H' T') (densityN H' T') := by
  have h1 := h.finite H' T' (competes_iff.1 hc)
  obtain ⟨c, -, -, h2⟩ := (mass_of h hc).2.2.2
  obtain ⟨e1, e2, -⟩ := energy_of h hc
  refine ⟨fun j hj => ((mass_of h hc).1 j hj).1, fun j hj => ?_, e1, ?_, e2.hasSum.mul_left _, h2.summable.hasSum⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp only [H2_eq]
    exact h1.1 n
  · have h3 : Summable fun j : ℕ => ∫ x, T' (j+1) x * H2 ((T' (j+1) x - H' (j+1) x) / T' (j+1) x) := by
      simp only [H2_eq]
      exact h1.2
    exact h3.hasSum
end Series

/-! ### Theorem A(iii) -/

section Rows
variable {X : Type*} [AddCommGroup X] [MeasureSpace X]

theorem halfK_congr {s : X → ℝ} {f g : ℕ → X → ℝ} (h : ∀ i, 1 ≤ i → f i = g i) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    halfK s f j x = halfK s g j x := by
  unfold halfK
  rw [h (j+1) (by omega)]
  by_cases h3 : j = 1
  · simp only [h3, ite_true]
  · rw [h (j-1) (by omega)]

theorem eq43_congr {s : X → ℝ} {l l' T : ℕ → X → ℝ} (h : ∀ j, 1 ≤ j → l' j = l j) (h1 : Eq43 s l' T) : Eq43 s l T :=
  fun j hj x => (h1 j hj x).trans (congrArg _ (halfK_congr (fun i hi => funext fun y => by unfold hole; rw [h i hi]) hj x))

theorem sub_hole {l T ρ : ℕ → X → ℝ} (hρ : ∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) (j : ℕ) (x : X) :
    T j x - hole l T j x = ρ j x := by
  have h1 : 1 + Real.exp (l j x) ≠ 0 := by positivity
  rw [hρ]; unfold hole; field_simp; ring

end Rows

/-- **Theorem A(iii), Δ = ±1** (01_statement.tex, l. 124-127 and 144-155, (1.7)).  Let l, T solve (4.2)-(4.4) for all z, b, and
let P be the function (4.8).  For every real b and 0 < ν ≤ 1/2 there is exactly one z ≤ 0 with p_z(b,z) = ν - 1/2.  At this z,
with ρ_j = T_j/(1+e^{l_j}): the equilibrium solution is unique; Σ_j j∫ρ_j = ν;
p = S_YY - be + z(ν - 1/2) with S_YY = Σ_j ∫T_jH₂(ρ_j/T_j), e = 4πΣ_j ∫a_jρ_j = -p_b;
L⁻¹ log Tr_{N=M}e^{-b𝐇} → p - z(ν - 1/2) for every sequence M_L/L → ν, and the energy per site tends to e in probability under
both Gibbs laws (`ChainLimits`); and every competitor satisfies S' - be' + z(ν' - 1/2) ≤ p with equality only at equilibrium.
The series for S_YY, e, ν and those for S', e', ν' of a competitor converge, with integrable terms (`YYSums`). -/
theorem theorem_A_iii_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b)) (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b))
    {J h : ℝ} {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h (turn neg 1) e n)
    (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (turn neg 1) e (turn neg b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressureP sLin aLin 1 b (l z b)))) (b : ℝ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z →
      ∀ ρ : ℕ → ℝ → ℝ, (∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x))) →
      -- the equilibrium solution is unique
      (∀ l' T', Class44 z l' ∧ Eq42 sLin 1 b l' → BddRows T' ∧ Eq43 sLin l' T' →
        ∀ j, 1 ≤ j → l' j = l z b j ∧ T' j = T z b j) ∧
      -- (1.7), S = Σ_j ∫T_jH₂(ρ_j/T_j), en = 4πΣ_j ∫a_jρ_j, ν = Σ_j j∫ρ_j
      (∃ S en : ℝ, YYSums aLin 1 (T z b) ρ S en ν ∧
        HasDerivAt (fun b => pressureP sLin aLin 1 b (l z b)) (-en) b ∧
        pressureP sLin aLin 1 b (l z b) = S - b * en + z * (ν - 1 / 2) ∧
        ChainLimits B (turn neg b) z ν (pressureP sLin aLin 1 b (l z b)) (turn neg en)) ∧
      -- the Yang–Yang principle
      Competes sLin (hole (l z b) (T z b)) (T z b) ∧
      ∀ H' T', Competes sLin H' T' → ∃ S' e' ν' : ℝ, YYSums aLin 1 T' (fun j x => T' j x - H' j x) S' e' ν' ∧
        S' - b * e' + z * (ν' - 1 / 2) ≤ pressureP sLin aLin 1 b (l z b) ∧
        (S' - b * e' + z * (ν' - 1 / 2) = pressureP sLin aLin 1 b (l z b) ↔
          ∀ j, 1 ≤ j → H' j =ᵐ[volume] hole (l z b) (T z b) j ∧ T' j =ᵐ[volume] T z b j) := by
  have F := field_isotropic hl hT b h0 h1
  refine ⟨F.1, fun z hz hd ρ hρ => ?_⟩
  obtain ⟨f1, f2, f3⟩ := F.2 z hz hd
  obtain ⟨v1, v2, -, -⟩ := prop_4_3_isotropic hl hT hz b
  have V := variational_line hl hT
  have e1 : (fun j x => T z b j x - hole (l z b) (T z b) j x) = ρ := funext fun j => funext (sub_hole hρ j)
  have s1 := series_of V v1
  rw [e1, show densityN (hole (l z b) (T z b)) (T z b) = ν from f1.tsum_eq] at s1
  refine ⟨fun l' T' hl' hT' => ?_, ⟨_, _, s1, f2, f3, chainLimits_of hP B f2 hd h0 (by linarith)⟩, v1,
    fun H' T' hc => ⟨_, _, _, series_of V hc, (v2 H' T' hc).2⟩⟩
  obtain ⟨l₀, T₀, u1, u2, -⟩ := lemma_4_1_isotropic z
  have k1 : ∀ j, 1 ≤ j → l' j = l₀ b j := (u1 b).2.2 l' hl'.1 hl'.2
  have k2 : ∀ j, 1 ≤ j → l z b j = l₀ b j := (u1 b).2.2 _ (hl z b).1 (hl z b).2
  have k3 : ∀ j, 1 ≤ j → T' j = T₀ b j := (u2 b).2.2 T' hT'.1 (eq43_congr k1 hT'.2)
  have k4 : ∀ j, 1 ≤ j → T z b j = T₀ b j := (u2 b).2.2 _ (hT z b).1 (eq43_congr k2 (hT z b).2)
  exact fun j hj => ⟨(k1 j hj).trans (k2 j hj).symm, (k3 j hj).trans (k4 j hj).symm⟩

/-- **Theorem A(iii), anisotropy ±Δ with Δ > 1** (01_statement.tex, l. 124-127 and 144-155, (1.7)): the assertions of
`theorem_A_iii_isotropic` on the circle ℝ/2πℤ, with t = arcosh Δ and e = 4π sinh t Σ_j ∫a_jρ_j. -/
theorem theorem_A_iii_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir t) (Real.sinh t) b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir t) (l z b) (T z b))
    {J h : ℝ} {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h (turn neg Δ) e n)
    (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (turn neg Δ) e (turn neg b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b)))) (b : ℝ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b)) (ν - 1 / 2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (fun z => pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b)) (ν - 1 / 2) z →
      ∀ ρ : ℕ → AddCircle (2 * π) → ℝ, (∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x))) →
      -- the equilibrium solution is unique
      (∀ l' T', Class44 z l' ∧ Eq42 (sCir t) (Real.sinh t) b l' → BddRows T' ∧ Eq43 (sCir t) l' T' →
        ∀ j, 1 ≤ j → l' j = l z b j ∧ T' j = T z b j) ∧
      -- (1.7), S = Σ_j ∫T_jH₂(ρ_j/T_j), en = 4π sinh t Σ_j ∫a_jρ_j, ν = Σ_j j∫ρ_j
      (∃ S en : ℝ, YYSums (aCir t) (Real.sinh t) (T z b) ρ S en ν ∧
        HasDerivAt (fun b => pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b)) (-en) b ∧
        pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b) = S - b * en + z * (ν - 1 / 2) ∧
        ChainLimits B (turn neg b) z ν (pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b)) (turn neg en)) ∧
      -- the Yang–Yang principle
      Competes (sCir t) (hole (l z b) (T z b)) (T z b) ∧
      ∀ H' T', Competes (sCir t) H' T' →
        ∃ S' e' ν' : ℝ, YYSums (aCir t) (Real.sinh t) T' (fun j x => T' j x - H' j x) S' e' ν' ∧
        S' - b * e' + z * (ν' - 1 / 2) ≤ pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b) ∧
        (S' - b * e' + z * (ν' - 1 / 2) = pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b) ↔
          ∀ j, 1 ≤ j → H' j =ᵐ[volume] hole (l z b) (T z b) j ∧ T' j =ᵐ[volume] T z b j) := by
  have F := field_easyAxis hΔ ht hl hT b h0 h1
  refine ⟨F.1, fun z hz hd ρ hρ => ?_⟩
  obtain ⟨f1, f2, f3⟩ := F.2 z hz hd
  obtain ⟨v1, v2, -, -⟩ := prop_4_3_easyAxis hΔ ht hl hT hz b
  have V := variational_circle hΔ ht hl hT
  have e1 : (fun j x => T z b j x - hole (l z b) (T z b) j x) = ρ := funext fun j => funext (sub_hole hρ j)
  have s1 := series_of V v1
  rw [e1, show densityN (hole (l z b) (T z b)) (T z b) = ν from f1.tsum_eq] at s1
  refine ⟨fun l' T' hl' hT' => ?_, ⟨_, _, s1, f2, f3, chainLimits_of hP B f2 hd h0 (by linarith)⟩, v1,
    fun H' T' hc => ⟨_, _, _, series_of V hc, (v2 H' T' hc).2⟩⟩
  obtain ⟨l₀, T₀, u1, u2, -⟩ := lemma_4_1_easyAxis hΔ ht z
  have k1 : ∀ j, 1 ≤ j → l' j = l₀ b j := (u1 b).2.2 l' hl'.1 hl'.2
  have k2 : ∀ j, 1 ≤ j → l z b j = l₀ b j := (u1 b).2.2 _ (hl z b).1 (hl z b).2
  have k3 : ∀ j, 1 ≤ j → T' j = T₀ b j := (u2 b).2.2 T' hT'.1 (eq43_congr k1 hT'.2)
  have k4 : ∀ j, 1 ≤ j → T z b j = T₀ b j := (u2 b).2.2 _ (hT z b).1 (eq43_congr k2 (hT z b).2)
  exact fun j hj => ⟨(k1 j hj).trans (k2 j hj).symm, (k3 j hj).trans (k4 j hj).symm⟩

#print axioms physical_energy
#print axioms physical_energy_sector
#print axioms series_of
#print axioms theorem_A_iii_isotropic
#print axioms theorem_A_iii_easyAxis
end XXZ.AnnalsGibbs.TBA.Main
end
