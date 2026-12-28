import AnnalsGibbs.ClaudeTBAMainI4
import AnnalsGibbs.ClaudeTBAMainF3

/-!
Statement file for Theorem A(iii) (thm:main, 01_statement.tex, l. 122-127 and 144-160) at |Δ| < 1: the field z ≤ 0 with the
particle density ν, the uniqueness of the equilibrium solution, the relations (1.7), and the Yang–Yang variational principle.

The chain, (1.1), (1.2) and the two Gibbs laws are in `ClaudeTBAMainI`, the limits `ChainLimits` in `ClaudeTBAMainI4`; the table
of Definition 1.1 is in `ClaudeTBAMainE`, the solution `Equil` of (4.22) in `ClaudeTBAMainE2`, and the densities and the
competitors in `ClaudeTBAMainE3`.  `YYSumsP` says that S_YY, e and ν are the sums of their series, with integrable terms.  The
only fact about the finite chain that enters as a hypothesis is L⁻¹ log Z_L → P for all real b, z; by `pressure_rational_angles`
it suffices to have it at the rational angles.
`turn neg x` is x or -x: the chain has the anisotropy ±cos πα, 0 < α ≤ 1/2, the parameter ±b in (1.2) and the energy ±e per
site, (b,z) being the transformed parameters of l. 30-38.  For Δ = cos πα with 1/2 < α < 1 this is the case neg = true at the
angle 1-α, since -cos π(1-α) = cos πα.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Main

theorem turn_sub (neg : Bool) (a b : ℝ) : turn neg a - turn neg b = turn neg (a - b) := by
  cases neg
  · rfl
  · change -a - -b = -(a - b); ring

theorem abs_turn (neg : Bool) (a : ℝ) : |turn neg a| = |a| := by cases neg <;> simp [turn]

/-- **The pressure at the irrational angles** (08_easyplane.tex, l. 451-452 and 464-466).  If L⁻¹ log Z_L tends to the function P
of Proposition 4.6 for the chains with the anisotropy ±cos πα at every rational angle 0 < α ≤ 1/2, then it does so at every angle
0 < α ≤ 1/2.  The boundary terms are arbitrary and fixed. -/
theorem pressure_rational_angles {J h' : ℝ} (hJ : J ≠ 0) (neg : Bool) (e : Boundary) {b z : ℝ}
    (hr : ∀ α, 0 < α → α ≤ 1/2 → ¬ Irrational α → ∀ l T H : ℕ → ℝ → ℝ, Equil α b z l T H →
      Tendsto (fun n : ℕ => Real.log (partZ J h' (turn neg (Real.cos (π * α))) e (turn neg b) z n) / (n+2 : ℕ)) atTop
        (𝓝 (pressP α b z l)))
    {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {l T H : ℕ → ℝ → ℝ} (hS : Equil α b z l T H) :
    Tendsto (fun n : ℕ => Real.log (partZ J h' (turn neg (Real.cos (π * α))) e (turn neg b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressP α b z l)) := by
  by_cases hi : Irrational α
  swap
  · exact hr α h0 h hi l T H hS
  have h2 : α < 1/2 := lt_of_le_of_ne h fun e => by
    refine hi ⟨1/2, ?_⟩
    rw [e]; push_cast; rfl
  have hd : Dense {x : ℝ | ¬ Irrational x} := by
    refine Rat.denseRange_cast.mono ?_
    rintro x ⟨q, rfl⟩
    exact Rat.not_irrational q
  obtain ⟨a, h3, h4⟩ := mem_closure_iff_seq_limit.1 (hd.open_subset_closure_inter isOpen_Ioo ⟨h0, h2⟩ :
    α ∈ closure (Ioo 0 (1/2) ∩ {x : ℝ | ¬ Irrational x}))
  have h5 := (Plane.irrational_limit h0 h hi (fun n => (h3 n).1.1) (fun n => (h3 n).1.2.le) h4
    (tendsto_const_nhds (x := b)) (tendsto_const_nhds (x := z))).2.2.1
  rw [pressP_eq h0 h hS]
  have h6 : Tendsto (fun k => |b| * |Real.cos (π * α) - Real.cos (π * a k)|) atTop (𝓝 0) := by
    have hc : Continuous fun x : ℝ => |b| * |Real.cos (π * α) - Real.cos (π * x)| := by fun_prop
    have h61 : Tendsto (fun k => |b| * |Real.cos (π * α) - Real.cos (π * a k)|) atTop
        (𝓝 (|b| * |Real.cos (π * α) - Real.cos (π * α)|)) := (hc.tendsto α).comp h4
    rwa [sub_self, abs_zero, mul_zero] at h61
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, h7, h8⟩ := ((h6.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))).and
    (Metric.tendsto_nhds.1 h5 (ε/3) (by positivity))).exists
  have hk := hr (a k) (h3 k).1.1 (h3 k).1.2.le (h3 k).2 _ _ _ (equil_lib (h3 k).1.1 (h3 k).1.2.le b z)
  rw [pressP_eq (h3 k).1.1 (h3 k).1.2.le (equil_lib (h3 k).1.1 (h3 k).1.2.le b z)] at hk
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hk (ε/3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have e1 := Chain.freeE_lip hJ h' e.hm e.hp e.ang e.per (turn neg (Real.cos (π * α))) (turn neg (Real.cos (π * a k)))
    (turn neg b) z n
  unfold Chain.freeE at e1
  rw [turn_sub, abs_turn, abs_turn, ← partZ_eq, ← partZ_eq] at e1
  have e2 := hN n hn
  rw [Real.dist_eq] at e2 h8 ⊢
  rw [abs_lt] at e2 h8 ⊢
  rw [abs_le] at e1
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, h8.1, h8.2]

/-! ### The series of (1.7) -/

/-- **S_YY, e and ν as convergent series** over the types recorded in Definition 1.1 at the angle 0 < α ≤ 1/2, for total
densities T_j and densities ρ_j: S = Σ_j ∫T_jH₂(ρ_j/T_j) (1.7), e = 4π sin(πα) Σ_j σ_j∫K_{A_j}ρ_j (4.33) and ν = Σ_j u_j∫ρ_j.
The integrands are integrable, and the series converge absolutely. -/
structure YYSumsP (α : ℝ) (T ρ : ℕ → ℝ → ℝ) (S e ν : ℝ) : Prop where
  int_density : ∀ j, Listed α j → Integrable (ρ j)
  int_entropy : ∀ j, Listed α j → Integrable fun x => totP α T j x * H2P (ρ j x / totP α T j x)
  int_energy : ∀ j, Listed α j → Integrable fun x => KK₀ (entry α j).A x * ρ j x
  entropy : HasSum (fun j : {j // Listed α j} => ∫ x, totP α T j x * H2P (ρ j x / totP α T j x)) S
  energy : HasSum (fun j : {j // Listed α j} =>
    4 * π * Real.sin (π * α) * ((entry α j).σ * ∫ x, KK₀ (entry α j).A x * ρ j x)) e
  number : HasSum (fun j : {j // Listed α j} => ((entry α j).u : ℝ) * ∫ x, ρ j x) ν

/-- 0 < A_j < 1 for the recorded types. -/
theorem entry_width {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {j : ℕ} (hj : Listed α j) : 0 < (entry α j).A ∧ (entry α j).A < 1 := by
  have hL := Plane.isLen_len h0 h
  have h1 := listed_mem h0 h hj
  rw [(entry_eq hj).2.1]
  generalize kind α j = i at h1
  cases i with
  | U i =>
    have hI := (hL.adm h1.1 h1.2).inv i le_rfl
    exact ⟨hI.c_pos.trans_le hI.c_le, (hL.A_le h1.1 h1.2).trans_lt (by linarith)⟩
  | V i =>
    have hI := (hL.adm h1.1 h1.2.le).inv i le_rfl
    exact ⟨hI.c_pos, hI.c_le.trans_lt ((hL.A_le h1.1 h1.2.le).trans_lt (by linarith))⟩

/-- For every competitor S', e' and ν' are the sums of convergent series with integrable terms. -/
theorem series_plane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {T ρ : ℕ → ℝ → ℝ} (C : CompetesP α T ρ) :
    YYSumsP α T ρ (entrP α T ρ) (enerP α ρ) (numP α ρ) := by
  obtain ⟨⟨s1, -⟩, ⟨s2, -⟩, s3, -⟩ := sums_eq h0 h C
  refine ⟨C.int_ρ, fun j hj => ?_, fun j hj => ?_, s3.hasSum, s2.hasSum.mul_left _, s1.hasSum⟩
  · have hT : Integrable (totP α T j) := by
      unfold totP
      split_ifs with hr
      · exact C.int_T j hj.1 hr
      · have h1 := listed_mem h0 h hj
        unfold kind at h1
        rw [ite_eq_right hr] at h1
        exact C.int_T (j-1) h1.1 hj.2
    have h2 := Plane.ent_int hT (C.int_ρ j hj) (C.mem j hj)
    simpa only [Plane.ent, H2P_eq] using h2
  · obtain ⟨w0, w1⟩ := entry_width h0 h hj
    have hb : BM (KK₀ (entry α j).A) := ⟨(Plane.continuous_KK w0 w1).measurable, Plane.KK (entry α j).A 0, fun x => by
      rw [KK₀_eq, Real.norm_of_nonneg (Plane.KK_pos w0 w1 x).le]
      exact Plane.KK_le w0 w1 x⟩
    exact (mul_bm_int (C.int_ρ j hj) hb).congr (.of_forall fun x => mul_comm _ _)

/-! ### Theorem A(iii) -/

/-- **Theorem A(iii), anisotropy ±cos πα with 0 < α ≤ 1/2** (01_statement.tex, l. 124-127 and 144-155, (1.7)).  Let l, T, H solve
(4.22) for all b, z, and let P be the function of Proposition 4.6.  For every real b and 0 < ν ≤ 1/2 there is exactly one z ≤ 0
with p_z(b,z) = ν - 1/2.  At this z, with the densities ρ_j = T_jϑ_j of the types recorded in Definition 1.1: the equilibrium
solution is unique; Σ_j u_j∫ρ_j = ν; p = S_YY - be + z(ν - 1/2) with S_YY = Σ_j ∫T_jH₂(ρ_j/T_j) and
e = 4π sin(πα) Σ_j σ_j∫K_{A_j}ρ_j = -p_b; L⁻¹ log Tr_{N=M}e^{-b𝐇} → p - z(ν - 1/2) for every sequence M_L/L → ν, and the energy
per site tends to e in probability under both Gibbs laws (`ChainLimits`); and every competitor satisfies
S' - be' + z(ν' - 1/2) ≤ p with equality only at equilibrium.  The series for S_YY, e, ν and those for S', e', ν' of a competitor
converge, with integrable terms (`YYSumsP`). -/
theorem theorem_A_iii_easyPlane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z))
    {J h' : ℝ} {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π * α))) e n)
    (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h' (turn neg (Real.cos (π * α))) e (turn neg b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressP α b z (l b z)))) (b : ℝ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z →
      ∀ ρ : ℕ → ℝ → ℝ, ρ = rhoP α z (l b z) (T b z) →
      -- the equilibrium solution is unique
      (∀ l' T' H', Equil α b z l' T' H' → ∀ j, 1 ≤ j → Reached α j → l' j = l b z j ∧ T' j = T b z j ∧ H' j = H b z j) ∧
      -- (1.7), S = Σ_j ∫T_jH₂(ρ_j/T_j), en = 4π sin(πα) Σ_j σ_j∫K_{A_j}ρ_j, ν = Σ_j u_j∫ρ_j
      (∃ S en : ℝ, YYSumsP α (T b z) ρ S en ν ∧
        HasDerivAt (fun b => pressP α b z (l b z)) (-en) b ∧
        pressP α b z (l b z) = S - b * en + z * (ν - 1 / 2) ∧
        ChainLimits B (turn neg b) z ν (pressP α b z (l b z)) (turn neg en)) ∧
      -- the Yang–Yang principle
      CompetesP α (T b z) ρ ∧
      ∀ T' ρ', CompetesP α T' ρ' → ∃ S' e' ν' : ℝ, YYSumsP α T' ρ' S' e' ν' ∧
        S' - b * e' + z * (ν' - 1 / 2) ≤ pressP α b z (l b z) ∧
        (S' - b * e' + z * (ν' - 1 / 2) = pressP α b z (l b z) ↔
          ∀ j, Listed α j → totP α T' j =ᵐ[volume] totP α (T b z) j ∧ ρ' j =ᵐ[volume] ρ j) := by
  refine ⟨field_easyPlane h0 h hS b hν0 hν1, fun z hz hd ρ hρ => ?_⟩
  subst hρ
  obtain ⟨-, p1, p2, p3⟩ := proposition_4_6 h0 h hS b fun _ => hz
  obtain ⟨v1, v2⟩ := yang_yang_easyPlane h0 h (fun _ => hz) (hS b z)
  have e1 : numP α (rhoP α z (l b z) (T b z)) = ν := by linarith [p1.unique hd]
  have s1 := series_plane h0 h v1
  rw [e1] at p3 s1
  refine ⟨fun l' T' H' hS' j h1 h2 => ?_, ⟨_, _, s1, p2, p3, chainLimits_of hP B p2 hd hν0 (by linarith)⟩, v1,
    fun T' ρ' hc => ⟨_, _, _, series_plane h0 h hc, (v2 T' ρ' hc).2⟩⟩
  have h3 := (reached_iff h0 h j).1 h2
  obtain ⟨a1, a2, a3⟩ := hS'.eq_lib h0 h h1 h3
  obtain ⟨b1, b2, b3⟩ := (hS b z).eq_lib h0 h h1 h3
  exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩

/-- **Theorem A(iii), anisotropy Δ = cos πα with 1/2 < α < 1** (01_statement.tex, l. 32-38, 103-106, 124-127 and 144-155), in
the parameters b, z of the chain itself.  With l, T, H and the densities ρ_j at the angle 1-α and the parameters (-b,z) the
pressure is p(b,z) = P(1-α,-b,z), there is exactly one z ≤ 0 with p_z(b,z) = ν - 1/2, and at this z: the equilibrium solution is
unique; Σ_j u_j∫ρ_j = ν; p = S_YY - be + z(ν - 1/2) with S_YY = Σ_j ∫T_jH₂(ρ_j/T_j) and
e = -4π sin(π(1-α)) Σ_j σ_j∫K_{A_j}ρ_j = -p_b; the limits `ChainLimits` hold; and every competitor T', ρ' at the angle 1-α, with
e' = -4π sin(π(1-α)) Σ_j σ_j∫K_{A_j}ρ'_j, satisfies S' - be' + z(ν' - 1/2) ≤ p with equality only at equilibrium.  The series
converge, with integrable terms (`YYSumsP` at the angle 1-α, with -e in place of e). -/
theorem theorem_A_iii_easyPlane_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z))
    {J h' Δ : ℝ} (hΔ : Δ = Real.cos (π * α)) {e : Boundary} (B : ∀ n, JointBasis J h' Δ e n)
    (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h' Δ e b z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressP (1-α) (-b) z (l (-b) z)))) (b : ℝ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z →
      ∀ ρ : ℕ → ℝ → ℝ, ρ = rhoP (1-α) z (l (-b) z) (T (-b) z) →
      -- the equilibrium solution is unique
      (∀ l' T' H', Equil (1-α) (-b) z l' T' H' →
        ∀ j, 1 ≤ j → Reached (1-α) j → l' j = l (-b) z j ∧ T' j = T (-b) z j ∧ H' j = H (-b) z j) ∧
      HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, ρ j x) ν ∧
      -- (1.7), S = Σ_j ∫T_jH₂(ρ_j/T_j), en = -4π sin(π(1-α)) Σ_j σ_j∫K_{A_j}ρ_j, ν = Σ_j u_j∫ρ_j
      (∃ S en : ℝ, YYSumsP (1-α) (T (-b) z) ρ S (-en) ν ∧
        HasDerivAt (fun b => pressP (1-α) (-b) z (l (-b) z)) (-en) b ∧
        pressP (1-α) (-b) z (l (-b) z) = S - b * en + z * (ν - 1 / 2) ∧
        ChainLimits B b z ν (pressP (1-α) (-b) z (l (-b) z)) en) ∧
      -- the Yang–Yang principle
      CompetesP (1-α) (T (-b) z) ρ ∧
      ∀ T' ρ', CompetesP (1-α) T' ρ' → ∃ S' e' ν' : ℝ, YYSumsP (1-α) T' ρ' S' (-e') ν' ∧
        S' - b * e' + z * (ν' - 1 / 2) ≤ pressP (1-α) (-b) z (l (-b) z) ∧
        (S' - b * e' + z * (ν' - 1 / 2) = pressP (1-α) (-b) z (l (-b) z) ↔
          ∀ j, Listed (1-α) j → totP (1-α) T' j =ᵐ[volume] totP (1-α) (T (-b) z) j ∧ ρ' j =ᵐ[volume] ρ j) := by
  have h3 : 0 < 1 - α := by linarith
  have h4 : 1 - α ≤ 1/2 := by linarith
  obtain rfl : Δ = turn true (Real.cos (π * (1-α))) := by
    rw [hΔ, show π * (1-α) = π - π * α by ring, Real.cos_pi_sub]; exact (neg_neg _).symm
  have hP' : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h' (turn true (Real.cos (π * (1-α)))) e (turn true b) z n) /
      (n+2 : ℕ)) atTop (𝓝 (pressP (1-α) b z (l b z))) := fun b z => by
    have h5 := hP (-b) z
    rw [neg_neg] at h5
    exact h5
  obtain ⟨a1, a2⟩ := theorem_A_iii_easyPlane h3 h4 hS B hP' (-b) hν0 hν1
  refine ⟨a1, fun z hz hd ρ hρ => ?_⟩
  obtain ⟨b1, ⟨S, en, c1, c3, c4, c5⟩, b3, b4⟩ := a2 z hz hd ρ hρ
  rw [show turn true (-b) = b from neg_neg b] at c5
  have e3 : ∀ j : {j // Listed (1-α) j}, lenR α j = (entry (1-α) j).u := fun j => ite_eq_right (not_le.2 h1)
  have e4 : ∀ x y : ℝ, x - -b * y = x - b * -y := fun x y => by ring
  refine ⟨b1, by simpa only [e3] using c1.number, ⟨S, -en, by rwa [neg_neg], ?_, by rw [c4]; ring, c5⟩, b3, fun T' ρ' hc => ?_⟩
  · simpa [Function.comp_def] using c3.comp b (hasDerivAt_neg b)
  · obtain ⟨S', e', ν', d1, d2⟩ := b4 T' ρ' hc
    rw [e4] at d2
    exact ⟨S', -e', ν', by rwa [neg_neg], d2⟩

#print axioms pressure_rational_angles
#print axioms series_plane
#print axioms theorem_A_iii_easyPlane
#print axioms theorem_A_iii_easyPlane_large
end XXZ.AnnalsGibbs.TBA.Main
end
