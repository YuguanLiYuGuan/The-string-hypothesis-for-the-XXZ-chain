import AnnalsGibbs.ClaudeTBASecE

/-!
Spin reversal (01_statement.tex, l. 30-32, 122-126, 157-160).  Conjugation by ∏_j σ_j^x exchanges N and L - N.  It keeps the
form of the Hamiltonian (1.1), with (φ, h, h_±) replaced by (-φ, -h, -h_±), so that g_± = h_±/J is replaced by -g_±, and
Z_L(b,z) becomes Z_L(b,-z).  A basis of joint eigenvectors is carried to one of the reversed chain, with the eigenvalues E_i and
L - M_i, and the Gibbs laws at (b,z) and (b,-z), as well as the laws conditioned on N = m and N = L - m, agree.  At z = 0 the
conclusions for the two orientations of the spins, known for M ≤ L/2 only, combine to a conclusion for the full ensemble.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology Real Matrix ENNReal

namespace XXZ.AnnalsGibbs.TBA.Chain

variable {n : ℕ}

/-! ### The matrix ∏_j σ_j^x -/

/-- The configuration with all spins reversed. -/
def rev (σ : Conf n) : Conf n := fun i => !(σ i)

theorem rev_rev (σ : Conf n) : rev (rev σ) = σ := funext fun i => Bool.not_not (σ i)

theorem rev_inj {σ τ : Conf n} : rev σ = rev τ ↔ σ = τ :=
  ⟨fun h => by rw [← rev_rev σ, h, rev_rev], fun h => by rw [h]⟩

/-- The matrix ∏_j σ_j^x, with the entries ∏_j (σ^x)_{σ_j τ_j}. -/
def revX (n : ℕ) : Matrix (Conf n) (Conf n) ℂ := fun σ τ => ∏ j, pauliX (σ j) (τ j)

theorem revX_apply (σ τ : Conf n) : revX n σ τ = if τ = rev σ then 1 else 0 := by
  unfold revX
  by_cases h : τ = rev σ
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [h]
    unfold pauliX rev
    cases σ j <;> simp
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    unfold rev at hj
    unfold pauliX
    cases h1 : σ j <;> cases h2 : τ j <;> simp_all

theorem revX_mul (A : Matrix (Conf n) (Conf n) ℂ) (σ τ : Conf n) : (revX n * A) σ τ = A (rev σ) τ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (rev σ)]
  · rw [revX_apply, ite_eq_left rfl, one_mul]
  · intro ρ _ hρ
    rw [revX_apply, ite_eq_right hρ, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem mul_revX (A : Matrix (Conf n) (Conf n) ℂ) (σ τ : Conf n) : (A * revX n) σ τ = A σ (rev τ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (rev τ)]
  · rw [revX_apply, ite_eq_left (rev_rev τ).symm, mul_one]
  · intro ρ _ hρ
    rw [revX_apply, ite_eq_right fun h => hρ (by rw [h, rev_rev]), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Conjugation by ∏_j σ_j^x reverses the spins in both arguments. -/
theorem revX_conj (A : Matrix (Conf n) (Conf n) ℂ) (σ τ : Conf n) : (revX n * A * revX n) σ τ = A (rev σ) (rev τ) := by
  rw [mul_revX, revX_mul]

theorem revX_sq (n : ℕ) : revX n * revX n = 1 := by
  ext σ τ
  rw [revX_mul, revX_apply, rev_rev, Matrix.one_apply]
  by_cases h : σ = τ
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

theorem revX_adj (n : ℕ) : (revX n)ᴴ = revX n := by
  ext σ τ
  rw [Matrix.conjTranspose_apply, revX_apply, revX_apply]
  by_cases h : σ = rev τ
  · rw [ite_eq_left h, ite_eq_left (by rw [h, rev_rev]), star_one]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (by rw [h', rev_rev]), star_zero]

theorem revX_site (j : Fin n) (m : Matrix Bool Bool ℂ) :
    revX n * site j m * revX n = site j fun a b => m (!a) (!b) := by
  ext σ τ
  rw [revX_conj]
  unfold site rev
  by_cases h : ∀ i, i ≠ j → σ i = τ i
  · rw [ite_eq_left h, ite_eq_left fun i hi => by rw [h i hi]]
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun i hi => Bool.not_inj (h' i hi)]

theorem revX_mul_conj (A B : Matrix (Conf n) (Conf n) ℂ) :
    revX n * (A * B) * revX n = (revX n * A * revX n) * (revX n * B * revX n) := by
  calc _ = revX n * A * 1 * B * revX n := by simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← revX_sq]; simp only [Matrix.mul_assoc]

/-- S_j^z becomes -S_j^z. -/
theorem revX_sz (j : Fin n) : revX n * sz j * revX n = -sz j := by
  unfold sz
  rw [revX_site, ← neg_one_smul ℂ (site j _), ← site_smul]
  congr 1
  ext a b
  cases a <;> cases b <;> simp [pauliZ]

/-- S_j^+ and S_j^- are exchanged. -/
theorem revX_sp (j : Fin n) : revX n * sp j * revX n = sm j := by
  unfold sp sm
  rw [revX_site]
  congr 1
  ext a b
  cases a <;> cases b <;> simp [pauliX, pauliY]

theorem revX_sm (j : Fin n) : revX n * sm j * revX n = sp j := by
  rw [← revX_sp]
  calc _ = (revX n * revX n) * sp j * (revX n * revX n) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [revX_sq, Matrix.one_mul, Matrix.mul_one]

/-- N - L/2 becomes -(N - L/2). -/
theorem revX_num (n : ℕ) : revX n * num n * revX n = -num n := by
  unfold num
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_congr rfl fun j _ => revX_sz j,
    Finset.sum_neg_distrib]

/-- H_{j,k}(φ) becomes H_{j,k}(-φ). -/
theorem revX_bond (Δ φ : ℝ) (j k : Fin n) : revX n * bond Δ φ j k * revX n = bond Δ (-φ) j k := by
  have a1 : revX n * (sp j * sm k) * revX n = sm j * sp k := by rw [revX_mul_conj, revX_sp, revX_sm]
  have a2 : revX n * (sm j * sp k) * revX n = sp j * sm k := by rw [revX_mul_conj, revX_sp, revX_sm]
  have a3 : revX n * (sz j * sz k) * revX n = sz j * sz k := by rw [revX_mul_conj, revX_sz, revX_sz, neg_mul_neg]
  have a4 : revX n * (1 : Matrix (Conf n) (Conf n) ℂ) * revX n = 1 := by rw [Matrix.mul_one, revX_sq]
  have e1 : Complex.I * ((-φ : ℝ) : ℂ) = -(Complex.I * φ) := by push_cast; ring
  unfold bond
  rw [e1, neg_neg]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, a1, a2, a3, a4]
  rw [add_comm (Complex.exp (Complex.I * φ) • (sp j * sm k))]

/-- **Spin reversal of the Hamiltonian (1.1)**: conjugation by ∏_j σ_j^x replaces (φ, h, h_±) by (-φ, -h, -h_±). -/
theorem revX_physH (J h hL hR Δ φ : ℝ) (per : Bool) (n : ℕ) :
    revX (n+2) * physH J h hL hR Δ φ per n * revX (n+2) = physH J (-h) (-hL) (-hR) Δ (-φ) per n := by
  have b1 : revX (n+2) * (∑ j : Fin (n+1), bond Δ 0 j.castSucc j.succ) * revX (n+2) =
      ∑ j : Fin (n+1), bond Δ 0 j.castSucc j.succ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [revX_bond, neg_zero]
  unfold physH
  cases per
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, b1, revX_sz,
      revX_num]
    push_cast
    module
  · simp only [↓reduceIte, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, b1, revX_bond, revX_num]
    push_cast
    module

/-- **Spin reversal of 𝐇**: (φ, h_±) is replaced by (-φ, -h_±), that is g_± = h_±/J by -g_±. -/
theorem revX_bH (J h hL hR Δ φ : ℝ) (per : Bool) (n : ℕ) :
    revX (n+2) * bH J h hL hR Δ φ per n * revX (n+2) = bH J (-h) (-hL) (-hR) Δ (-φ) per n := by
  unfold bH
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, revX_physH, Matrix.mul_smul, Matrix.smul_mul, revX_num]
  push_cast
  module

/-! ### Partition functions -/

theorem revX_inv (n : ℕ) : (revX n)⁻¹ = revX n := Matrix.inv_eq_right_inv (revX_sq n)

theorem revX_unit (n : ℕ) : IsUnit (revX n) := IsUnit.of_mul_eq_one _ (revX_sq n)

theorem revX_exp (A : Matrix (Conf n) (Conf n) ℂ) :
    NormedSpace.exp (revX n * A * revX n) = revX n * NormedSpace.exp A * revX n := by
  have := Matrix.exp_conj (revX n) A (revX_unit n)
  rwa [revX_inv] at this

/-- Z_L(b,z) of the chain with the parameters (φ, h, h_±) is Z_L(b,-z) of the chain with (-φ, -h, -h_±). -/
theorem Zp_rev (J h hL hR φ : ℝ) (per : Bool) (Δ b z : ℝ) (n : ℕ) :
    Zp J h hL hR φ per Δ b z n = Zp J (-h) (-hL) (-hR) (-φ) per Δ b (-z) n := by
  have e : revX (n+2) * ((-b : ℂ) • bH J h hL hR Δ φ per n + (z : ℂ) • num (n+2)) * revX (n+2) =
      (-b : ℂ) • bH J (-h) (-hL) (-hR) Δ (-φ) per n + ((-z : ℝ) : ℂ) • num (n+2) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, revX_bH, revX_num]
    push_cast
    module
  unfold Zp
  rw [← e, revX_exp, Matrix.trace_mul_cycle, revX_sq, Matrix.one_mul]

theorem cnt_rev (σ : Conf n) : cnt (rev σ) + cnt σ = n := by
  unfold cnt rev
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => (by cases σ i <;> simp :
    (if (!σ i) = true then 1 else 0) + (if σ i = true then 1 else 0) = 1)]
  simp

/-- Tr_{N=m} e^{-b𝐇} is Tr_{N=L-m} e^{-b𝐇} of the reversed chain. -/
theorem secTr_rev (A : Matrix (Conf n) (Conf n) ℂ) (b : ℝ) {m : ℕ} (hm : m ≤ n) :
    secTr A b m = secTr (revX n * A * revX n) b (n - m) := by
  have e : (-b : ℂ) • (revX n * A * revX n) = revX n * ((-b : ℂ) • A) * revX n := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  unfold secTr
  rw [e, revX_exp]
  congr 1
  refine Finset.sum_nbij' rev rev (fun σ h => ?_) (fun σ h => ?_) (fun σ _ => rev_rev σ) (fun σ _ => rev_rev σ) fun σ _ => ?_
  · have := cnt_rev σ
    rw [Finset.mem_filter] at h ⊢
    exact ⟨Finset.mem_univ _, by omega⟩
  · have := cnt_rev σ
    rw [Finset.mem_filter] at h ⊢
    exact ⟨Finset.mem_univ _, by omega⟩
  · rw [revX_conj, rev_rev]

/-! ### Joint eigenvectors and the Gibbs laws -/

namespace EigBasis
variable {A : Matrix (Conf n) (Conf n) ℂ} (B : EigBasis A)

/-- The images of the joint eigenvectors under spin reversal, with the eigenvalues E_i and n - M_i. -/
def rev : EigBasis (revX n * A * revX n) where
  U := revX n * B.U
  E := B.E
  M i := n - B.M i
  unit := by
    rw [Matrix.conjTranspose_mul, revX_adj, Matrix.mul_assoc, ← Matrix.mul_assoc (revX n), revX_sq, Matrix.one_mul, B.unit]
  hE := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (revX n) (revX n), revX_sq, Matrix.one_mul, Matrix.mul_assoc, B.hE, Matrix.mul_assoc]
  hM := by
    have h1 : num n * revX n = -(revX n * num n) := by
      have h2 := congrArg (revX n * ·) (revX_num n)
      simp only [← Matrix.mul_assoc, revX_sq, Matrix.one_mul, Matrix.mul_neg] at h2
      exact h2
    have h3 : (Matrix.diagonal fun i => ((((n - B.M i : ℕ) : ℝ) - (n:ℝ)/2 : ℝ) : ℂ)) =
        -Matrix.diagonal fun i => ((((B.M i : ℕ) : ℝ) - (n:ℝ)/2 : ℝ) : ℂ) := by
      rw [Matrix.diagonal_neg]
      congr 1
      funext i
      rw [Nat.cast_sub (M_le B i)]
      push_cast; ring
    rw [← Matrix.mul_assoc, h1, h3, Matrix.neg_mul, Matrix.mul_assoc, B.hM, Matrix.mul_neg, Matrix.mul_assoc]

theorem rev_E (i : Conf n) : B.rev.E i = B.E i := rfl

theorem rev_M (i : Conf n) : B.rev.M i = n - B.M i := rfl

theorem rev_wt (b z : ℝ) (i : Conf n) : B.rev.wt b (-z) i = B.wt b z i := by
  unfold wt
  rw [rev_M, rev_E, Nat.cast_sub (M_le B i)]
  congr 1; ring

/-- The Gibbs law of the reversed chain at (b,-z) is that of the original chain at (b,z). -/
theorem rev_law (b z : ℝ) : B.rev.law b (-z) = B.law b z := by
  unfold law
  simp only [rev_wt]

/-- The law conditioned on N = m is the law of the reversed chain conditioned on N = n - m. -/
theorem rev_secLaw (b : ℝ) {m : ℕ} (hm : m ≤ n) : B.rev.secLaw b (n - m) = B.secLaw b m := by
  have h1 : {i | B.rev.M i = n - m} = {i | B.M i = m} := by
    ext i
    have := M_le B i
    change n - B.M i = n - m ↔ B.M i = m
    omega
  have h2 := B.rev_law b 0
  rw [neg_zero] at h2
  unfold secLaw
  rw [h1, h2]

end EigBasis

/-! ### The full ensemble at half filling -/

section Half
variable {J h hL hR Δ φ : ℝ} {per : Bool}

/-- The basis of the reversed chain. -/
def revB (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) (n : ℕ) : EigBasis (bH J (-h) (-hL) (-hR) Δ (-φ) per n) :=
  revX_bH J h hL hR Δ φ per n ▸ (B n).rev

theorem cast_eig {A A' : Matrix (Conf n) (Conf n) ℂ} (e : A = A') (B : EigBasis A) :
    (e ▸ B : EigBasis A').E = B.E ∧ (e ▸ B : EigBasis A').M = B.M ∧ (∀ b z, (e ▸ B : EigBasis A').law b z = B.law b z) ∧
      ∀ b m, (e ▸ B : EigBasis A').secLaw b m = B.secLaw b m := by
  subst e
  exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

variable (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n))

/-- The reversed basis has the eigenvalues E_i of 𝐇 and L - M_i of N, L = n+2, and the Gibbs laws at (b,z) and (b,-z) agree, as
do the laws conditioned on N = m and on N = L - m. -/
theorem revB_spec (n : ℕ) : (revB B n).E = (B n).E ∧ (∀ i, (revB B n).M i = n + 2 - (B n).M i) ∧
    (∀ b z, (revB B n).law b (-z) = (B n).law b z) ∧ ∀ b, ∀ m ≤ n + 2, (revB B n).secLaw b (n + 2 - m) = (B n).secLaw b m := by
  obtain ⟨h1, h2, h3, h4⟩ := cast_eig (revX_bH J h hL hR Δ φ per n) (B n).rev
  exact ⟨h1, fun i => congrFun h2 i, fun b z => (h3 b (-z)).trans ((B n).rev_law b z),
    fun b m hm => (h4 b _).trans ((B n).rev_secLaw b hm)⟩

/-- The law conditioned on N = m sees the states with M_i = m only. -/
theorem secLaw_mono {A : Matrix (Conf n) (Conf n) ℂ} (B : EigBasis A) (b : ℝ) (m : ℕ) {S S' : Set (Conf n)}
    (h : ∀ i, B.M i = m → i ∈ S → i ∈ S') : B.secLaw b m S ≤ B.secLaw b m S' := by
  unfold EigBasis.secLaw
  rw [cond_apply (meas_conf _), cond_apply (meas_conf _)]
  have e : {i | B.M i = m} ∩ S ⊆ {i | B.M i = m} ∩ S' := fun i hi => ⟨hi.1, h i hi.1 hi.2⟩
  exact mul_le_mul_right (measure_mono e) _

theorem secLaw_none {A : Matrix (Conf n) (Conf n) ℂ} (B : EigBasis A) (b : ℝ) {m : ℕ} (h : ∀ i, B.M i ≠ m) (S : Set (Conf n)) :
    B.secLaw b m S = 0 := by
  unfold EigBasis.secLaw
  have e : {i | B.M i = m} = ∅ := eq_empty_of_forall_notMem h
  rw [e, cond_empty]; rfl

/-- The failure events of both orientations: F_k in the sectors N ≤ L/2 and F'_k in the sectors N > L/2. -/
def bothSpins (F F' : ℕ → ∀ n, Set (Conf (n+2))) (k n : ℕ) : Set (Conf (n+2)) :=
  {i | 2 * (B n).M i ≤ n + 2 ∧ i ∈ F k n} ∪ {i | n + 2 < 2 * (B n).M i ∧ i ∈ F' k n}

/-- Half filling in fixed sectors (01_statement.tex, l. 157-159): let the failure events F_k have a conditional probability
tending to zero for some k, for every sequence M_L ≤ L/2 with M_L/L → 1/2, and let the events F'_k have this property for the
reversed chain.  The events decrease with k.  Then the events F_k in the sectors N ≤ L/2 and F'_k in the sectors N > L/2 have it
for every sequence M_L/L → 1/2. -/
theorem half_sectors {b : ℝ} {F F' : ℕ → ∀ n, Set (Conf (n+2))}
    (hc : ∀ n, Antitone fun k => F k n) (hc' : ∀ n, Antitone fun k => F' k n)
    (hF : ∀ M : ℕ → ℕ, (∀ n, 2 * M n ≤ n + 2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 (1/2)) →
      ∃ k, Tendsto (fun n => (B n).secLaw b (M n) (F k n)) atTop (𝓝 0))
    (hF' : ∀ M : ℕ → ℕ, (∀ n, 2 * M n ≤ n + 2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 (1/2)) →
      ∃ k, Tendsto (fun n => (revB B n).secLaw b (M n) (F' k n)) atTop (𝓝 0))
    (M : ℕ → ℕ) (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 (1/2))) :
    ∃ k, Tendsto (fun n => (B n).secLaw b (M n) (bothSpins B F F' k n)) atTop (𝓝 0) := by
  have hp : ∀ n : ℕ, (0:ℝ) < (n+2 : ℕ) := fun n => by positivity
  have hh : Tendsto (fun n : ℕ => (((n + 2) / 2 : ℕ) : ℝ) / (n+2 : ℕ)) atTop (𝓝 (1/2)) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n+2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp len_atTop
    have h2 : Tendsto (fun n : ℕ => (1/2 : ℝ) - 1 / ((n+2 : ℕ) : ℝ)) atTop (𝓝 (1/2)) := by
      have := (tendsto_const_nhds (x := (1/2 : ℝ))).sub h1
      rwa [sub_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 (tendsto_const_nhds (x := (1/2 : ℝ))) (fun n => ?_) fun n => ?_
    · have h3 : ((n + 2 : ℕ) : ℝ) ≤ 2 * (((n + 2) / 2 : ℕ) : ℝ) + 1 := by
        have : n + 2 ≤ 2 * ((n + 2) / 2) + 1 := by omega
        exact_mod_cast this
      change (1/2 : ℝ) - 1 / ((n+2 : ℕ) : ℝ) ≤ (((n + 2) / 2 : ℕ) : ℝ) / (n+2 : ℕ)
      rw [le_div_iff₀ (hp n), sub_mul, one_div_mul_cancel (hp n).ne']
      linarith
    · have h3 : 2 * (((n + 2) / 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
        have : 2 * ((n + 2) / 2) ≤ n + 2 := by omega
        exact_mod_cast this
      change (((n + 2) / 2 : ℕ) : ℝ) / (n+2 : ℕ) ≤ 1/2
      rw [div_le_iff₀ (hp n)]
      linarith
  have hr : Tendsto (fun n : ℕ => ((n + 2 - M n : ℕ) : ℝ) / (n+2 : ℕ)) atTop (𝓝 (1/2)) := by
    have h1 : Tendsto (fun n : ℕ => max (1 - (M n : ℝ) / (n+2 : ℕ)) 0) atTop (𝓝 (max (1 - 1/2) 0)) :=
      (tendsto_const_nhds.sub hM).max tendsto_const_nhds
    rw [show max (1 - 1/2 : ℝ) 0 = 1/2 by norm_num] at h1
    refine h1.congr fun n => ?_
    rcases le_total (M n) (n+2) with h | h
    · have h2 : (M n : ℝ) / (n+2 : ℕ) ≤ 1 := by
        rw [div_le_one (hp n)]; exact_mod_cast h
      rw [max_eq_left (by linarith), Nat.cast_sub h, sub_div, div_self (hp n).ne']
    · have h2 : 1 ≤ (M n : ℝ) / (n+2 : ℕ) := by
        rw [one_le_div (hp n)]; exact_mod_cast h
      rw [max_eq_right (by linarith), Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div]
  have hmin : ∀ {K : ℕ → ℕ}, Tendsto (fun n => (K n : ℝ) / (n+2 : ℕ)) atTop (𝓝 (1/2)) →
      Tendsto (fun n => ((min (K n) ((n + 2) / 2) : ℕ) : ℝ) / (n+2 : ℕ)) atTop (𝓝 (1/2)) := fun {K} hK => by
    have h1 := hK.min hh
    rw [min_self] at h1
    refine h1.congr fun n => ?_
    rw [Nat.cast_min, min_div_div_right (hp n).le]
  obtain ⟨k₁, h1⟩ := hF (fun n => min (M n) ((n + 2) / 2)) (fun n => by omega) (hmin hM)
  obtain ⟨k₂, h2⟩ := hF' (fun n => min (n + 2 - M n) ((n + 2) / 2)) (fun n => by omega) (hmin hr)
  refine ⟨max k₁ k₂, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa only [add_zero] using h1.add h2)
    (fun n => zero_le) fun n => ?_⟩
  by_cases h3 : 2 * M n ≤ n + 2
  · refine le_trans ?_ le_self_add
    rw [show min (M n) ((n + 2) / 2) = M n by omega]
    refine secLaw_mono (B n) b (M n) fun i hi hS => ?_
    rcases hS with hS | hS
    · exact hc n (le_max_left k₁ k₂) hS.2
    · have : n + 2 < 2 * (B n).M i := hS.1
      omega
  · refine le_trans ?_ le_add_self
    by_cases h4 : M n ≤ n + 2
    · rw [show min (n + 2 - M n) ((n + 2) / 2) = n + 2 - M n by omega, (revB_spec B n).2.2.2 b (M n) h4]
      refine secLaw_mono (B n) b (M n) fun i hi hS => ?_
      rcases hS with hS | hS
      · have : 2 * (B n).M i ≤ n + 2 := hS.1
        omega
      · exact hc' n (le_max_right k₁ k₂) hS.2
    · have h5 : ∀ i, (B n).M i ≠ M n := fun i hi => h4 (by rw [← hi]; exact M_le (B n) i)
      rw [secLaw_none (B n) b h5]
      exact zero_le

/-- **Half filling** (14_limits.tex, l. 9-10, 15-22; 01_statement.tex, l. 157-159).  Let N/L → 1/2 in the full ensemble at
(b,z).  Let the failure events F_k have a conditional probability tending to zero for some k, for every sequence M_L ≤ L/2 with
M_L/L → 1/2, and let the events F'_k have this property for the reversed chain.  Then for some k the probability of failure in
the full ensemble, with F_k in the sectors N ≤ L/2 and F'_k in the sectors N > L/2, tends to zero.  The events decrease with
k. -/
theorem half_filling {b z : ℝ} (hN : DensityTo B b z (1/2)) {F F' : ℕ → ∀ n, Set (Conf (n+2))}
    (hc : ∀ n, Antitone fun k => F k n) (hc' : ∀ n, Antitone fun k => F' k n)
    (hF : ∀ M : ℕ → ℕ, (∀ n, 2 * M n ≤ n + 2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 (1/2)) →
      ∃ k, Tendsto (fun n => (B n).secLaw b (M n) (F k n)) atTop (𝓝 0))
    (hF' : ∀ M : ℕ → ℕ, (∀ n, 2 * M n ≤ n + 2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 (1/2)) →
      ∃ k, Tendsto (fun n => (revB B n).secLaw b (M n) (F' k n)) atTop (𝓝 0)) :
    ∃ k, Tendsto (fun n => (B n).law b z ({i | 2 * (B n).M i ≤ n + 2 ∧ i ∈ F k n} ∪ {i | n + 2 < 2 * (B n).M i ∧ i ∈ F' k n}))
      atTop (𝓝 0) :=
  full_of_sectors B hN (by norm_num) fun M hM => half_sectors B hc hc' hF hF' M hM

end Half

#print axioms revX_physH
#print axioms revX_bH
#print axioms Zp_rev
#print axioms secTr_rev
#print axioms EigBasis.rev_law
#print axioms EigBasis.rev_secLaw
#print axioms revB_spec
#print axioms half_sectors
#print axioms half_filling

end XXZ.AnnalsGibbs.TBA.Chain
end
