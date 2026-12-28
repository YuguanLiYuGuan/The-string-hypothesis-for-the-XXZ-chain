import AnnalsGibbs.ClaudeTBASecA

/-!
Commutators of 𝐇 with the spin flips.  The Hamiltonian 𝐇 is a sum of terms on one or two sites, so that Σ_j S_j^*[𝐇,S_j] is bounded
by CL, with C independent of L (`rc_bH`).  In ClaudeTBASecC this gives that log Tr_{N=m} e^{-b𝐇} is Lipschitz in m on every window
ηL ≤ m ≤ (1-η)L, with a constant that does not depend on L.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real Matrix

namespace XXZ.AnnalsGibbs.TBA.Chain
variable {n : ℕ}

/-! ### One site -/

theorem site_ite (j : Fin n) (m : Matrix Bool Bool ℂ) (σ : Conf n) (b : Bool) : site j m σ (Function.update σ j b) = m (σ j) b := by
  unfold site
  rw [ite_eq_left fun i hi => (Function.update_of_ne hi _ _).symm, Function.update_self]

/-- A sum with a one-site operator. -/
theorem site_sum (j : Fin n) (m : Matrix Bool Bool ℂ) (σ : Conf n) {R : Type*} [AddCommMonoid R] {f : Conf n → R}
    (h : ∀ τ, site j m σ τ = 0 → f τ = 0) : ∑ τ, f τ = ∑ b, f (Function.update σ j b) := by
  have inj : Function.Injective fun b => Function.update σ j b := Function.update_injective σ j
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun b => Function.update σ j b)),
    Finset.sum_image fun a _ b _ h => inj h]
  intro τ _ hτ
  refine h τ ?_
  unfold site
  rw [ite_eq_right]
  intro h1
  refine hτ (Finset.mem_image.2 ⟨τ j, Finset.mem_univ _, funext fun i => ?_⟩)
  by_cases hi : i = j
  · subst hi; exact Function.update_self _ _ _
  · change Function.update σ j (τ j) i = τ i
    rw [Function.update_of_ne hi]; exact h1 i hi

theorem site_same (j : Fin n) (m m' : Matrix Bool Bool ℂ) : site j m * site j m' = site j (m * m') := by
  ext σ τ
  rw [Matrix.mul_apply, site_sum j m σ fun ρ h => by rw [h, zero_mul]]
  by_cases h : ∀ i, i ≠ j → σ i = τ i
  · have e1 : site j (m * m') σ τ = (m * m') (σ j) (τ j) := by unfold site; rw [ite_eq_left h]
    rw [e1, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [site_ite]
    congr 1
    unfold site
    rw [ite_eq_left fun i hi => by rw [Function.update_of_ne hi]; exact h i hi, Function.update_self]
  · have e1 : site j (m * m') σ τ = 0 := by unfold site; rw [ite_eq_right h]
    rw [e1]
    refine Finset.sum_eq_zero fun b _ => ?_
    have e2 : site j m' (Function.update σ j b) τ = 0 := by
      unfold site
      rw [ite_eq_right]
      exact fun h1 => h fun i hi => by have := h1 i hi; rwa [Function.update_of_ne hi] at this
    rw [e2, mul_zero]

theorem site_add (j : Fin n) (m m' : Matrix Bool Bool ℂ) : site j (m + m') = site j m + site j m' := by
  ext σ τ
  rw [Matrix.add_apply]
  unfold site
  split
  · rfl
  · rw [add_zero]

theorem site_smul (j : Fin n) (a : ℂ) (m : Matrix Bool Bool ℂ) : site j (a • m) = a • site j m := by
  ext σ τ
  rw [Matrix.smul_apply]
  unfold site
  split
  · rfl
  · rw [smul_zero]

theorem site_one (j : Fin n) : site j 1 = 1 := by
  ext σ τ
  by_cases e : σ = τ
  · subst e
    unfold site
    rw [ite_eq_left fun _ _ => rfl, Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne e]
    unfold site
    by_cases h1 : ∀ k, k ≠ j → σ k = τ k
    · rw [ite_eq_left h1, Matrix.one_apply_ne]
      exact fun h2 => e (funext fun k => by
        by_cases hk : k = j
        · rw [hk]; exact h2
        · exact h1 k hk)
    · rw [ite_eq_right h1]

theorem RC.site {c : ℝ} {m : Matrix Bool Bool ℂ} (h : RC c m) (j : Fin n) : RC c (site j m) := by
  have row : ∀ {m : Matrix Bool Bool ℂ}, (∀ a, ∑ b, ‖m a b‖ ≤ c) → ∀ σ : Conf n, ∑ τ, ‖Chain.site j m σ τ‖ ≤ c := fun {m} h σ => by
    rw [site_sum j m σ (f := fun τ => ‖Chain.site j m σ τ‖) fun τ h => by rw [h, norm_zero]]
    simp only [site_ite]
    exact h (σ j)
  refine ⟨row h.1, fun τ => ?_⟩
  have h1 := row h.adj.1 τ
  rw [← site_adj] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_)) h1
  rw [Matrix.conjTranspose_apply, norm_star]

theorem RC.diag {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} {d : ι → ℂ} (h : ∀ i, ‖d i‖ ≤ c) : RC c (Matrix.diagonal d) := by
  constructor
  · intro σ
    rw [Finset.sum_eq_single σ fun τ _ h1 => by rw [Matrix.diagonal_apply_ne _ h1.symm, norm_zero]]
    · rw [Matrix.diagonal_apply_eq]; exact h σ
    · exact fun h1 => absurd (Finset.mem_univ _) h1
  · intro τ
    rw [Finset.sum_eq_single τ fun σ _ h1 => by rw [Matrix.diagonal_apply_ne _ h1, norm_zero]]
    · rw [Matrix.diagonal_apply_eq]; exact h τ
    · exact fun h1 => absurd (Finset.mem_univ _) h1

theorem sm_adj (j : Fin n) : (sm j)ᴴ = sp j := by rw [← sp_adj, Matrix.conjTranspose_conjTranspose]

theorem rc_sp (j : Fin n) : RC 1 (sp j) := by
  refine RC.site ?_ j
  constructor <;> intro a <;> cases a <;> norm_num [pauliX, pauliY, Fintype.sum_bool]

theorem rc_sm (j : Fin n) : RC 1 (sm j) := by rw [← sp_adj]; exact (rc_sp j).adj

theorem rc_sz (j : Fin n) : RC (1/2) (sz j) := by
  rw [sz_diag]
  refine RC.diag fun σ => ?_
  split <;> norm_num

theorem sp_mul_sm (j : Fin n) : sp j * sm j = ((1/2 : ℝ) : ℂ) • (1 : Matrix (Conf n) (Conf n) ℂ) + sz j := by
  unfold sp sm sz
  rw [site_same, ← site_one j, ← site_smul, ← site_add]
  congr 1
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases a <;> cases b <;> norm_num [pauliX, pauliY, pauliZ]

theorem sm_mul_sp (j : Fin n) : sm j * sp j = ((1/2 : ℝ) : ℂ) • (1 : Matrix (Conf n) (Conf n) ℂ) - sz j := by
  rw [eq_sub_iff_add_eq]
  unfold sp sm sz
  rw [site_same, ← site_one j, ← site_smul, ← site_add]
  congr 1
  ext a b
  rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_bool]
  cases a <;> cases b <;> norm_num [pauliX, pauliY, pauliZ]

theorem sz_sm (j : Fin n) : sz j * sm j - sm j * sz j = (-1 : ℂ) • sm j := by
  rw [sub_eq_iff_eq_add]
  unfold sm sz
  rw [site_same, site_same, ← site_smul, ← site_add]
  congr 1
  ext a b
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_bool, Fintype.sum_bool]
  cases a <;> cases b <;> norm_num [pauliX, pauliY, pauliZ]

theorem sum_half (f : Fin n → Matrix (Conf n) (Conf n) ℂ) (s : ℂ) (h : ∀ j, f j = ((1/2 : ℝ) : ℂ) • 1 - s • sz j) :
    ∑ j, f j = ((n:ℝ)/2 : ℝ) • (1 : Matrix (Conf n) (Conf n) ℂ) + s • num n := by
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.smul_sum]
  unfold num
  rw [smul_neg, sub_eq_add_neg]
  congr 1
  ext σ τ
  simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

theorem num_sm (j : Fin n) : num n * sm j - sm j * num n = ((1 : ℝ) : ℂ) • sm j := by
  unfold num
  rw [neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum, sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single j]
  · rw [← neg_sub, sz_sm]; simp
  · intro k _ hk
    rw [sub_eq_zero]
    exact site_comm hk.symm _ _
  · exact fun h => absurd (Finset.mem_univ _) h

theorem num_sp (j : Fin n) : num n * sp j - sp j * num n = ((-1 : ℝ) : ℂ) • sp j := by
  have h := congrArg Matrix.conjTranspose (num_sm j)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, sm_adj,
    (num_herm n).eq, re_sa] at h
  rw [← neg_sub, h]
  simp

/-! ### The commutator with the Hamiltonian -/

section Com
variable {S : Fin n → Matrix (Conf n) (Conf n) ℂ}

theorem com_add (T T' : Matrix (Conf n) (Conf n) ℂ) : com S (T + T') = com S T + com S T' := by
  unfold com
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_add, Matrix.add_mul, Matrix.mul_add]
  congr 1
  abel

theorem com_smul (a : ℂ) (T : Matrix (Conf n) (Conf n) ℂ) : com S (a • T) = a • com S T := by
  unfold com
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.mul_smul]

theorem com_zero : com S 0 = 0 := by
  unfold com
  exact Finset.sum_eq_zero fun j _ => by rw [Matrix.zero_mul, Matrix.mul_zero, sub_zero, Matrix.mul_zero]

theorem com_sum {κ : Type*} (s : Finset κ) (T : κ → Matrix (Conf n) (Conf n) ℂ) : com S (∑ k ∈ s, T k) = ∑ k ∈ s, com S (T k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using com_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, com_add, ih]

/-- The terms of the sites where T acts trivially vanish. -/
theorem com_bound (hS : ∀ j, RC 1 (S j)) {T : Matrix (Conf n) (Conf n) ℂ} {c : ℝ} (hc : 0 ≤ c) (hT : RC c T) (F : Finset (Fin n))
    (h : ∀ j, j ∉ F → S j * T = T * S j) : RC (F.card * (2 * c)) (com S T) := by
  have e : com S T = ∑ j ∈ F, (S j)ᴴ * (T * S j - S j * T) := by
    unfold com
    refine (Finset.sum_subset (Finset.subset_univ F) fun j _ hj => ?_).symm
    rw [h j hj, sub_self, Matrix.mul_zero]
  rw [e]
  have h1 : ∀ j ∈ F, RC (2 * c) ((S j)ᴴ * (T * S j - S j * T)) := fun j _ => by
    have h2 := (hS j).adj.mul (by positivity) ((hT.mul zero_le_one (hS j)).sub ((hS j).mul hc hT))
    exact h2.mono (by linarith)
  have h3 := RC.sum F h1
  rwa [Finset.sum_const, nsmul_eq_mul] at h3

end Com

/-- The constant for one bond. -/
def cb (Δ : ℝ) : ℝ := 1 + |Δ| / 2

theorem cb_nonneg (Δ : ℝ) : 0 ≤ cb Δ := by unfold cb; positivity

theorem rc_bond (Δ φ : ℝ) (j k : Fin n) : RC (cb Δ) (bond Δ φ j k) := by
  unfold bond
  have e1 : ‖Complex.exp (-(Complex.I * φ))‖ = 1 := by
    rw [show -(Complex.I * φ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  have e2 : ‖Complex.exp (Complex.I * φ)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have h1 := ((((rc_sp j).mul zero_le_one (rc_sm k)).smul (Complex.exp (-(Complex.I * φ)))).add
    (((rc_sm j).mul zero_le_one (rc_sp k)).smul (Complex.exp (Complex.I * φ)))).smul (1/2)
  have h2 : RC (1/2) (sz j * sz k - (1/4 : ℂ) • (1 : Matrix (Conf n) (Conf n) ℂ)) := by
    rw [zz_diag]
    refine RC.diag fun σ => ?_
    rw [Complex.norm_real]
    split <;> norm_num
  refine (h1.add (h2.smul (Δ : ℂ))).mono (le_of_eq ?_)
  rw [e1, e2, Complex.norm_real, Real.norm_eq_abs]
  unfold cb
  norm_num
  ring

/-- A one-site operator commutes with the bonds that do not contain the site. -/
theorem bond_comm (Δ φ : ℝ) {i j k : Fin n} (h1 : i ≠ j) (h2 : i ≠ k) (m : Matrix Bool Bool ℂ) :
    site i m * bond Δ φ j k = bond Δ φ j k * site i m := by
  have c1 : ∀ m', Commute (site i m) (site j m') := fun m' => site_comm h1 _ _
  have c2 : ∀ m', Commute (site i m) (site k m') := fun m' => site_comm h2 _ _
  have h : Commute (site i m) (bond Δ φ j k) := by
    unfold bond
    refine Commute.add_right (Commute.smul_right (Commute.add_right (Commute.smul_right ?_ _) (Commute.smul_right ?_ _)) _)
      (Commute.smul_right (Commute.sub_right ?_ (Commute.smul_right (Commute.one_right _) _)) _)
    · exact (c1 _).mul_right (c2 _)
    · exact (c1 _).mul_right (c2 _)
    · exact (c1 _).mul_right (c2 _)
  exact h

variable (J h hL hR Δ φ : ℝ) (per : Bool)

/-- H without the field term. -/
def core (n : ℕ) : Matrix (Conf (n+2)) (Conf (n+2)) ℂ :=
  (J : ℂ) • ∑ j : Fin (n+1), bond Δ 0 j.castSucc j.succ +
    (if per then (J : ℂ) • bond Δ φ (Fin.last (n+1)) 0 else (-hL : ℂ) • sz 0 + (-hR : ℂ) • sz (Fin.last (n+1)))

theorem bH_core (n : ℕ) : bH J h hL hR Δ φ per n = (-2 / J : ℂ) • core J hL hR Δ φ per n := by
  unfold bH physH core
  rw [add_sub_cancel_right]

/-- The energy constant: |⟨v,𝐇v⟩| ≤ C L⟨v,v⟩ and the same for Σ_j S_j^*[𝐇,S_j]. -/
def cE : ℝ := |2 / J| * (|J| * (4 * cb Δ) + |hL| + |hR|)

theorem cE_nonneg : 0 ≤ cE J hL hR Δ := by
  have := cb_nonneg Δ
  unfold cE; positivity

theorem rc_core_aux {n : ℕ} {a b : ℝ} (hb : 0 ≤ b) (x : ℝ) (hx : 0 ≤ x) :
    |2 / J| * (a * (((n+1 : ℕ) : ℝ) * b) + (a * b + x)) ≤ |2 / J| * (a * b + x) * (n+2 : ℕ) := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  push_cast
  have : 0 ≤ x * ((n:ℝ) + 1) := by positivity
  nlinarith

theorem norm_two (J : ℝ) : ‖(-2 / J : ℂ)‖ = |2 / J| := by
  rw [show (-2 / J : ℂ) = ((-(2 / J) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg]

theorem com_bH (n : ℕ) (m : Matrix Bool Bool ℂ) (hS : ∀ j : Fin (n+2), RC 1 (site j m)) :
    RC (cE J hL hR Δ * (n+2 : ℕ)) (com (fun j => site j m) (bH J h hL hR Δ φ per n)) := by
  have hc := cb_nonneg Δ
  have hb : ∀ (φ : ℝ) (j k : Fin (n+2)), j ≠ k → RC (4 * cb Δ) (com (fun j => site j m) (bond Δ φ j k)) := fun φ j k hjk => by
    have h1 := com_bound hS hc (rc_bond Δ φ j k) {j, k} fun i hi => by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact bond_comm Δ φ hi.1 hi.2 m
    rw [Finset.card_pair hjk] at h1
    exact h1.mono (by push_cast; linarith)
  have hz : ∀ j : Fin (n+2), RC 1 (com (fun j => site j m) (sz j)) := fun j => by
    have h1 := com_bound hS (by norm_num : (0:ℝ) ≤ 1/2) (rc_sz j) {j} fun i hi => by
      rw [Finset.mem_singleton] at hi
      exact site_comm hi _ _
    exact h1.mono (by rw [Finset.card_singleton]; norm_num)
  rw [bH_core, com_smul]
  unfold core
  rw [com_add, com_smul, com_sum]
  have h1 := (RC.sum Finset.univ fun (j : Fin (n+1)) _ => hb 0 j.castSucc j.succ (Fin.castSucc_lt_succ).ne).smul (J : ℂ)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 : RC (|J| * (4 * cb Δ) + (|hL| + |hR|)) (com (fun j => site j m) (if per then (J : ℂ) • bond Δ φ (Fin.last (n+1)) 0 else
      (-hL : ℂ) • sz 0 + (-hR : ℂ) • sz (Fin.last (n+1)))) := by
    split
    · rw [com_smul]
      have h3 := (hb φ (Fin.last (n+1)) 0 (Fin.last_pos).ne').smul (J : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h3
      exact h3.mono (by linarith [abs_nonneg hL, abs_nonneg hR])
    · rw [com_add, com_smul, com_smul]
      have h3 := ((hz 0).smul (-hL : ℂ)).add ((hz (Fin.last (n+1))).smul (-hR : ℂ))
      rw [norm_neg, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one] at h3
      exact h3.mono (by have : 0 ≤ |J| * (4 * cb Δ) := by positivity
                        linarith)
  have h4 := (h1.add h2).smul (-2 / J : ℂ)
  rw [norm_two] at h4
  refine h4.mono ((rc_core_aux J (by positivity) _ (by positivity)).trans (le_of_eq ?_))
  unfold cE; ring

theorem rc_bH (n : ℕ) : RC (cE J hL hR Δ * (n+2 : ℕ)) (bH J h hL hR Δ φ per n) := by
  have hc := cb_nonneg Δ
  have hb : ∀ (φ : ℝ) (j k : Fin (n+2)), RC (4 * cb Δ) (bond Δ φ j k) := fun φ j k => (rc_bond Δ φ j k).mono (by linarith)
  have hz : ∀ j : Fin (n+2), RC 1 (sz j) := fun j => (rc_sz j).mono (by norm_num)
  rw [bH_core]
  unfold core
  have h1 := (RC.sum Finset.univ fun (j : Fin (n+1)) _ => hb 0 j.castSucc j.succ).smul (J : ℂ)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 : RC (|J| * (4 * cb Δ) + (|hL| + |hR|)) (if per then (J : ℂ) • bond Δ φ (Fin.last (n+1)) 0 else
      (-hL : ℂ) • sz 0 + (-hR : ℂ) • sz (Fin.last (n+1))) := by
    split
    · have h3 := (hb φ (Fin.last (n+1)) 0).smul (J : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h3
      exact h3.mono (by linarith [abs_nonneg hL, abs_nonneg hR])
    · have h3 := ((hz 0).smul (-hL : ℂ)).add ((hz (Fin.last (n+1))).smul (-hR : ℂ))
      rw [norm_neg, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one] at h3
      exact h3.mono (by have : 0 ≤ |J| * (4 * cb Δ) := by positivity
                        linarith)
  have h4 := (h1.add h2).smul (-2 / J : ℂ)
  rw [norm_two] at h4
  refine h4.mono ((rc_core_aux J (by positivity) _ (by positivity)).trans (le_of_eq ?_))
  unfold cE; ring

#print axioms com_bH
#print axioms rc_bH
#print axioms num_sp

end XXZ.AnnalsGibbs.TBA.Chain
