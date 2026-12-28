import Bridge.CluSite
import AnnalsGibbs.TailBonds

/-!
The Gibbs weight of an open chain of links and the weight with one link removed.

For a chain with links h_i on the sites i, i+1 and H = K + h_j, where K contains the links i ≠ j, put E = e^{-K/2}e^{H/2}.  Then
e^H = E*e^K E (`exp_cut`).  The norms of E and of E⁻¹ are at most `size J`, and E is approximated up to `tail J * 2^{-s}` by the
same operator for the links of distance at most s to j, which acts on the sites j-s, ..., j+s+1 only (`cut_close`,
`cut_win_supp`).  All constants depend only on the bound J for the norms of the links.  The norm estimates of the evolution in
imaginary time are those of `AnnalsGibbs.TailBonds`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Clu
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered
variable {N : ℕ}

/-! ### Two evolutions -/

theorem interaction_eq (K V : Physical N) (u : ℝ) : interaction K (K + V) u = conjugate K V u := by
  unfold interaction conjugate
  rw [add_sub_cancel_left]

theorem evolve_norm {K H : Physical N} {C : ℝ} (hC : 0 ≤ C) (h : ∀ u ∈ Set.Ico (0:ℝ) (2:ℝ)⁻¹, ‖interaction K H u‖ ≤ C) {u : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹) : ‖evolve K H u‖ ≤ Real.exp (C/2) := by
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := (2:ℝ)⁻¹) (δ := 1) (K := C) (ε := 0) (f := evolve K H)
    (f' := fun u => interaction K H u * evolve K H u) (fun u _ => (forward K H u).continuousAt.continuousWithinAt)
    (fun u _ => (forward K H u).hasDerivWithinAt) (by simp [evolve])
    (fun u hu => by rw [add_zero]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h u hu) (norm_nonneg _))) u hu
  rw [gronwallBound_ε0, one_mul, sub_zero] at hg
  refine hg.trans (Real.exp_le_exp.2 ?_)
  have := hu.2
  nlinarith

/-- Two evolutions with nearby interactions. -/
theorem evolve_close {K K' V : Physical N} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (h1 : ∀ u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹, ‖conjugate K V u‖ ≤ C) (h2 : ∀ u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹, ‖conjugate K' V u‖ ≤ C)
    (h3 : ∀ u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹, ‖conjugate K V u - conjugate K' V u‖ ≤ δ) :
    ‖evolve K (K + V) (2:ℝ)⁻¹ - evolve K' (K' + V) (2:ℝ)⁻¹‖ ≤ δ * Real.exp (C + 1) := by
  have hs : ∀ u ∈ Set.Ico (0:ℝ) (2:ℝ)⁻¹, u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹ := fun u hu => Set.Ico_subset_Icc_self hu
  have hn : ∀ u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹, ‖evolve K' (K' + V) u‖ ≤ Real.exp (C/2) := fun u hu =>
    evolve_norm hC (fun w hw => by rw [interaction_eq]; exact h2 w (hs w hw)) hu
  have hd (u : ℝ) : HasDerivAt (fun u => evolve K (K + V) u - evolve K' (K' + V) u)
      (conjugate K V u * evolve K (K + V) u - conjugate K' V u * evolve K' (K' + V) u) u := by
    have h := (forward K (K + V) u).sub (forward K' (K' + V) u)
    rwa [interaction_eq, interaction_eq] at h
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := (2:ℝ)⁻¹) (δ := 0) (K := C + 1)
    (ε := δ * Real.exp (C/2)) (f := fun u => evolve K (K + V) u - evolve K' (K' + V) u)
    (f' := fun u => conjugate K V u * evolve K (K + V) u - conjugate K' V u * evolve K' (K' + V) u)
    (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => (hd u).hasDerivWithinAt) (by simp [evolve])
    (fun u hu => by
      have e : conjugate K V u * evolve K (K + V) u - conjugate K' V u * evolve K' (K' + V) u =
          conjugate K V u * (evolve K (K + V) u - evolve K' (K' + V) u) +
          (conjugate K V u - conjugate K' V u) * evolve K' (K' + V) u := by noncomm_ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        linarith [h1 u (hs u hu)]
      · exact (norm_mul_le _ _).trans (mul_le_mul (h3 u (hs u hu)) (hn u (hs u hu)) (norm_nonneg _) hδ))
    (2:ℝ)⁻¹ ⟨by norm_num, le_rfl⟩
  refine hg.trans ?_
  rw [gronwallBound_of_K_ne_0 (by linarith)]
  simp only [zero_mul, zero_add, sub_zero]
  have e1 : (1:ℝ) ≤ Real.exp ((C + 1) * (2:ℝ)⁻¹) := Real.one_le_exp (by positivity)
  have e2 : δ * Real.exp (C/2) / (C + 1) ≤ δ * Real.exp (C/2) := div_le_self (by positivity) (by linarith)
  calc δ * Real.exp (C/2) / (C + 1) * (Real.exp ((C + 1) * (2:ℝ)⁻¹) - 1)
      ≤ δ * Real.exp (C/2) * Real.exp ((C + 1) * (2:ℝ)⁻¹) := by
        refine mul_le_mul e2 (by linarith) (by linarith) (by positivity)
    _ = δ * Real.exp (C + 1/2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ δ * Real.exp (C + 1) := by gcongr; norm_num

/-! ### Chains of links -/

/-- Links of an open chain: h i is self-adjoint, of norm at most J, and acts on the sites i and i+1. -/
structure Links (J : ℝ) (h : ℕ → Physical N) : Prop where
  self : ∀ i, IsSelfAdjoint (h i)
  norm : ∀ i, ‖h i‖ ≤ J
  supp : ∀ i, Supp {k | i ≤ k ∧ k ≤ i+1} (h i)

/-- The sum of the links a, ..., b-1. -/
def ham (h : ℕ → Physical N) (a b : ℕ) : Physical N := ∑ i ∈ Ico a b, h i

variable {J : ℝ} {h : ℕ → Physical N}

theorem Links.nonneg (hh : Links J h) : 0 ≤ J := (norm_nonneg _).trans (hh.norm 0)

theorem Links.comm (hh : Links J h) {i j : ℕ} (hij : i + 1 < j) : Commute (h i) (h j) :=
  comm_of_sep j (fun k hk => hh.supp i k fun hs => hk (lt_of_le_of_lt hs.2 hij)) (fun k hk => hh.supp j k fun hs => hk hs.1)

theorem ham_self (hh : Links J h) (a b : ℕ) : IsSelfAdjoint (ham h a b) := by
  unfold ham
  exact isSelfAdjoint_sum _ fun i _ => hh.self i

theorem ham_left (hh : Links J h) (a b : ℕ) : Supp {k | k < b + 1} (ham h a b) :=
  Supp.sum fun i hi k hk => hh.supp i k fun hs => hk (by
    have := (Finset.mem_Ico.1 hi).2
    have := hs.2
    simp only [Set.mem_ofPred_eq]
    omega)

theorem ham_right (hh : Links J h) (a b : ℕ) : Supp {k | a ≤ k} (ham h a b) :=
  Supp.sum fun i hi k hk => hh.supp i k fun hs => hk (by
    have := (Finset.mem_Ico.1 hi).1
    have := hs.1
    simp only [Set.mem_ofPred_eq]
    omega)

/-- The links i ≠ j of the chain starting at a. -/
def rest (h : ℕ → Physical N) (a j : ℕ) : Physical N := ham h a j + ham h (j+1) N

theorem ham_cut (h : ℕ → Physical N) {a j : ℕ} (haj : a ≤ j) (hj : j < N) : ham h a N = rest h a j + h j := by
  unfold rest ham
  rw [← Finset.sum_Ico_consecutive _ haj hj.le, Finset.sum_eq_sum_Ico_succ_bot hj]
  abel

/-! ### Windows around a link -/

/-- The indices of the links i ≠ j as integers. -/
def idx (N a j : ℕ) : Finset ℤ := ((Ico a N).erase j).image (fun i : ℕ => (i:ℤ))

/-- The links as a family over ℤ. -/
def ext (h : ℕ → Physical N) (i : ℤ) : Physical N := h i.toNat

theorem rest_eq (h : ℕ → Physical N) {a j : ℕ} (haj : a ≤ j) (hj : j < N) : rest h a j = ∑ i ∈ idx N a j, ext h i := by
  unfold idx
  rw [Finset.sum_image (fun x _ y _ hxy => by exact_mod_cast hxy)]
  have h1 := ham_cut h haj hj
  have h2 : (∑ i ∈ (Ico a N).erase j, h i) + h j = ham h a N :=
    Finset.sum_erase_add _ _ (Finset.mem_Ico.2 ⟨haj, hj⟩)
  rw [h1] at h2
  exact (add_right_cancel h2).symm

/-- The links i ≠ j with |i - j| ≤ s. -/
def win (h : ℕ → Physical N) (a j s : ℕ) : Physical N := cutAt (idx N a j) {(j:ℤ)} (ext h) (s+1)

theorem mem_win {a j s : ℕ} {i : ℤ} (hi : i ∈ bonds (idx N a j) {(j:ℤ)} (s+1)) :
    ∃ m : ℕ, i = m ∧ m ≠ j ∧ a ≤ m ∧ m < N ∧ j ≤ m + s ∧ m ≤ j + s := by
  obtain ⟨h1, k, hk, h2⟩ := Finset.mem_filter.1 hi
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h1
  rw [Finset.mem_singleton] at hk
  subst hk
  have h3 := Finset.mem_erase.1 hm
  have h4 := Finset.mem_Ico.1 h3.2
  rw [abs_lt] at h2
  exact ⟨m, rfl, h3.1, h4.1, h4.2, by omega, by omega⟩

theorem win_supp (hh : Links J h) (a j s : ℕ) : Supp {k | j ≤ k + s ∧ k ≤ j + s + 1} (win h a j s) := by
  unfold win cutAt
  refine Supp.sum fun i hi => ?_
  obtain ⟨m, rfl, -, -, -, h1, h2⟩ := mem_win hi
  refine (hh.supp m).mono fun k hk => ?_
  have h3 := hk.1
  have h4 := hk.2
  constructor <;> omega

theorem win_self (hh : Links J h) (a j s : ℕ) : IsSelfAdjoint (win h a j s) := by
  unfold win cutAt
  exact isSelfAdjoint_sum _ fun i _ => hh.self _

section Bounds
variable (hh : Links J h) (a j : ℕ)
include hh

theorem idx_norm : ∀ i ∈ idx N a j, ‖ext h i‖ ≤ J := fun _ _ => hh.norm _

theorem idx_comm : ∀ i ∈ idx N a j, ∀ k ∈ idx N a j, 1 < |i - k| → Commute (ext h i) (ext h k) := by
  intro i hi k hk hik
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hk
  unfold ext
  rw [Int.toNat_natCast, Int.toNat_natCast]
  rcases lt_abs.1 hik with h1 | h1
  · exact (hh.comm (by omega)).symm
  · exact hh.comm (by omega)

theorem link_mem : h j ∈ supported (idx N a j) {(j:ℤ)} (ext h) 2 := by
  intro i hi hn
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hi
  have h1 : ¬ |(m:ℤ) - j| < 2 := fun h2 => hn (Finset.mem_filter.2 ⟨hi, j, Finset.mem_singleton_self _, by exact_mod_cast h2⟩)
  unfold ext
  rw [Int.toNat_natCast]
  rw [abs_lt] at h1
  by_cases h2 : m < j
  · exact (hh.comm (by omega)).symm
  · exact hh.comm (by have := (Finset.mem_erase.1 hm).1; omega)

theorem four_le : 4 * ((({(j:ℤ)} : Finset ℤ).card : ℕ) : ℝ) * J ≤ 4 * J := by simp

end Bounds

/-- The bound for the conjugated link. -/
def lin (J : ℝ) : ℝ := J * majorant (4*J) 2 (2:ℝ)⁻¹

/-- The bound for E and its inverse. -/
def size (J : ℝ) : ℝ := Real.exp (lin J / 2)

/-- The constant of the error of the local approximation. -/
def tail (J : ℝ) : ℝ := 4 * J * majorant (2*(4*J)) 2 (2:ℝ)⁻¹ * Real.exp (lin J + 1)

theorem majorant_mono {C : ℝ} (hC : 0 ≤ C) (d : ℕ) {u v : ℝ} (hu : u ≤ v) : majorant C d u ≤ majorant C d v := by
  unfold majorant
  gcongr

theorem lin_nonneg (hJ : 0 ≤ J) : 0 ≤ lin J := mul_nonneg hJ (Real.exp_pos _).le

theorem one_le_size (hJ : 0 ≤ J) : 1 ≤ size J := Real.one_le_exp (by have := lin_nonneg hJ; positivity)

theorem size_pos (J : ℝ) : 0 < size J := Real.exp_pos _

theorem tail_nonneg (hJ : 0 ≤ J) : 0 ≤ tail J := by unfold tail majorant; positivity

/-- E = e^{-K/2}e^{(K+V)/2}. -/
def cut (K V : Physical N) : Physical N := half (-K) * half (K + V)

/-- The inverse e^{-(K+V)/2}e^{K/2} of E. -/
def cutInv (K V : Physical N) : Physical N := half (-(K + V)) * half K

theorem cut_eq (K V : Physical N) : cut K V = evolve K (K + V) (2:ℝ)⁻¹ := rfl

theorem half_cut (K V : Physical N) : half (K + V) = half K * cut K V := by
  unfold cut
  rw [← mul_assoc, half_inv, one_mul]

theorem half_cutInv (K V : Physical N) : half K = half (K + V) * cutInv K V := by
  unfold cutInv
  rw [← mul_assoc, half_inv, one_mul]

theorem half_adjoint {K : Physical N} (hK : IsSelfAdjoint K) : (half K)ᴴ = half K := by
  let : NormedAlgebra ℚ (Physical N) := .restrictScalars ℚ ℂ _
  have h1 : IsSelfAdjoint ((2:ℝ)⁻¹ • K) := by simp [IsSelfAdjoint, star_smul, hK.star_eq]
  exact h1.exp.star_eq

theorem half_mul_half {K : Physical N} (hK : IsSelfAdjoint K) : half K * half K = NormedSpace.exp K := by
  have h := half_sq hK
  rwa [half_adjoint hK] at h

/-- e^{K+V} = E*e^K E. -/
theorem exp_cut {K V : Physical N} (hK : IsSelfAdjoint K) (hV : IsSelfAdjoint V) :
    NormedSpace.exp (K + V) = (cut K V)ᴴ * NormedSpace.exp K * cut K V := by
  have h1 : half (K + V) = (cut K V)ᴴ * half K := by
    conv_lhs => rw [← half_adjoint (hK.add hV), half_cut, Matrix.conjTranspose_mul, half_adjoint hK]
  calc NormedSpace.exp (K + V) = half (K + V) * half (K + V) := (half_mul_half (hK.add hV)).symm
    _ = ((cut K V)ᴴ * half K) * (half K * cut K V) := by rw [← h1, ← half_cut]
    _ = _ := by rw [← half_mul_half hK]; simp only [Matrix.mul_assoc]

/-- e^K = F*e^{K+V}F with the inverse F of E. -/
theorem exp_cutInv {K V : Physical N} (hK : IsSelfAdjoint K) (hV : IsSelfAdjoint V) :
    NormedSpace.exp K = (cutInv K V)ᴴ * NormedSpace.exp (K + V) * cutInv K V := by
  have h1 : half K = (cutInv K V)ᴴ * half (K + V) := by
    conv_lhs => rw [← half_adjoint hK, half_cutInv K V, Matrix.conjTranspose_mul, half_adjoint (hK.add hV)]
  calc NormedSpace.exp K = half K * half K := (half_mul_half hK).symm
    _ = ((cutInv K V)ᴴ * half (K + V)) * (half (K + V) * cutInv K V) := by rw [← h1, ← half_cutInv]
    _ = _ := by rw [← half_mul_half (hK.add hV)]; simp only [Matrix.mul_assoc]

theorem cut_mul_inv (K V : Physical N) : cut K V * cutInv K V = 1 := by
  unfold cut cutInv
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (half (K + V)), half_inv, Matrix.one_mul]
  have h := half_inv (-K)
  rwa [neg_neg] at h

section Estimates
variable (hh : Links J h) {a j : ℕ} (haj : a ≤ j) (hj : j < N)
include hh haj hj

theorem conj_rest {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹) : ‖conjugate (rest h a j) (h j) u‖ ≤ lin J := by
  have hJ := hh.nonneg
  have h1 := uniform_conjugate (by positivity : (0:ℝ) ≤ 4*J)
    (bond_commutator hJ (four_le hh j) (idx_norm hh a j) (idx_comm hh a j)) 2 (h j) (link_mem hh a j) u hu
  rw [← rest_eq h haj hj, one_mul] at h1
  exact h1.trans (mul_le_mul (hh.norm j) (majorant_mono (by positivity) 2 hu.2) (Real.exp_pos _).le hJ)

theorem conj_win (s : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹) : ‖conjugate (win h a j s) (h j) u‖ ≤ lin J := by
  have hJ := hh.nonneg
  have h1 := cut_estimate hJ (four_le hh j) (idx_norm hh a j) (idx_comm hh a j) (s+1) 2 (h j) (link_mem hh a j) u hu
  exact h1.trans (mul_le_mul (hh.norm j) (majorant_mono (by positivity) 2 hu.2) (Real.exp_pos _).le hJ)

theorem conj_close (s : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹) :
    ‖conjugate (rest h a j) (h j) u - conjugate (win h a j s) (h j) u‖ ≤
      4 * J * majorant (2*(4*J)) 2 (2:ℝ)⁻¹ * (2:ℝ)⁻¹ ^ s := by
  have hJ := hh.nonneg
  have h1 := cut_tail hJ (four_le hh j) (idx_norm hh a j) (idx_comm hh a j) (s+1) 2 (h j) (link_mem hh a j) u hu
  rw [← rest_eq h haj hj] at h1
  have h2 : tailWeight (s+1) 2 ≤ 4 * (2:ℝ)⁻¹ ^ s := by
    unfold tailWeight
    rcases s with _ | s
    · norm_num
    · rw [show s + 1 + 1 - 2 = s by omega, pow_succ]
      nlinarith [pow_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹) s]
  have h0 : 0 ≤ tailWeight (s+1) 2 := by unfold tailWeight; positivity
  have h3 : 0 ≤ majorant (2*(4*J)) 2 u := (Real.exp_pos _).le
  refine h1.trans ?_
  calc tailWeight (s+1) 2 * ‖h j‖ * majorant (2*(4*J)) 2 u
      ≤ 4 * (2:ℝ)⁻¹ ^ s * J * majorant (2*(4*J)) 2 (2:ℝ)⁻¹ :=
        mul_le_mul (mul_le_mul h2 (hh.norm j) (norm_nonneg _) (by positivity)) (majorant_mono (by positivity) 2 hu.2) h3
          (by positivity)
    _ = _ := by ring

theorem cut_norm : ‖cut (rest h a j) (h j)‖ ≤ size J ∧ ‖cutInv (rest h a j) (h j)‖ ≤ size J :=
  half_comparison _ _ fun u hu => by
    rw [interaction_eq]; exact conj_rest hh haj hj (Set.Ico_subset_Icc_self hu)

theorem win_norm (s : ℕ) : ‖cut (win h a j s) (h j)‖ ≤ size J ∧ ‖cutInv (win h a j s) (h j)‖ ≤ size J :=
  half_comparison _ _ fun u hu => by
    rw [interaction_eq]; exact conj_win hh haj hj s (Set.Ico_subset_Icc_self hu)

/-- The operator E is local up to an exponentially small error. -/
theorem cut_close (s : ℕ) : ‖cut (rest h a j) (h j) - cut (win h a j s) (h j)‖ ≤ tail J * (2:ℝ)⁻¹ ^ s := by
  have hJ := hh.nonneg
  have h0 : 0 ≤ majorant (2*(4*J)) 2 (2:ℝ)⁻¹ := (Real.exp_pos _).le
  have h1 := evolve_close (lin_nonneg hJ) (by positivity : 0 ≤ 4 * J * majorant (2*(4*J)) 2 (2:ℝ)⁻¹ * (2:ℝ)⁻¹ ^ s)
    (fun u hu => conj_rest hh haj hj hu) (fun u hu => conj_win hh haj hj s hu) (fun u hu => conj_close hh haj hj s hu)
  rw [← cut_eq, ← cut_eq] at h1
  refine h1.trans (le_of_eq ?_)
  unfold tail
  ring

end Estimates

/-- The local approximation acts on the sites j-s, ..., j+s+1. -/
theorem cut_win_supp (hh : Links J h) (a j s : ℕ) :
    Supp {k | j ≤ k + s ∧ k ≤ j + s + 1} (cut (win h a j s) (h j)) := by
  have h1 := win_supp hh a j s
  have h2 : Supp {k | j ≤ k + s ∧ k ≤ j + s + 1} (h j) := (hh.supp j).mono fun k hk => by
    have h3 := hk.1
    have h4 := hk.2
    constructor <;> omega
  exact h1.neg.half.mul (h1.add h2).half

#print axioms evolve_close
#print axioms ham_cut
#print axioms exp_cut
#print axioms cut_norm
#print axioms cut_close
#print axioms cut_win_supp
end XXZ.AnnalsGibbs.TBA.Bridge.Clu
end
