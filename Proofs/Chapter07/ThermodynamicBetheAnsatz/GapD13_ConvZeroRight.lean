import AnnalsGibbs.ClaudeTBAScatL

/-!
The truncated identity in the proof of Theorem 7.1 (14o_scattering.tex, l. 205-217).

Write (U₀,V₀) = (MΣ, I-𝒦) for f = y and (U₀,V₀) = (ΣM, I-𝒦ᵀ) for f = H, with M_ij = σ_i δ_ij δ_0 + B_ij.  By (7.8) one has
U₀V₀ = I entrywise, and V₀ is tridiagonal.  Hence, for i ≤ n,

  Σ_{j≤n} (U₀)_ij (V₀f)_j = f_i + (U₀)_in (V₀)_{n,n+1} f_{n+1} - (U₀)_{i,n+1} (V₀)_{n+1,n} f_n .

Each crossing kernel has mass 1/2 in modulus, so by (7.15) the two boundary terms are at most
C_i(A_n ‖f_{n+1}‖ + A_{n+1} ‖f_n‖), in L^∞ for bounded f and in L¹ for integrable f.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Plane
open Species
variable {α : ℝ} {N : ℕ∞}

/-! ### The entries of the matrices -/

/-- ((ΣM)_ij f)(x), with M_ij = σ_i δ_ij δ_0 + B_ij. -/
def SM (α : ℝ) (i j : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (if i = j then f x else 0) + (row α i).σ * conv (BR α i j) f x

/-- ((MΣ)_ij f)(x). -/
def MS (α : ℝ) (i j : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (if i = j then f x else 0) + (row α j).σ * conv (BR α i j) f x

/-- ((I - 𝒦)_ij f)(x). -/
def IK (α : ℝ) (N : ℕ∞) (i j : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (if i = j then f x else 0) - conv (Ker α N i j) f x

/-- ((I - 𝒦ᵀ)_ij f)(x). -/
def IKt (α : ℝ) (N : ℕ∞) (i j : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (if i = j then f x else 0) - conv (Ker α N j i) f x

theorem conv_zero_right (k : ℝ → ℝ) (x : ℝ) : conv k (fun _ => 0) x = 0 := by unfold conv; simp

theorem conv_neg_right (k f : ℝ → ℝ) (x : ℝ) : conv k (fun y => -f y) x = -conv k f x := by
  unfold conv
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

theorem Ker_down {n : ℕ} (h1 : 1 ≤ n) (h2 : ((n+1:ℕ):ℕ∞) ≤ N) (f : ℝ → ℝ) (x : ℝ) :
    conv (Ker α N (n+1) n) f x = (row α (n+1)).σ * (row α n).σ * conv (sP (row α (n+1)).c) f x := by
  rw [conv_Ker n (n+1) h1 (le_trans (by exact_mod_cast Nat.le_succ n) h2), ite_eq_left rfl, ite_eq_right (by omega),
    ite_eq_right (by omega), add_zero, add_zero]

theorem Ker_up {n : ℕ} (h2 : ((n+1:ℕ):ℕ∞) ≤ N) (f : ℝ → ℝ) (x : ℝ) :
    conv (Ker α N n (n+1)) f x = conv (sP (row α (n+1)).c) f x := by
  rw [conv_Ker (n+1) n (by omega) h2, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), zero_add, add_zero]

theorem sum_shift (n : ℕ) (f : ℕ → ℝ) : ∑ j ∈ Finset.Icc 1 n, f j = ∑ j ∈ Finset.range n, f (j+1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 n 1]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

/-! ### The identity for the densities -/

section Truncated
variable (hL : IsLen α N) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hn : ((n+1:ℕ):ℕ∞) ≤ N)
include hL hi hin hn

/-- **The truncated identity for the hole densities** (14o_scattering.tex, l. 208-213), U₀ = ΣM and V₀ = I - 𝒦ᵀ: for integrable
H_j and i ≤ n < N, at every point, Σ_{j≤n}(U₀)_ij(V₀H)_j = H_i + (U₀)_in(V₀)_{n,n+1}H_{n+1} - (U₀)_{i,n+1}(V₀)_{n+1,n}H_n. -/
theorem truncated_D {H : ℕ → ℝ → ℝ} (hH : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → Integrable (H j)) (x : ℝ) :
    ∑ j ∈ Finset.Icc 1 n, SM α i j (fun y => H j y - KPt α N H j y) x =
      H i x + SM α i n (IKt α N n (n+1) (H (n+1))) x - SM α i (n+1) (IKt α N (n+1) n (H n)) x := by
  classical
  have hn1 : 1 ≤ n := hi.trans hin
  have hnN : (n:ℕ∞) ≤ N := le_trans (by exact_mod_cast Nat.le_succ n) hn
  have hi2 : (i:ℕ∞) ≤ N := le_trans (by exact_mod_cast hin) hnN
  have hlt : (n:ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hn
  have hc : 0 < (row α (n+1)).c := hL.c_pos (by omega) hn
  -- the two crossing terms
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun y => conv (Ker α N (n+1) n) (H (n+1)) y := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ → ℝ, K' = fun y => conv (Ker α N n (n+1)) (H n) y := ⟨_, rfl⟩
  have iK : Integrable K := by
    have e : K = fun y => (row α (n+1)).σ * (row α n).σ * conv (sP (row α (n+1)).c) (H (n+1)) y := by
      rw [hK]; exact funext fun y => Ker_down hn1 hn _ _
    rw [e]
    exact ((half_sP hc).int_conv (hH (n+1) (by omega) hn)).const_mul _
  -- the family without the rows after n
  let H' : ℕ → ℝ → ℝ := fun j => if j ≤ n then H j else fun _ => 0
  have a1 : ∀ j, j ≤ n → H' j = H j := fun j hj => ite_eq_left hj
  have a2 : ∀ j, n < j → H' j = fun _ => 0 := fun j hj => ite_eq_right (by omega)
  have hH' : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → Integrable (H' j) := fun j h1 h2 => by
    by_cases hj : j ≤ n
    · rw [a1 j hj]; exact hH j h1 h2
    · rw [a2 j (by omega)]; exact integrable_zero _ _ _
  have hr : ∀ j, 1 ≤ j → j ≤ n → ∀ y, KPt α N H' j y = KPt α N H j y - if j = n then K y else 0 := fun j h1 h2 y => by
    rw [KPt_eq, KPt_eq, a1 (j-1) (by omega), a1 j h2]
    by_cases hj : j = n
    · subst hj
      rw [ite_eq_left (show j = j from rfl), a2 (j+1) (by omega), conv_zero_right, ite_eq_left hlt, ite_eq_left hlt, hK]
      simp only
      rw [Ker_down hn1 hn]
      ring
    · rw [ite_eq_right hj, a1 (j+1) (by omega), sub_zero]
  have hr1 : ∀ y, KPt α N H' (n+1) y = K' y := fun y => by
    rw [KPt_eq, Nat.add_sub_cancel, a1 n le_rfl, a2 (n+1) (by omega), a2 (n+1+1) (by omega), conv_zero_right, conv_zero_right,
      ite_eq_left (show 2 ≤ n+1 by omega), hK']
    simp only
    rw [Ker_up hn]
    simp
  have hb : bdy α H' (col α N i x) (n+1+1) = 0 := by
    unfold bdy
    rw [Nat.add_sub_cancel, a2 (n+1) (by omega), a2 (n+1+1) (by omega)]
    simp
  have h1 := green_D hL hi hi2 hH' hn (Or.inl hin) x
  rw [hb, ite_self, sub_zero, hr i hi hin, Finset.sum_range_succ] at h1
  -- the rows up to n
  have h2 : ∀ j ∈ Finset.range n, conv (BR α (j+1) i) (fun y => KPt α N H' (j+1) y - H' (j+1) y) x =
      conv (BR α (j+1) i) (fun y => KPt α N H (j+1) y - H (j+1) y) x - if j + 1 = n then conv (BR α n i) K x else 0 := by
    intro j hj
    have hj1 : j + 1 ≤ n := Finset.mem_range.1 hj
    have hj2 : ((j+1:ℕ):ℕ∞) ≤ N := le_trans (by exact_mod_cast hj1) hnN
    have e : (fun y => KPt α N H' (j+1) y - H' (j+1) y) =
        fun y => (KPt α N H (j+1) y - H (j+1) y) - if j + 1 = n then K y else 0 := by
      funext y; rw [hr (j+1) (by omega) hj1, a1 (j+1) hj1]; ring
    rw [e]
    by_cases hjn : j + 1 = n
    · simp only [ite_eq_left hjn]
      rw [conv_sub_right (g := fun y => KPt α N H (j+1) y - H (j+1) y) (ci_BR hL (by omega) hj2 hi hi2)
        ((KPt_int hL hH (by omega) hj2).sub (hH (j+1) (by omega) hj2)) iK, hjn]
    · simp only [ite_eq_right hjn, sub_zero]
  have h3 : conv (BR α (n+1) i) (fun y => KPt α N H' (n+1) y - H' (n+1) y) x = conv (BR α (n+1) i) K' x := by
    congr 1
    funext y; rw [hr1, a2 (n+1) (by omega), sub_zero]
  have h4 : ∑ j ∈ Finset.range n, (if j + 1 = n then conv (BR α n i) K x else 0) = conv (BR α n i) K x := by
    rw [Finset.sum_eq_single (n-1)]
    · rw [ite_eq_left (by omega)]
    · intro j _ hj; rw [ite_eq_right (by omega)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, h4, h3] at h1
  -- the left side
  have sy : ∀ j, BR α i j = BR α j i := fun j => funext fun y => BR_symm α i j y
  have h5 : ∑ j ∈ Finset.Icc 1 n, SM α i j (fun y => H j y - KPt α N H j y) x =
      (H i x - KPt α N H i x) -
        (row α i).σ * ∑ j ∈ Finset.range n, conv (BR α (j+1) i) (fun y => KPt α N H (j+1) y - H (j+1) y) x := by
    unfold SM
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_Icc.2 ⟨hi, hin⟩), sum_shift, Finset.mul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sy, show (fun y => H (j+1) y - KPt α N H (j+1) y) = fun y => -(KPt α N H (j+1) y - H (j+1) y) from
      funext fun y => by ring, conv_neg_right]
    ring
  have h6 : SM α i n (IKt α N n (n+1) (H (n+1))) x = -(if i = n then K x else 0) - (row α i).σ * conv (BR α n i) K x := by
    have e : IKt α N n (n+1) (H (n+1)) = fun y => -K y := by
      funext y; unfold IKt; rw [ite_eq_right (by omega), zero_sub, hK]
    unfold SM
    rw [e, conv_neg_right, sy]
    split_ifs <;> ring
  have h7 : SM α i (n+1) (IKt α N (n+1) n (H n)) x = -((row α i).σ * conv (BR α (n+1) i) K' x) := by
    have e : IKt α N (n+1) n (H n) = fun y => -K' y := by
      funext y; unfold IKt; rw [ite_eq_right (by omega), zero_sub, hK']
    unfold SM
    rw [e, conv_neg_right, sy, ite_eq_right (by omega)]
    ring
  rw [h5, h6, h7]
  have hσ := sg_sq α i
  linear_combination (-(row α i).σ) * h1 + (KPt α N H i x - if i = n then K x else 0) * hσ

/-- **The truncated identity for the potentials** (14o_scattering.tex, l. 208-213), U₀ = MΣ and V₀ = I - 𝒦: for bounded continuous
f_j, in particular for f = y, and i ≤ n < N, at every point,
Σ_{j≤n}(U₀)_ij(V₀f)_j = f_i + (U₀)_in(V₀)_{n,n+1}f_{n+1} - (U₀)_{i,n+1}(V₀)_{n+1,n}f_n. -/
theorem truncated_L (φ : ℕ → ℝ →ᵇ ℝ) (x : ℝ) :
    ∑ j ∈ Finset.Icc 1 n, MS α i j (fun y => φ j y - KP α N (fun l => φ l) j y) x =
      φ i x + MS α i n (IK α N n (n+1) (φ (n+1))) x - MS α i (n+1) (IK α N (n+1) n (φ n)) x := by
  classical
  have hn1 : 1 ≤ n := hi.trans hin
  have hnN : (n:ℕ∞) ≤ N := le_trans (by exact_mod_cast Nat.le_succ n) hn
  have hi2 : (i:ℕ∞) ≤ N := le_trans (by exact_mod_cast hin) hnN
  have hlt : (n:ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hn
  have hc : 0 < (row α (n+1)).c := hL.c_pos (by omega) hn
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun y => conv (Ker α N n (n+1)) (φ (n+1)) y := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ → ℝ, K' = fun y => conv (Ker α N (n+1) n) (φ n) y := ⟨_, rfl⟩
  have bK : BM K := by
    have e : K = fun y => conv (sP (row α (n+1)).c) (φ (n+1)) y := by rw [hK]; exact funext fun y => Ker_up hn _ _
    rw [e]; exact (half_sP hc).conv_bm _
  have bV : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → BM fun y => φ j y - KP α N (fun l => φ l) j y := fun j h1 h2 => by
    have e : (fun y => φ j y - KP α N (fun l => φ l) j y) = φ j - KB α N φ j := by
      funext y; rw [KP_KB hL h1 h2 φ y]; rfl
    rw [e]
    exact ⟨(map_continuous (φ j - KB α N φ j)).measurable, ‖φ j - KB α N φ j‖, (φ j - KB α N φ j).norm_coe_le_norm⟩
  let φ' : ℕ → ℝ →ᵇ ℝ := fun j => if j ≤ n then φ j else 0
  have a1 : ∀ j, j ≤ n → φ' j = φ j := fun j hj => ite_eq_left hj
  have a2 : ∀ j, n < j → φ' j = 0 := fun j hj => ite_eq_right (by omega)
  have z0 : ∀ (k : ℝ → ℝ) (y : ℝ), conv k ((0 : ℝ →ᵇ ℝ) : ℝ → ℝ) y = 0 := fun k y => conv_zero_right k y
  have hr : ∀ j, 1 ≤ j → j ≤ n → ∀ y, KP α N (fun l => φ' l) j y = KP α N (fun l => φ l) j y - if j = n then K y else 0 :=
    fun j h1 h2 y => by
      unfold KP
      simp only
      rw [a1 (j-1) (by omega), a1 j h2]
      by_cases hj : j = n
      · subst hj
        rw [ite_eq_left (show j = j from rfl), a2 (j+1) (by omega), z0, ite_eq_left hlt, ite_eq_left hlt, hK]
        simp only
        rw [Ker_up hn]
        ring
      · rw [ite_eq_right hj, a1 (j+1) (by omega), sub_zero]
  have hr1 : ∀ y, KP α N (fun l => φ' l) (n+1) y = K' y := fun y => by
    unfold KP
    simp only
    rw [Nat.add_sub_cancel, a1 n le_rfl, a2 (n+1) (by omega), a2 (n+1+1) (by omega), z0, z0,
      ite_eq_left (show 2 ≤ n+1 by omega), hK']
    simp only
    rw [Ker_down hn1 hn]
    simp
  have hb : bdy α (fun j y => (row α j).σ * BR α j i (x - y)) φ' (n+1+1) = 0 := by
    unfold bdy
    rw [Nat.add_sub_cancel, a2 (n+1) (by omega), a2 (n+1+1) (by omega)]
    simp only [z0, mul_zero, integral_zero, sub_zero, ite_self]
  have h1 := green_L hL hi hi2 φ' hn (Or.inl hin) x
  rw [hb, ite_self, sub_zero, hr i hi hin, Finset.sum_range_succ] at h1
  have h2 : ∀ j ∈ Finset.range n,
      (row α (j+1)).σ * conv (BR α (j+1) i) (fun y => φ' (j+1) y - KP α N (fun l => φ' l) (j+1) y) x =
      (row α (j+1)).σ * conv (BR α (j+1) i) (fun y => φ (j+1) y - KP α N (fun l => φ l) (j+1) y) x +
        if j + 1 = n then (row α n).σ * conv (BR α n i) K x else 0 := by
    intro j hj
    have hj1 : j + 1 ≤ n := Finset.mem_range.1 hj
    have hj2 : ((j+1:ℕ):ℕ∞) ≤ N := le_trans (by exact_mod_cast hj1) hnN
    have e : (fun y => φ' (j+1) y - KP α N (fun l => φ' l) (j+1) y) =
        fun y => (φ (j+1) y - KP α N (fun l => φ l) (j+1) y) + if j + 1 = n then K y else 0 := by
      funext y; rw [hr (j+1) (by omega) hj1, a1 (j+1) hj1]; ring
    rw [e]
    by_cases hjn : j + 1 = n
    · simp only [ite_eq_left hjn]
      rw [conv_add_bm (g := fun y => φ (j+1) y - KP α N (fun l => φ l) (j+1) y) (ci_BR hL (by omega) hj2 hi hi2).int
        (bV (j+1) (by omega) hj2) bK, hjn, mul_add]
    · simp only [ite_eq_right hjn, add_zero]
  have h3 : conv (BR α (n+1) i) (fun y => φ' (n+1) y - KP α N (fun l => φ' l) (n+1) y) x = -conv (BR α (n+1) i) K' x := by
    rw [← conv_neg_right]
    congr 1
    funext y; rw [hr1, a2 (n+1) (by omega)]
    change (0:ℝ) - K' y = _
    ring
  have h4 : ∑ j ∈ Finset.range n, (if j + 1 = n then (row α n).σ * conv (BR α n i) K x else 0) =
      (row α n).σ * conv (BR α n i) K x := by
    rw [Finset.sum_eq_single (n-1)]
    · rw [ite_eq_left (by omega)]
    · intro j _ hj; rw [ite_eq_right (by omega)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, h4, h3] at h1
  have sy : ∀ j, BR α i j = BR α j i := fun j => funext fun y => BR_symm α i j y
  have h5 : ∑ j ∈ Finset.Icc 1 n, MS α i j (fun y => φ j y - KP α N (fun l => φ l) j y) x =
      (φ i x - KP α N (fun l => φ l) i x) +
        ∑ j ∈ Finset.range n, (row α (j+1)).σ * conv (BR α (j+1) i) (fun y => φ (j+1) y - KP α N (fun l => φ l) (j+1) y) x := by
    unfold MS
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_Icc.2 ⟨hi, hin⟩), sum_shift]
    simp only [sy]
  have h6 : MS α i n (IK α N n (n+1) (φ (n+1))) x = -(if i = n then K x else 0) - (row α n).σ * conv (BR α n i) K x := by
    have e : IK α N n (n+1) (φ (n+1)) = fun y => -K y := by
      funext y; unfold IK; rw [ite_eq_right (by omega), zero_sub, hK]
    unfold MS
    rw [e, conv_neg_right, sy]
    split_ifs <;> ring
  have h7 : MS α i (n+1) (IK α N (n+1) n (φ n)) x = -((row α (n+1)).σ * conv (BR α (n+1) i) K' x) := by
    have e : IK α N (n+1) n (φ n) = fun y => -K' y := by
      funext y; unfold IK; rw [ite_eq_right (by omega), zero_sub, hK']
    unfold MS
    rw [e, conv_neg_right, sy, ite_eq_right (by omega)]
    ring
  rw [h5, h6, h7]
  linear_combination h1

end Truncated

/-! ### The boundary terms -/

/-- Each crossing kernel has mass 1/2 in modulus. -/
theorem crossing_mass (hL : IsLen α N) {n : ℕ} (h1 : 1 ≤ n) (hn : ((n+1:ℕ):ℕ∞) ≤ N) :
    ∫ x, |Ker α N n (n+1) x| = 1/2 ∧ ∫ x, |Ker α N (n+1) n x| = 1/2 := by
  have hc : 0 < (row α (n+1)).c := hL.c_pos (by omega) hn
  have hlt : (n:ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hn
  have e1 : ∀ x, |Ker α N n (n+1) x| = sP (row α (n+1)).c x := fun x => by
    unfold Ker
    rw [ite_eq_right (show ¬ n - 1 = n + 1 by omega), ite_eq_left hlt, ite_eq_left rfl, ite_eq_right (show ¬ n = n + 1 by omega)]
    simp only [mul_zero, ite_self, add_zero, zero_add]
    exact abs_of_pos (sP_pos hc x)
  have e2 : ∀ x, |Ker α N (n+1) n x| = sP (row α (n+1)).c x := fun x => by
    unfold Ker
    rw [ite_eq_left (show 2 ≤ n + 1 by omega), Nat.add_sub_cancel, ite_eq_left rfl,
      ite_eq_right (show ¬ n + 1 + 1 = n by omega), ite_eq_right (show ¬ n + 1 = n by omega)]
    simp only [ite_self, add_zero]
    have hs : ∀ i, |(row α i).σ| = 1 := fun i => by rcases sg_cases α i with h | h <;> rw [h] <;> norm_num
    rw [abs_mul, abs_mul, hs, hs, one_mul, one_mul]
    exact abs_of_pos (sP_pos hc x)
  simp only [e1, e2, integral_sP hc, and_self]

/-- **The boundary terms of the truncated identity** (14o_scattering.tex, l. 214-217): for a fixed row i there is C_i such that
for all n > i they are at most C_i(A_n ‖f_{n+1}‖ + A_{n+1} ‖f_n‖), in L¹ for the densities and in L^∞ for the potentials. -/
theorem crossing_bound (hL : IsLen α N) {i : ℕ} (hi : 1 ≤ i) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, i < n → ((n+1:ℕ):ℕ∞) ≤ N →
    (∀ f f' : ℝ → ℝ, Integrable f → Integrable f' →
      ∫ x, |SM α i n (IKt α N n (n+1) f') x - SM α i (n+1) (IKt α N (n+1) n f) x| ≤
        C * ((row α n).A * (∫ x, |f' x|) + (row α (n+1)).A * ∫ x, |f x|)) ∧
    ∀ (φ φ' : ℝ →ᵇ ℝ) (x : ℝ), |MS α i n (IK α N n (n+1) φ') x - MS α i (n+1) (IK α N (n+1) n φ) x| ≤
      C * ((row α n).A * ‖φ'‖ + (row α (n+1)).A * ‖φ‖) := by
  obtain ⟨C, hC, hB⟩ := BR_norms hL hi
  refine ⟨C * π / 2, by positivity, fun n hin hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnN : (n:ℕ∞) ≤ N := le_trans (by exact_mod_cast Nat.le_succ n) hn
  have hi2 : (i:ℕ∞) ≤ N := le_trans (by exact_mod_cast hin.le) hnN
  have sy : ∀ j, BR α i j = BR α j i := fun j => funext fun y => BR_symm α i j y
  have hs : ∀ i, |(row α i).σ| = 1 := fun i => by rcases sg_cases α i with h | h <;> rw [h] <;> norm_num
  have cU := ci_Ker hL (n+1) hn1 hnN
  have cD := ci_Ker hL n (show 1 ≤ n+1 by omega) hn
  have cB := ci_BR hL hn1 hnN hi hi2
  have cB' := ci_BR hL (show 1 ≤ n+1 by omega) hn hi hi2
  obtain ⟨mU, mD⟩ := crossing_mass hL hn1 hn
  have b1 := (hB n hin hnN).2
  have b2 := (hB (n+1) (by omega) hn).2
  have A0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → 0 ≤ (row α j).A := fun j h1 h2 =>
    (hL.c_pos h1 h2).le.trans ((hL.adm h1 h2).inv j le_rfl).c_le
  have p1 : 0 ≤ C * (row α n).A * π := by have := A0 n hn1 hnN; positivity
  have p2 : 0 ≤ C * (row α (n+1)).A * π := by have := A0 (n+1) (by omega) hn; positivity
  constructor
  · intro f f' hf hf'
    obtain ⟨i1, q1⟩ := conv_L1_le cD.int hf'
    obtain ⟨i2, q2⟩ := conv_L1_le cU.int hf
    obtain ⟨i3, q3⟩ := conv_L1_le cB.int i1
    obtain ⟨i4, q4⟩ := conv_L1_le cB'.int i2
    rw [mD] at q1; rw [mU] at q2
    have e : ∀ x, SM α i n (IKt α N n (n+1) f') x - SM α i (n+1) (IKt α N (n+1) n f) x =
        (row α i).σ * (conv (BR α (n+1) i) (conv (Ker α N n (n+1)) f) x - conv (BR α n i) (conv (Ker α N (n+1) n) f') x) := by
      intro x
      have e1 : IKt α N n (n+1) f' = fun y => -conv (Ker α N (n+1) n) f' y := by
        funext y; unfold IKt; rw [ite_eq_right (by omega), zero_sub]
      have e2 : IKt α N (n+1) n f = fun y => -conv (Ker α N n (n+1)) f y := by
        funext y; unfold IKt; rw [ite_eq_right (by omega), zero_sub]
      unfold SM
      rw [e1, e2, conv_neg_right, conv_neg_right, sy, sy, ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    simp only [e, abs_mul, hs, one_mul]
    calc ∫ x, |conv (BR α (n+1) i) (conv (Ker α N n (n+1)) f) x - conv (BR α n i) (conv (Ker α N (n+1) n) f') x|
        ≤ ∫ x, (|conv (BR α (n+1) i) (conv (Ker α N n (n+1)) f) x| + |conv (BR α n i) (conv (Ker α N (n+1) n) f') x|) :=
          integral_mono (i4.sub i3).abs (i4.abs.add i3.abs) fun x => abs_sub _ _
      _ = (∫ x, |conv (BR α (n+1) i) (conv (Ker α N n (n+1)) f) x|) + ∫ x, |conv (BR α n i) (conv (Ker α N (n+1) n) f') x| :=
          integral_add i4.abs i3.abs
      _ ≤ C * (row α (n+1)).A * π * (1/2 * ∫ x, |f x|) + C * (row α n).A * π * (1/2 * ∫ x, |f' x|) :=
          add_le_add (q4.trans (mul_le_mul b2 q2 (integral_nonneg fun x => abs_nonneg _) p2))
            (q3.trans (mul_le_mul b1 q1 (integral_nonneg fun x => abs_nonneg _) p1))
      _ = C * π / 2 * ((row α n).A * (∫ x, |f' x|) + (row α (n+1)).A * ∫ x, |f x|) := by ring
  · intro φ φ' x
    have n1 : ∀ (ψ : ℝ →ᵇ ℝ) (y : ℝ), |conv (Ker α N n (n+1)) ψ y| ≤ 1/2 * ‖ψ‖ := fun ψ y => by
      have := conv_sup_le' cU.int (fun y => ψ.norm_coe_le_norm y) y
      rwa [mU] at this
    have n2 : ∀ (ψ : ℝ →ᵇ ℝ) (y : ℝ), |conv (Ker α N (n+1) n) ψ y| ≤ 1/2 * ‖ψ‖ := fun ψ y => by
      have := conv_sup_le' cD.int (fun y => ψ.norm_coe_le_norm y) y
      rwa [mD] at this
    have e : MS α i n (IK α N n (n+1) φ') x - MS α i (n+1) (IK α N (n+1) n φ) x =
        (row α (n+1)).σ * conv (BR α (n+1) i) (conv (Ker α N (n+1) n) φ) x -
          (row α n).σ * conv (BR α n i) (conv (Ker α N n (n+1)) φ') x := by
      have e1 : IK α N n (n+1) φ' = fun y => -conv (Ker α N n (n+1)) φ' y := by
        funext y; unfold IK; rw [ite_eq_right (by omega), zero_sub]
      have e2 : IK α N (n+1) n φ = fun y => -conv (Ker α N (n+1) n) φ y := by
        funext y; unfold IK; rw [ite_eq_right (by omega), zero_sub]
      unfold MS
      rw [e1, e2, conv_neg_right, conv_neg_right, sy, sy, ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, hs, hs, one_mul, one_mul]
    have q1 := conv_sup_le' cB'.int (n2 φ) x
    have q2 := conv_sup_le' cB.int (n1 φ') x
    have r1 := q1.trans (mul_le_mul_of_nonneg_right b2 (by positivity))
    have r2 := q2.trans (mul_le_mul_of_nonneg_right b1 (by positivity))
    calc _ ≤ C * (row α (n+1)).A * π * (1/2 * ‖φ‖) + C * (row α n).A * π * (1/2 * ‖φ'‖) := add_le_add r1 r2
      _ = C * π / 2 * ((row α n).A * ‖φ'‖ + (row α (n+1)).A * ‖φ‖) := by ring

#print axioms truncated_D
#print axioms truncated_L
#print axioms crossing_mass
#print axioms crossing_bound
end XXZ.AnnalsGibbs.TBA.Plane
end
