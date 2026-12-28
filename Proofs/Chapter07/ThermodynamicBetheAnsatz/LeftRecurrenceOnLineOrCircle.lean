import AnnalsGibbs.ClaudeTBAAxConv

/-!
The kernels B_ij of (7.3) for Δ ≥ 1, on the rapidity spaces of Section 4.1, and the inversion
(7.8) of the nearest-neighbour equations.  All rows are ordinary, σ_i = 1 and φ_i = 0.
With C_ij = Σ_{l<m} a_{|i-j|+2l+1}, m = min(i,j), one has B_ij = C_{i,j-1} + C_{i,j+1} and
s * B_ij = C_ij - δ_ij s, which gives (7.8) at once.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis

/-- |i - j|. -/
def gap (i j : ℕ) : ℕ := (i - j) + (j - i)

theorem gap_symm (i j : ℕ) : gap i j = gap j i := by unfold gap; omega

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-! ### Sums of kernels -/

theorem Ker.zero : Ker μ fun _ : X => (0:ℝ) :=
  ⟨continuous_const, fun _ => le_rfl, integrable_zero _ _ _, 0, fun _ => le_rfl⟩

theorem Ker.add {k f : X → ℝ} (hk : Ker μ k) (hf : Ker μ f) : Ker μ fun x => k x + f x := by
  obtain ⟨A, hA⟩ := hk.bdd
  obtain ⟨B, hB⟩ := hf.bdd
  exact ⟨hk.cont.add hf.cont, fun x => add_nonneg (hk.nonneg x) (hf.nonneg x), hk.int.add hf.int,
    A + B, fun x => add_le_add (hA x) (hB x)⟩

theorem Ker.ite {k : X → ℝ} (hk : Ker μ k) (p : Prop) [Decidable p] :
    Ker μ fun x => if p then k x else 0 := by
  by_cases h : p
  · simpa only [ite_eq_left h] using hk
  · simpa only [ite_eq_right h] using Ker.zero

theorem Ker.sum {F : ℕ → X → ℝ} (hF : ∀ l, Ker μ (F l)) (m : ℕ) :
    Ker μ fun x => ∑ l ∈ range m, F l x := by
  induction m with
  | zero => simpa using Ker.zero
  | succ m ih => simp only [Finset.sum_range_succ]; exact ih.add (hF m)

theorem conv_sum {k : X → ℝ} (hk : Ker μ k) {F : ℕ → X → ℝ} (hF : ∀ l, Ker μ (F l)) (m : ℕ) (x : X) :
    conv μ k (fun u => ∑ l ∈ range m, F l u) x = ∑ l ∈ range m, conv μ k (F l) x := by
  induction m with
  | zero => simpa using conv_zero k x
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    rw [conv_add hk (Ker.sum hF m).lx (hF m).lx, ih]

/-! ### The kernels -/

variable (M : Model X μ)

theorem ker_s : Ker μ M.S.s := by
  obtain ⟨A, hA⟩ := M.s_bm.bdd
  exact ⟨M.S.cont, fun x => (M.S.pos x).le, M.S.int, A, fun x => (le_abs_self _).trans (hA x)⟩

theorem ker_a (n : ℕ) : Ker μ (M.a (n+1)) := by
  obtain ⟨A, hA⟩ := M.a_bdd
  exact ⟨M.a_cont n, fun x => (M.a_pos n x).le, M.a_int n, A, hA n⟩

/-- a_n for n ≥ 1 and a(0,0) = 0. -/
def a0 (n : ℕ) (x : X) : ℝ := if n = 0 then 0 else M.a n x

theorem a0_succ (n : ℕ) (x : X) : a0 M (n+1) x = M.a (n+1) x := ite_eq_right (Nat.succ_ne_zero n)
theorem a0_zero (x : X) : a0 M 0 x = 0 := ite_eq_left rfl

theorem ker_a0 (n : ℕ) : Ker μ (a0 M n) := by
  cases n with
  | zero => rw [funext (a0_zero M)]; exact Ker.zero
  | succ n => rw [funext (a0_succ M n)]; exact ker_a M n

theorem mass_a0 (n : ℕ) : ∫ x, a0 M n x ∂μ = if n = 0 then 0 else 1 := by
  cases n with
  | zero => simp [a0_zero M]
  | succ n => rw [ite_eq_right (Nat.succ_ne_zero n)]; simp only [a0_succ]; exact M.a_mass n

/-- B_ij as a sum over edges; zero if i = 0 or j = 0. -/
def Bk (i j : ℕ) (x : X) : ℝ := Plane.trap (fun l => a0 M (gap i j + 2*l) x) (min i j)

/-- (7.3): B_ij = Σ_{l=0}^m w_{m,l} a(|i-j| + 2l), m = min(i,j). -/
theorem Bk_eq {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (x : X) :
    Bk M i j x = ∑ l ∈ range (min i j + 1), (Scat.w (min i j) l : ℝ) * a0 M (gap i j + 2*l) x :=
  (Scat.sum_w (fun l => a0 M (gap i j + 2*l) x) (le_min hi hj)).symm

/-- C_ij = Σ_{l<m} a_{|i-j|+2l+1}. -/
def Ck (i j : ℕ) (x : X) : ℝ := ∑ l ∈ range (min i j), M.a (gap i j + 2*l + 1) x

theorem Bk_symm (i j : ℕ) : Bk M i j = Bk M j i := by unfold Bk; rw [min_comm, gap_symm]
theorem Ck_symm (i j : ℕ) : Ck M i j = Ck M j i := by unfold Ck; rw [min_comm, gap_symm]

theorem ker_Bk (i j : ℕ) : Ker μ (Bk M i j) :=
  Ker.sum (fun l => (ker_a0 M (gap i j + 2*l)).add (ker_a0 M (gap i j + 2*(l+1)))) _

theorem ker_Ck (i j : ℕ) : Ker μ (Ck M i j) := Ker.sum (fun l => ker_a M (gap i j + 2*l)) _

theorem Bk_zero (j : ℕ) : Bk M 0 j = fun _ => 0 := by
  funext x; unfold Bk Plane.trap; rw [Nat.zero_min]; simp

/-- B_ij = C_{i,j-1} + C_{i,j+1}. -/
theorem Bk_C (i k : ℕ) (x : X) : Bk M i (k+1) x = Ck M i k x + Ck M i (k+2) x := by
  unfold Bk Ck Plane.trap
  rcases lt_trichotomy i (k+1) with h | rfl | h
  · -- i ≤ k
    obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
    rw [show min i (i+d+1) = i by omega, show min i (i+d) = i by omega, show min i (i+d+2) = i by omega,
      show gap i (i+d+1) = d + 1 by unfold gap; omega, show gap i (i+d) = d by unfold gap; omega,
      show gap i (i+d+2) = d + 2 by unfold gap; omega, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    change a0 M (d + 1 + 2*l) x + a0 M (d + 1 + 2*(l+1)) x = _
    rw [show d + 1 + 2*l = d + 2*l + 1 by ring, show d + 1 + 2*(l+1) = d + 2 + 2*l + 1 by ring,
      a0_succ, a0_succ]
  · -- i = k + 1
    rw [show min (k+1) (k+1) = k+1 by omega, show min (k+1) k = k by omega,
      show min (k+1) (k+2) = k+1 by omega, show gap (k+1) (k+1) = 0 by unfold gap; omega,
      show gap (k+1) k = 1 by unfold gap; omega, show gap (k+1) (k+2) = 1 by unfold gap; omega,
      Finset.sum_add_distrib, Finset.sum_range_succ']
    have e1 : ∀ l, a0 M (0 + 2*(l+1)) x = M.a (1 + 2*l + 1) x := fun l => by
      rw [show 0 + 2*(l+1) = (1 + 2*l) + 1 by ring, a0_succ]
    simp only [e1, mul_zero, add_zero, a0_zero]
  · -- i ≥ k + 2
    obtain ⟨d, rfl⟩ : ∃ d, i = k + 2 + d := ⟨i - (k+2), by omega⟩
    rw [show min (k+2+d) (k+1) = k+1 by omega, show min (k+2+d) k = k by omega,
      show min (k+2+d) (k+2) = k+2 by omega, show gap (k+2+d) (k+1) = d + 1 by unfold gap; omega,
      show gap (k+2+d) k = d + 2 by unfold gap; omega, show gap (k+2+d) (k+2) = d by unfold gap; omega,
      Finset.sum_add_distrib, Finset.sum_range_succ (fun l => a0 M (d + 1 + 2*(l+1)) x),
      Finset.sum_range_succ (fun l => M.a (d + 2*l + 1) x) (k+1)]
    have e1 : ∀ l, a0 M (d + 1 + 2*l) x = M.a (d + 2*l + 1) x := fun l => by
      rw [show d + 1 + 2*l = d + 2*l + 1 by ring, a0_succ]
    have e2 : ∀ l, M.a (d + 2 + 2*l + 1) x = M.a (d + 2*(l+1) + 1) x := fun l => by
      rw [show d + 2 + 2*l + 1 = d + 2*(l+1) + 1 by ring]
    simp only [e1, e2]
    ring

/-- s * (a_n + a_{n+2}) = a_{n+1} - δ_{n0} s. -/
theorem s_edge (n : ℕ) (x : X) : conv μ M.S.s (a0 M n) x + conv μ M.S.s (a0 M (n+2)) x =
    M.a (n+1) x - if n = 0 then M.S.s x else 0 := by
  have hc : ∀ f, conv μ M.S.s f x = M.S.cv f x := fun f => (M.S.cv_eq_convolution f x).symm
  rw [hc, hc]
  cases n with
  | zero =>
    rw [ite_eq_left rfl, M.first, funext (a0_zero M), funext (a0_succ M 1), M.S.cv_const]; ring
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), M.step, funext (a0_succ M n), funext (a0_succ M (n+2))]; ring

/-- s * B_ij = C_ij - δ_ij s. -/
theorem s_Bk {i j : ℕ} (hj : 1 ≤ j) (x : X) :
    conv μ M.S.s (Bk M i j) x + (if i = j then M.S.s x else 0) = Ck M i j x := by
  have h1 : conv μ M.S.s (Bk M i j) x = ∑ l ∈ range (min i j),
      (M.a (gap i j + 2*l + 1) x - if gap i j + 2*l = 0 then M.S.s x else 0) := by
    refine (conv_sum (ker_s M) (fun l => (ker_a0 M (gap i j + 2*l)).add
      (ker_a0 M (gap i j + 2*(l+1)))) _ x).trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [conv_add (ker_s M) (ker_a0 M _).lx (ker_a0 M _).lx]
    exact s_edge M (gap i j + 2*l) x
  have h2 : ∑ l ∈ range (min i j), (if gap i j + 2*l = 0 then M.S.s x else 0) =
      if i = j then M.S.s x else 0 := by
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl, show gap i i = 0 by unfold gap; omega, min_self,
        Finset.sum_eq_single 0 (fun l _ hl => ite_eq_right (by omega))
          (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
      exact ite_eq_left rfl
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun l _ => ite_eq_right (by unfold gap; omega)
  rw [h1, Finset.sum_sub_distrib, h2]
  unfold Ck; ring

/-- s * B_1j = a_j - δ_j1 s: the last identity of (7.8). -/
theorem s_first {j : ℕ} (hj : 1 ≤ j) (x : X) :
    conv μ M.S.s (Bk M 1 j) x + (if 1 = j then M.S.s x else 0) = M.a j x := by
  rw [s_Bk M hj]
  unfold Ck
  rw [show min 1 j = 1 by omega, Finset.sum_range_one]
  congr 1
  unfold gap; omega

theorem ker_sB {i j : ℕ} (hj : 1 ≤ j) : Ker μ (conv μ M.S.s (Bk M i j)) := by
  have e : conv μ M.S.s (Bk M i j) = fun x => Ck M i j x - if i = j then M.S.s x else 0 :=
    funext fun x => by rw [← s_Bk M hj x]; ring
  have h0 : ∀ x, 0 ≤ conv μ M.S.s (Bk M i j) x := fun x => by
    rw [conv_swap]
    exact integral_nonneg fun y => mul_nonneg (M.S.pos _).le ((ker_Bk M i j).nonneg _)
  obtain ⟨A, hA⟩ := (ker_Ck M i j).bdd
  refine ⟨?_, h0, conv_int (ker_s M) (ker_Bk M i j).int, A, fun x => ?_⟩
  · rw [e]; exact (ker_Ck M i j).cont.sub ((ker_s M).ite (i = j)).cont
  · refine le_trans ?_ (hA x)
    rw [← s_Bk M hj x]
    have := ((ker_s M).ite (i = j)).nonneg x
    linarith

/-- (7.8) for Δ ≥ 1: B_ij = s * (B_{i-1,j} + B_{i+1,j}) + 1_{|i-j|=1} s, B_0j = 0. -/
theorem Bk_rec {i j : ℕ} (hj : 1 ≤ j) (x : X) : Bk M (i+1) j x =
    (conv μ M.S.s (Bk M i j) x + if i = j then M.S.s x else 0) +
      (conv μ M.S.s (Bk M (i+2) j) x + if i + 2 = j then M.S.s x else 0) := by
  rw [s_Bk M hj, s_Bk M hj, Bk_symm, Bk_C, Ck_symm M j i, Ck_symm M j (i+2)]

/-- ∫ B_ij = 2 min(i,j) - δ_ij. -/
theorem mass_Bk {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ∫ x, Bk M i j x ∂μ = 2 * (min i j : ℕ) - if i = j then 1 else 0 := by
  have h1 : ∫ x, Bk M i j x ∂μ = ∑ l ∈ range (min i j),
      ((if gap i j + 2*l = 0 then (0:ℝ) else 1) + 1) := by
    change ∫ x, ∑ l ∈ range (min i j), (a0 M (gap i j + 2*l) x + a0 M (gap i j + 2*(l+1)) x) ∂μ = _
    rw [integral_finsetSum (range (min i j)) (f := fun l x => a0 M (gap i j + 2*l) x +
      a0 M (gap i j + 2*(l+1)) x) fun l _ => ((ker_a0 M _).int.add (ker_a0 M _).int)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_add (ker_a0 M _).int (ker_a0 M _).int, mass_a0, mass_a0,
      ite_eq_right (show gap i j + 2*(l+1) ≠ 0 by omega)]
  have h2 : ∀ l, (if gap i j + 2*l = 0 then (0:ℝ) else 1) = 1 - if gap i j + 2*l = 0 then 1 else 0 :=
    fun l => by split_ifs <;> norm_num
  have h3 : ∑ l ∈ range (min i j), (if gap i j + 2*l = 0 then (1:ℝ) else 0) = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl, show gap i i = 0 by unfold gap; omega, min_self,
        Finset.sum_eq_single 0 (fun l _ hl => ite_eq_right (by omega))
          (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
      exact ite_eq_left rfl
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun l _ => ite_eq_right (by unfold gap; omega)
  rw [h1]
  simp only [h2]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h3]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  ring

theorem mass_Bk_le (i j : ℕ) : ∫ x, Bk M i j x ∂μ ≤ 2 * (min i j : ℕ) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Bk_zero]; simp
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Bk_symm, Bk_zero]; simp
  rw [mass_Bk M hi hj]
  split_ifs <;> linarith

/-! ### The operator K on series -/

/-- (K f)_i = s * f_{i-1} + s * f_{i+1}, f_0 = 0. -/
def Kf (f : ℕ → X → ℝ) (i : ℕ) (x : X) : ℝ :=
  (if i = 1 then 0 else conv μ M.S.s (f (i-1)) x) + conv μ M.S.s (f (i+1)) x

/-- K is the operator of Section 4.1. -/
theorem KOp_eq {f : ℕ → X → ℝ} (hf : ∀ j, 1 ≤ j → LX μ (f j)) {i : ℕ} (hi : 1 ≤ i) (x : X) :
    KOp μ M.S.s f i x = Kf M f i x := by
  unfold Kf
  change conv μ M.S.s (fun y => (if i = 1 then 0 else f (i-1) y) + f (i+1) y) x = _
  by_cases h : i = 1
  · simp only [ite_eq_left h, zero_add]
  · simp only [ite_eq_right h]
    exact conv_add (ker_s M) (hf (i-1) (by omega)) (hf (i+1) (by omega)) x

/-- The j-th term of Σ_j B_ij * g_j. -/
def rowB (g : ℕ → X → ℝ) (i j : ℕ) (x : X) : ℝ := conv μ (Bk M i (j+1)) (g (j+1)) x

theorem rowB_zero (g : ℕ → X → ℝ) (j : ℕ) (x : X) : rowB M g 0 j x = 0 := by
  unfold rowB; rw [Bk_zero, conv_zero_left]

theorem s_rowB {g : ℕ → X → ℝ} (hg : ∀ j, 1 ≤ j → LX μ (g j)) (i j : ℕ) (x : X) :
    conv μ M.S.s (rowB M g i j) x + (if i = j + 1 then conv μ M.S.s (g (j+1)) x else 0) =
      conv μ (Ck M i (j+1)) (g (j+1)) x := by
  have hj : 1 ≤ j + 1 := by omega
  have e : Ck M i (j+1) = fun u => conv μ M.S.s (Bk M i (j+1)) u + if i = j + 1 then M.S.s u else 0 :=
    funext fun u => (s_Bk M hj u).symm
  rw [e, conv_add_left (ker_sB M hj) ((ker_s M).ite (i = j+1)) (hg (j+1) hj),
    ← conv_assoc (ker_s M) (ker_Bk M i (j+1)) (hg (j+1) hj)]
  congr 1
  by_cases h : i = j + 1
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]; exact (conv_zero_left _ x).symm

/-- One column of (7.8), applied to g. -/
theorem rowB_rec {g : ℕ → X → ℝ} (hg : ∀ j, 1 ≤ j → LX μ (g j)) (i j : ℕ) (x : X) :
    conv μ M.S.s (rowB M g i j) x + conv μ M.S.s (rowB M g (i+2) j) x =
      rowB M g (i+1) j x - ((if i = j + 1 then conv μ M.S.s (g (j+1)) x else 0) +
        if i + 1 = j then conv μ M.S.s (g (j+1)) x else 0) := by
  have h1 := s_rowB M hg i j x
  have h2 := s_rowB M hg (i+2) j x
  have h3 : rowB M g (i+1) j x = conv μ (Ck M i (j+1)) (g (j+1)) x +
      conv μ (Ck M (i+2) (j+1)) (g (j+1)) x := by
    rw [← conv_add_left (ker_Ck M _ _) (ker_Ck M _ _) (hg (j+1) (by omega))]
    unfold rowB
    congr 1
    funext u
    rw [Bk_symm, Bk_C, Ck_symm M (j+1) i, Ck_symm M (j+1) (i+2)]
  have h4 : (if i + 2 = j + 1 then conv μ M.S.s (g (j+1)) x else 0) =
      if i + 1 = j then conv μ M.S.s (g (j+1)) x else 0 := by
    by_cases h : i + 1 = j
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [h4] at h2
  rw [h3]; linarith

/-- K (Σ_j B_{·j} * g_j) = Σ_j B_ij * g_j - K g. -/
theorem apply_K {g S : ℕ → X → ℝ} (hg : ∀ j, 1 ≤ j → LX μ (g j))
    (hE : ∀ i, 1 ≤ i → Exch μ M.S.s (rowB M g i))
    (hS : ∀ i, 1 ≤ i → ∀ᵐ y ∂μ, HasSum (fun j => rowB M g i j y) (S i y))
    {i : ℕ} (hi : 1 ≤ i) {x : X} (hx : HasSum (fun j => rowB M g i j x) (S i x)) :
    Kf M S i x = S i x - Kf M g i x := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  -- the left side as a series
  have h1 : HasSum (fun j => conv μ M.S.s (rowB M g n j) x + conv μ M.S.s (rowB M g (n+2) j) x)
      (Kf M S (n+1) x) := by
    unfold Kf
    refine HasSum.add ?_ ((hE (n+2) (by omega)).hasSum (hS (n+2) (by omega)) x)
    by_cases h : n + 1 = 1
    · obtain rfl : n = 0 := by omega
      rw [ite_eq_left h]
      have e : ∀ j, conv μ M.S.s (rowB M g 0 j) x = 0 := fun j => by
        rw [funext (rowB_zero M g j), conv_zero]
      simp only [e]
      exact hasSum_zero
    · rw [ite_eq_right h]
      exact (hE n (by omega)).hasSum (hS n (by omega)) x
  -- the diagonal terms
  have h2 : HasSum (fun j => (if n = j + 1 then conv μ M.S.s (g (j+1)) x else 0) +
        if n + 1 = j then conv μ M.S.s (g (j+1)) x else 0) (Kf M g (n+1) x) := by
    unfold Kf
    refine HasSum.add ?_ ?_
    · by_cases h : n + 1 = 1
      · obtain rfl : n = 0 := by omega
        rw [ite_eq_left h]
        have e : ∀ j, (if 0 = j + 1 then conv μ M.S.s (g (j+1)) x else 0) = 0 := fun j =>
          ite_eq_right (by omega)
        simp only [e]
        exact hasSum_zero
      · rw [ite_eq_right h]
        have h3 := hasSum_ite_eq (n-1) (conv μ M.S.s (g n) x)
        have e : (fun j => if n = j + 1 then conv μ M.S.s (g (j+1)) x else 0) =
            fun j => if j = n - 1 then conv μ M.S.s (g n) x else 0 := funext fun j => by
          by_cases h5 : n = j + 1
          · rw [ite_eq_left h5, ite_eq_left (by omega), ← h5]
          · rw [ite_eq_right h5, ite_eq_right (by omega)]
        rw [e]; exact h3
    · have h3 := hasSum_ite_eq (n+1) (conv μ M.S.s (g (n+2)) x)
      have e : (fun j => if n + 1 = j then conv μ M.S.s (g (j+1)) x else 0) =
          fun j => if j = n + 1 then conv μ M.S.s (g (n+2)) x else 0 := funext fun j => by
        by_cases h5 : n + 1 = j
        · subst h5; rw [ite_eq_left rfl]
        · rw [ite_eq_right h5, ite_eq_right (Ne.symm h5)]
      rw [e]; exact h3
  have h3 := hx.sub h2
  have e : (fun j => conv μ M.S.s (rowB M g n j) x + conv μ M.S.s (rowB M g (n+2) j) x) =
      fun j => rowB M g (n+1) j x - ((if n = j + 1 then conv μ M.S.s (g (j+1)) x else 0) +
        if n + 1 = j then conv μ M.S.s (g (j+1)) x else 0) := funext fun j => rowB_rec M hg n j x
  rw [e] at h1
  exact h1.unique h3

#print axioms Bk_rec
#print axioms mass_Bk
#print axioms apply_K
end XXZ.AnnalsGibbs.TBA.Axis
end
