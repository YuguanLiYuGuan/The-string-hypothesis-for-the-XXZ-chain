import AnnalsGibbs.ClaudeTBAProp43
import AnnalsGibbs.ClaudeTBASubgrad
import Mathlib.Analysis.Normed.Group.Tannery

/-!
The field z for Δ ≥ 1, directly from the TBA equations.  The potentials are Lipschitz in z with
constant j, 0 ≤ l_j(z') - l_j(z) ≤ j(|z'| - |z|) for |z| ≤ |z'|, uniformly in the rapidity and in b.
Hence the densities and ν are continuous in z, P_z = ν - 1/2 holds for every z ≤ 0 without a
differentiability assumption, and every 0 < ν ≤ 1/2 has exactly one field z ≤ 0 (Theorem A).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

/-! ### The characters as functions of the field -/

theorem chi_succ_cosh (z : ℝ) (D : ℕ) :
    chi z (D+1) = chi z D * Real.cosh (z/2) + Real.cosh (D * z / 2) := by
  unfold chi
  split_ifs with h
  · subst h; push_cast; simp
  · have hs := sinh_half_ne h
    have e1 : ((D+1 : ℕ):ℝ) * z / 2 = D * z / 2 + z / 2 := by push_cast; ring
    rw [e1, Real.sinh_add]
    field_simp

theorem chi_succ_exp (z : ℝ) (D : ℕ) :
    chi z (D+1) = Real.exp (z/2) * chi z D + Real.exp (-(D * z / 2)) := by
  rw [chi_succ_cosh]
  have h : chi z D * Real.sinh (z/2) = Real.sinh (D * z / 2) := by
    unfold chi
    split_ifs with h
    · subst h; simp
    · exact div_mul_cancel₀ _ (sinh_half_ne h)
  rw [← Real.cosh_add_sinh (z/2), ← Real.cosh_sub_sinh (D * z / 2)]
  linear_combination -h

/-- χ_D is increasing in |z|. -/
theorem chi_mono {w z : ℝ} (h : |w| ≤ |z|) (D : ℕ) : chi w D ≤ chi z D := by
  induction D with
  | zero => rw [chi_zero, chi_zero]
  | succ D ih =>
    rw [chi_succ_cosh, chi_succ_cosh]
    have h1 : Real.cosh (w/2) ≤ Real.cosh (z/2) := by
      rw [Real.cosh_le_cosh, abs_div, abs_div]
      exact div_le_div_of_nonneg_right h (abs_nonneg _)
    have h2 : Real.cosh (D * w / 2) ≤ Real.cosh (D * z / 2) := by
      rw [Real.cosh_le_cosh, abs_div, abs_div, abs_mul, abs_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (abs_nonneg _)
    have h3 : 0 ≤ chi z D := (Nat.cast_nonneg D).trans (le_chi z D)
    have h4 : 0 < Real.cosh (w/2) := Real.cosh_pos _
    exact add_le_add (mul_le_mul ih h1 h4.le h3) h2

/-- e^{-(D-1)z/2} χ_D(z) = Σ_{k<D} e^{-kz} is decreasing in z ≥ 0 and at least 1. -/
theorem chi_scaled {w z : ℝ} (hw : 0 ≤ w) (h : w ≤ z) (n : ℕ) :
    Real.exp (-(n * z / 2)) * chi z (n+1) ≤ Real.exp (-(n * w / 2)) * chi w (n+1) ∧
      1 ≤ Real.exp (-(n * z / 2)) * chi z (n+1) := by
  have key : ∀ y : ℝ, ∀ n : ℕ, Real.exp (-((n+1 : ℕ) * y / 2)) * chi y (n+1+1) =
      Real.exp (-(n * y / 2)) * chi y (n+1) + Real.exp (-((n+1 : ℕ) * y)) := fun y n => by
    rw [chi_succ_exp y (n+1), mul_add, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    · congr 1; push_cast; ring
    · push_cast; ring
  induction n with
  | zero => simp [chi_one]
  | succ n ih =>
    rw [key, key]
    have h1 : Real.exp (-((n+1 : ℕ) * z)) ≤ Real.exp (-((n+1 : ℕ) * w)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))
    exact ⟨add_le_add ih.1 h1, ih.2.trans (le_add_of_nonneg_right (Real.exp_pos _).le)⟩

theorem lref_abs (z : ℝ) (j : ℕ) : lref |z| j = lref z j := by
  unfold lref; rw [chi_abs, chi_abs]

/-- 0 ≤ l⁰_j(z) - l⁰_j(w) ≤ j(|z| - |w|). -/
theorem lref_field {w z : ℝ} (h : |w| ≤ |z|) (n : ℕ) :
    0 ≤ lref z (n+1) - lref w (n+1) ∧ lref z (n+1) - lref w (n+1) ≤ (n+1) * (|z| - |w|) := by
  have hp : ∀ y : ℝ, ∀ n, 0 < chi y (n+1) := fun y n => chi_pos y (by omega)
  have key : ∀ n : ℕ, Real.log (chi z (n+1)) - Real.log (chi w (n+1)) ≤ n * (|z| - |w|) / 2 := by
    intro n
    have h1 := (chi_scaled (abs_nonneg w) h n).1
    rw [chi_abs, chi_abs] at h1
    have h2 := Real.log_le_log (mul_pos (Real.exp_pos _) (hp z n)) h1
    rw [Real.log_mul (Real.exp_pos _).ne' (hp z n).ne', Real.log_mul (Real.exp_pos _).ne' (hp w n).ne',
      Real.log_exp, Real.log_exp] at h2
    linarith
  rw [lref_split z (by omega), lref_split w (by omega)]
  have h1 := Real.log_le_log (hp w n) (chi_mono h (n+1))
  have h2 := Real.log_le_log (hp w (n+2)) (chi_mono h (n+3))
  have h3 := key n
  have h4 := key (n+2)
  push_cast at h4
  exact ⟨by linarith, by linarith⟩

/-- l⁰_j ≥ j|z| and l⁰_j ≥ log(j(j+2)). -/
theorem le_lref (z : ℝ) (n : ℕ) :
    (n+1) * |z| ≤ lref z (n+1) ∧ Real.log ((n+1) * (n+3)) ≤ lref z (n+1) := by
  have hp : ∀ n, 0 < chi z (n+1) := fun n => chi_pos z (by omega)
  constructor
  · have key : ∀ n : ℕ, n * |z| / 2 ≤ Real.log (chi z (n+1)) := by
      intro n
      have h1 := (chi_scaled (abs_nonneg z) le_rfl n).2
      rw [chi_abs] at h1
      have h2 := Real.log_le_log one_pos h1
      rw [Real.log_one, Real.log_mul (Real.exp_pos _).ne' (hp n).ne', Real.log_exp] at h2
      linarith
    rw [lref_split z (by omega)]
    have h3 := key n
    have h4 := key (n+2)
    push_cast at h4
    linarith
  · unfold lref
    refine Real.log_le_log (by positivity) (mul_le_mul ?_ ?_ (by positivity) (hp n).le)
    · have := le_chi z (n+1); push_cast at this; exact this
    · have := le_chi z (n+3); push_cast at this; exact this

/-! ### Comparison with a source -/

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

namespace Model
variable (M : Model X μ)

/-- Sources that are constant in x and summable over the rows: v ≤ Kv₊ + R gives v_j ≤ 2j Σ_i R_i. -/
theorem compare_source {v : ℕ → X → ℝ} (hm : ∀ n, BM (v (n+1))) {C : ℝ}
    (hC : ∀ n x, v (n+1) x ≤ C) {R : ℕ → ℝ} (hR : ∀ n, 0 ≤ R n) (hs : Summable R)
    (h1 : ∀ x, v 1 x ≤ M.S.cv (fun y => max (v 2 y) 0) x + R 0)
    (h2 : ∀ n x, v (n+2) x ≤
      M.S.cv (fun y => max (v (n+1) y) 0) x + M.S.cv (fun y => max (v (n+3) y) 0) x + R (n+1))
    (n : ℕ) (x : X) : v (n+1) x ≤ 2 * (n+1) * ∑' i, R i := by
  obtain ⟨A, hA⟩ : ∃ A, A = ∑' i, R i := ⟨_, rfl⟩
  set P : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, R i with hP
  have hPA : ∀ k, P k ≤ A := fun k => hA ▸ hs.sum_le_tsum _ fun i _ => hR i
  have hP0 : ∀ k, 0 ≤ P k := fun k => Finset.sum_nonneg fun i _ => hR i
  have hPs : ∀ k, P (k+1) = P k + R k := fun k => Finset.sum_range_succ _ _
  set S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, 2 * P i with hS
  have hSs : ∀ k, S (k+1) = S k + 2 * P k := fun k => Finset.sum_range_succ _ _
  have hS0 : S 0 = 0 := by simp [hS]
  have hP00 : P 0 = 0 := by simp [hP]
  have hSA : ∀ k : ℕ, S k ≤ 2 * k * A := fun k => by
    induction k with
    | zero => rw [hS0]; simp
    | succ k ih => rw [hSs]; push_cast; linarith [hPA k]
  have hSn : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg fun i _ => by
    have := hP0 i; positivity
  -- the solution of the constant equation with this source
  set δ : ℕ → ℝ := fun k => 2 * k * A - S k with hδ
  have hδ0 : ∀ k, 0 ≤ δ k := fun k => sub_nonneg.2 (hSA k)
  have hδ1 : δ 1 = δ 2 / 2 + R 0 := by
    simp only [hδ, hSs, hS0, hPs, hP00]; push_cast; ring
  have hδs : ∀ k, δ (k+2) = (δ (k+1) + δ (k+3)) / 2 + R (k+1) := fun k => by
    simp only [hδ, hSs, hPs]; push_cast; ring
  have hcv : ∀ i x, M.S.cv (fun y => max (v (i+1) y) 0) x ≤
      M.S.cv (fun y => max (v (i+1) y - δ (i+1)) 0) x + δ (i+1) / 2 := fun i x => by
    have hb : BM fun y => max (v (i+1) y - δ (i+1)) 0 := ((hm i).sub (BM.const _)).max_zero
    rw [← M.S.cv_const (δ (i+1)) x, ← M.S.cv_add hb (BM.const _)]
    refine M.S.cv_mono (hm i).max_zero (hb.add (BM.const _)) (fun y => ?_) x
    refine max_le ?_ (add_nonneg (le_max_right _ _) (hδ0 _))
    linarith [le_max_left (v (i+1) y - δ (i+1)) 0]
  have h := M.compare (v := fun k x => v k x - δ k) (C := C)
    (fun n => ((hm n).sub (BM.const _)).meas) (fun n x => by linarith [hC n x, hδ0 (n+1)])
    (fun x => by
      have := hcv 1 x
      have e := h1 x
      rw [hδ1]
      linarith)
    (fun k x => by
      have e1 := hcv k x
      have e2 := hcv (k+2) x
      have e := h2 k x
      rw [hδs k]
      linarith) n x
  have h3 : δ (n+1) ≤ 2 * (n+1) * A := by
    have := hSn (n+1)
    simp only [hδ]; push_cast; linarith
  rw [← hA]
  linarith

/-! ### The potentials as functions of the field -/

/-- 0 ≤ l_j(z) - l_j(w) ≤ j(|z| - |w|) for |w| ≤ |z|, at every rapidity. -/
theorem l_field {w z : ℝ} (h : |w| ≤ |z|) (b : ℝ) (n : ℕ) (x : X) :
    0 ≤ M.l z b (n+1) x - M.l w b (n+1) x ∧
      M.l z b (n+1) x - M.l w b (n+1) x ≤ (n+1) * (|z| - |w|) := by
  obtain ⟨N, hN⟩ := M.a_bdd
  have hg := M.g_pos
  have hE : ∀ z n x, |M.l z b (n+1) x - lref z (n+1)| ≤ 4 * π * |b| * M.g * N := fun z n x =>
    (M.abs_l_sub_le z b n x).trans (mul_le_mul_of_nonneg_left (hN n x) (by positivity))
  constructor
  · -- the smaller field gives the smaller potential
    have h1 := M.compare (v := fun k x => M.l w b k x - M.l z b k x)
      (C := 2 * (4 * π * |b| * M.g * N)) (fun n => ((M.l_bm w b _).sub (M.l_bm z b _)).meas)
      (fun n x => by
        have e1 := (abs_le.1 (hE w n x)).2
        have e2 := (abs_le.1 (hE z n x)).1
        have e3 := (lref_field h n).1
        linarith)
      (fun x => by
        rw [M.l_first, M.l_first]
        have e := M.S.cv_mono ((M.h_bm w b 2).sub (M.h_bm z b 2))
          ((M.l_bm w b 2).sub (M.l_bm z b 2)).max_zero (fun y => soft_sub_le_max _ _) x
        rw [M.S.cv_sub (M.h_bm w b 2) (M.h_bm z b 2)] at e
        linarith)
      (fun k x => by
        rw [M.l_step, M.l_step]
        have e := fun i => M.S.cv_mono ((M.h_bm w b i).sub (M.h_bm z b i))
          ((M.l_bm w b i).sub (M.l_bm z b i)).max_zero (fun y => soft_sub_le_max _ _) x
        have e1 := e (k+1)
        have e2 := e (k+3)
        rw [M.S.cv_sub (M.h_bm w b _) (M.h_bm z b _)] at e1 e2
        linarith) n x
    linarith
  · obtain ⟨ε, hε⟩ : ∃ ε, ε = |z| - |w| := ⟨_, rfl⟩
    have hε0 : 0 ≤ ε := hε ▸ sub_nonneg.2 h
    have hstep : ∀ (i : ℕ) x, M.S.cv (M.h z b i) x - M.S.cv (M.h w b i) x ≤
        M.S.cv (fun y => max (M.l z b i y - M.l w b i y - i * ε) 0) x + i * ε / 2 :=
      fun i x => by
        have hb : BM fun y => max (M.l z b i y - M.l w b i y - i * ε) 0 :=
          (((M.l_bm z b _).sub (M.l_bm w b _)).sub (BM.const _)).max_zero
        rw [← M.S.cv_const (i * ε) x, ← M.S.cv_add hb (BM.const _),
          ← M.S.cv_sub (M.h_bm z b _) (M.h_bm w b _)]
        refine M.S.cv_mono ((M.h_bm z b _).sub (M.h_bm w b _)) (hb.add (BM.const _)) (fun y => ?_) x
        refine (soft_sub_le_max (M.l z b i y) (M.l w b i y)).trans (max_le ?_
          (add_nonneg (le_max_right _ _) (by positivity)))
        linarith [le_max_left (M.l z b i y - M.l w b i y - i * ε) 0]
    have h1 := M.compare (v := fun k x => M.l z b k x - M.l w b k x - k * ε)
      (C := 2 * (4 * π * |b| * M.g * N))
      (fun n => (((M.l_bm z b _).sub (M.l_bm w b _)).sub (BM.const _)).meas)
      (fun n x => by
        have e1 := (abs_le.1 (hE z n x)).2
        have e2 := (abs_le.1 (hE w n x)).1
        have e3 := (lref_field h n).2
        rw [← hε] at e3
        push_cast
        linarith)
      (fun x => by
        have e := hstep 2 x
        rw [M.l_first, M.l_first]
        push_cast at e ⊢
        linarith)
      (fun k x => by
        have e1 := hstep (k+1) x
        have e2 := hstep (k+3) x
        have c : ((k+1:ℕ):ℝ) * ε / 2 + ((k+3:ℕ):ℝ) * ε / 2 = ((k+2:ℕ):ℝ) * ε := by push_cast; ring
        rw [M.l_step, M.l_step]
        linarith) n x
    push_cast at h1
    rw [← hε]
    linarith

theorem abs_l_field (w z b : ℝ) (n : ℕ) (x : X) :
    |M.l z b (n+1) x - M.l w b (n+1) x| ≤ (n+1) * |(|z| - |w|)| := by
  rcases le_total |w| |z| with h | h
  · obtain ⟨h1, h2⟩ := M.l_field h b n x
    rwa [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.2 h)]
  · obtain ⟨h1, h2⟩ := M.l_field h b n x
    rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact h2

/-! ### The densities as functions of the field -/

theorem hasDerivAt_fill (u : ℝ) : HasDerivAt fill (fill u * (1 - fill u)) u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + Real.exp u) (Real.exp u) u := (Real.hasDerivAt_exp u).const_add 1
  have h2 := (Real.hasDerivAt_exp u).div h1 (by positivity)
  refine h2.congr_deriv ?_
  unfold fill
  field_simp

theorem fill_sub_le (x y : ℝ) : |fill x - fill y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fill) (f' := fun u => fill u * (1 - fill u))
    (C := 1) (s := univ) (x := y) (y := x) (fun u _ => (hasDerivAt_fill u).hasDerivWithinAt)
    (fun u _ => by
      have h0 := fill_pos u
      have h1 := fill_lt_one u
      rw [Real.norm_of_nonneg (mul_nonneg h0.le (by linarith))]
      nlinarith) convex_univ (mem_univ _) (mem_univ _)
  simpa using h

/-- 1 - q_j ≤ E e^{-l⁰_j}, with E = exp(4π|b|gN) and N a bound of all a_j. -/
theorem one_sub_q_le {N : ℝ} (hN : ∀ n x, M.a (n+1) x ≤ N) (z b : ℝ) (n : ℕ) (x : X) :
    1 - M.q z b (n+1) x ≤ Real.exp (4 * π * |b| * M.g * N) * Real.exp (-lref z (n+1)) := by
  have hg := M.g_pos
  have h1 : lref z (n+1) - 4 * π * |b| * M.g * N ≤ M.l z b (n+1) x := by
    have h2 := (abs_le.1 (M.abs_l_sub_le z b n x)).1
    have h3 : 4 * π * |b| * M.g * M.a (n+1) x ≤ 4 * π * |b| * M.g * N :=
      mul_le_mul_of_nonneg_left (hN n x) (by positivity)
    linarith
  change 1 - fill (M.l z b (n+1) x) ≤ _
  rw [one_sub_fill, ← Real.exp_add]
  calc (1 + Real.exp (M.l z b (n+1) x))⁻¹ ≤ (Real.exp (M.l z b (n+1) x))⁻¹ :=
        inv_anti₀ (Real.exp_pos _) (by linarith)
    _ = Real.exp (-M.l z b (n+1) x) := (Real.exp_neg _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The modulus of continuity of q in row n+1. -/
def modq (E ε : ℝ) (n : ℕ) : ℝ := min ((n+1) * ε) (E / ((n+1) * (n+3)))

theorem modq_nonneg {E ε : ℝ} (hE : 0 ≤ E) (hε : 0 ≤ ε) (n : ℕ) : 0 ≤ modq E ε n :=
  le_min (by positivity) (by positivity)

theorem summable_row (E : ℝ) : Summable fun n : ℕ => E / (((n:ℝ)+1) * (n+3)) := by
  have h1 : Summable fun n : ℕ => 1 / ((n+1 : ℕ):ℝ) ^ 2 :=
    (_root_.summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)^2) 1).2
      (Real.summable_one_div_nat_pow.2 (by norm_num))
  have h2 : Summable fun n : ℕ => |E| * (1 / ((n+1 : ℕ):ℝ) ^ 2) := h1.mul_left |E|
  refine Summable.of_norm_bounded h2 fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < ((n:ℝ)+1) * (n+3)), div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

theorem summable_modq {E ε : ℝ} (hE : 0 ≤ E) (hε : 0 ≤ ε) : Summable (modq E ε) :=
  Summable.of_nonneg_of_le (modq_nonneg hE hε) (fun n => min_le_right _ _) (summable_row E)

theorem tendsto_modq {E : ℝ} (hE : 0 ≤ E) : Tendsto (fun ε : ℝ => ∑' n, modq E |ε| n) (𝓝 0) (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 (0:ℝ)) (f := fun ε : ℝ => modq E |ε|)
    (g := fun _ : ℕ => (0:ℝ)) (bound := fun n : ℕ => E / (((n:ℝ)+1) * (n+3))) (summable_row E)
    (fun n => by
      have h1 : Tendsto (fun ε : ℝ => ((n:ℝ)+1) * |ε|) (𝓝 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => ((n:ℝ)+1) * |ε|) (𝓝 0) (𝓝 (((n:ℝ)+1) * |(0:ℝ)|)) :=
          (continuous_const.mul continuous_abs).tendsto 0
        rwa [abs_zero, mul_zero] at this
      exact squeeze_zero (fun ε => modq_nonneg hE (abs_nonneg ε) n) (fun ε => min_le_left _ _) h1)
    (Eventually.of_forall fun ε n => by
      rw [Real.norm_of_nonneg (modq_nonneg hE (abs_nonneg ε) n)]
      exact min_le_right _ _)
  simpa using h

theorem q_field {N : ℝ} (hN : ∀ n x, M.a (n+1) x ≤ N) (w z b : ℝ) (n : ℕ) (x : X) :
    |M.q z b (n+1) x - M.q w b (n+1) x| ≤
      modq (Real.exp (4 * π * |b| * M.g * N)) |(|z| - |w|)| n := by
  refine le_min ((fill_sub_le _ _).trans (M.abs_l_field w z b n x)) ?_
  have key : ∀ y, 1 - M.q y b (n+1) x ≤ Real.exp (4 * π * |b| * M.g * N) / ((n+1) * (n+3)) := fun y => by
    refine (M.one_sub_q_le hN y b n x).trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact (le_lref y n).2
  have h1 := key z
  have h2 := key w
  have h3 := M.q_lt_one z b (n+1) x
  have h4 := M.q_lt_one w b (n+1) x
  rw [abs_le]
  constructor <;> linarith

/-- The densities depend continuously on the field, uniformly in the rapidity. -/
theorem T_field {N : ℝ} (hN : ∀ n x, M.a (n+1) x ≤ N) (w z b : ℝ) (n : ℕ) (x : X) :
    |M.T z b (n+1) x - M.T w b (n+1) x| ≤ 2 * (n+1) * (N *
      ∑' i, modq (Real.exp (4 * π * |b| * M.g * N)) |(|z| - |w|)| i) := by
  have hN0 : 0 ≤ N := (M.a_pos 0 x).le.trans (hN 0 x)
  obtain ⟨r, hr⟩ : ∃ r, r = modq (Real.exp (4 * π * |b| * M.g * N)) |(|z| - |w|)| := ⟨_, rfl⟩
  have hr0 : ∀ i, 0 ≤ r i := hr ▸ modq_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hrs : Summable r := hr ▸ summable_modq (Real.exp_pos _).le (abs_nonneg _)
  have hq : ∀ i x, |M.q z b (i+1) x - M.q w b (i+1) x| ≤ r i := fun i x => hr ▸ M.q_field hN w z b i x
  have hTN : ∀ y i x, M.T y b (i+1) x ≤ N := fun y i x => (M.T_le y b i x).trans (hN i x)
  -- |H - H'| ≤ |T - T'| + N r
  have hH : ∀ i x, |M.H z b (i+1) x - M.H w b (i+1) x| ≤
      |M.T z b (i+1) x - M.T w b (i+1) x| + N * r i := fun i x => by
    have e : M.H z b (i+1) x - M.H w b (i+1) x = M.q w b (i+1) x * (M.T z b (i+1) x - M.T w b (i+1) x) +
        (M.q z b (i+1) x - M.q w b (i+1) x) * M.T z b (i+1) x := by unfold H; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (M.q_pos w b (i+1) x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (M.q_lt_one w b (i+1) x).le
    · rw [abs_mul, abs_of_pos (M.T_pos z b i x), mul_comm N]
      exact mul_le_mul (hq i x) (hTN z i x) (M.T_pos z b i x).le (hr0 i)
  set v : ℕ → X → ℝ := fun k x => |M.T z b k x - M.T w b k x| with hv
  have hvb : ∀ k, BM (v k) := fun k => ((M.T_bm z b k).sub (M.T_bm w b k)).norm
  have hv0 : ∀ k x, 0 ≤ v k x := fun k x => abs_nonneg _
  have hcv : ∀ i x, |M.S.cv (M.H z b (i+1)) x - M.S.cv (M.H w b (i+1)) x| ≤
      M.S.cv (fun y => max (v (i+1) y) 0) x + N * r i / 2 := fun i x => by
    rw [← M.S.cv_sub (M.H_bm z b _) (M.H_bm w b _), ← M.S.cv_const (N * r i) x,
      ← M.S.cv_add (hvb (i+1)).max_zero (BM.const _)]
    refine abs_integral_le_integral_abs.trans ?_
    refine M.S.cv_mono ((M.H_bm z b _).sub (M.H_bm w b _)).norm ((hvb (i+1)).max_zero.add (BM.const _))
      (fun y => ?_) x
    exact (hH i y).trans (add_le_add (le_max_left _ _) le_rfl)
  have hs1 : Summable fun i : ℕ => r (i+1) := (_root_.summable_nat_add_iff 1).2 hrs
  set R : ℕ → ℝ := fun i => N * ((if i = 0 then 0 else r (i-1)) + r (i+1)) / 2 with hR
  have hsh : HasSum (fun i : ℕ => if i = 0 then 0 else r (i-1)) (∑' i, r i) := by
    have h1 : HasSum (fun i : ℕ => (fun i : ℕ => if i = 0 then 0 else r (i-1)) (i+1)) (∑' i, r i) := by
      simpa using hrs.hasSum
    have h2 := (hasSum_nat_add_iff (f := fun i : ℕ => if i = 0 then 0 else r (i-1)) 1).1 h1
    simpa using h2
  have hRs : HasSum R (N * ((∑' i, r i) + ∑' i, r (i+1)) / 2) :=
    ((hsh.add hs1.hasSum).mul_left N).div_const 2
  have hR0 : ∀ i, 0 ≤ R i := fun i => by
    have h1 : 0 ≤ (if i = 0 then 0 else r (i-1)) := by split_ifs <;> [exact le_rfl; exact hr0 _]
    have := hr0 (i+1)
    simp only [hR]; positivity
  have h := M.compare_source (v := v) (fun i => hvb (i+1)) (C := 2 * N) (fun i x => by
      rw [abs_le]
      have h1 := M.T_pos z b i x
      have h2 := M.T_pos w b i x
      have h3 := hTN z i x
      have h4 := hTN w i x
      constructor <;> linarith) hR0 hRs.summable
    (fun x => by
      change |M.T z b 1 x - M.T w b 1 x| ≤ _
      rw [M.T_first, M.T_first, add_sub_add_left_eq_sub]
      refine (hcv 1 x).trans (le_of_eq ?_)
      simp [hR])
    (fun k x => by
      change |M.T z b (k+2) x - M.T w b (k+2) x| ≤ _
      rw [M.T_step, M.T_step, add_sub_add_comm]
      have e1 := hcv k x
      have e2 := hcv (k+2) x
      have e3 : R (k+1) = N * r k / 2 + N * r (k+2) / 2 := by simp [hR]; ring
      rw [e3]
      refine (abs_add_le _ _).trans ?_
      linarith) n x
  refine h.trans ?_
  rw [hRs.tsum_eq, ← hr]
  have h5 : ∑' i, r (i+1) ≤ ∑' i, r i := by
    rw [hrs.tsum_eq_zero_add]; exact le_add_of_nonneg_left (hr0 0)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h5 hN0]

/-! ### ν as a function of the field -/

theorem tendsto_field_abs (w : ℝ) : Tendsto (fun z : ℝ => |z| - |w|) (𝓝 w) (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => |z| - |w|) (𝓝 w) (𝓝 (|w| - |w|)) :=
    (continuous_abs.sub continuous_const).tendsto w
  rwa [sub_self] at h

theorem tendsto_T_field (w b : ℝ) (n : ℕ) (x : X) :
    Tendsto (fun z => M.T z b (n+1) x) (𝓝 w) (𝓝 (M.T w b (n+1) x)) := by
  obtain ⟨N, hN⟩ := M.a_bdd
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := ((tendsto_modq (E := Real.exp (4 * π * |b| * M.g * N)) (Real.exp_pos _).le).comp
    (tendsto_field_abs w)).const_mul N |>.const_mul (2 * ((n:ℝ)+1))
  rw [mul_zero, mul_zero] at h1
  exact squeeze_zero (fun _ => norm_nonneg _) (fun z => M.T_field hN w z b n x) h1

theorem tendsto_l_field (w b : ℝ) (n : ℕ) (x : X) :
    Tendsto (fun z => M.l z b (n+1) x) (𝓝 w) (𝓝 (M.l w b (n+1) x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (tendsto_field_abs w).abs.const_mul ((n:ℝ)+1)
  rw [abs_zero, mul_zero] at h1
  exact squeeze_zero (fun _ => norm_nonneg _) (fun z => M.abs_l_field w z b n x) h1

theorem tendsto_H_field (w b : ℝ) (n : ℕ) (x : X) :
    Tendsto (fun z => M.H z b (n+1) x) (𝓝 w) (𝓝 (M.H w b (n+1) x)) :=
  ((continuous_fill.tendsto _).comp (M.tendsto_l_field w b n x)).mul (M.tendsto_T_field w b n x)

/-- The mass of ρ_{n+1}. -/
def mρ (z b : ℝ) (n : ℕ) : ℝ := ∫ x, (M.T z b (n+1) x - M.H z b (n+1) x) ∂μ

theorem tendsto_mρ (w b : ℝ) (n : ℕ) :
    Tendsto (fun z => M.mρ z b n) (𝓝 w) (𝓝 (M.mρ w b n)) := by
  refine tendsto_integral_filter_of_dominated_convergence (M.a (n+1))
    (Eventually.of_forall fun z => ((M.T_bm z b _).sub (M.H_bm z b _)).meas.aestronglyMeasurable)
    (Eventually.of_forall fun z => Eventually.of_forall fun x => ?_) (M.a_int n)
    (Eventually.of_forall fun x => (M.tendsto_T_field w b n x).sub (M.tendsto_H_field w b n x))
  rw [Real.norm_of_nonneg (sub_nonneg.2 (M.H_lt z b n x).le)]
  linarith [M.T_le z b n x, M.H_pos z b n x]

theorem mρ_nonneg (z b : ℝ) (n : ℕ) : 0 ≤ M.mρ z b n :=
  integral_nonneg fun x => sub_nonneg.2 (M.H_lt z b n x).le

/-- ∫ρ_j ≤ E e^{-j|z|}. -/
theorem mρ_le {N : ℝ} (hN : ∀ n x, M.a (n+1) x ≤ N) (z b : ℝ) (n : ℕ) :
    M.mρ z b n ≤ Real.exp (4 * π * |b| * M.g * N) * Real.exp (-((n+1) * |z|)) := by
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (4 * π * |b| * M.g * N) * Real.exp (-((n+1) * |z|)) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have h1 : ∀ x, M.T z b (n+1) x - M.H z b (n+1) x ≤ E * M.a (n+1) x := fun x => by
    have e : M.T z b (n+1) x - M.H z b (n+1) x = (1 - M.q z b (n+1) x) * M.T z b (n+1) x := by
      unfold H; ring
    rw [e]
    refine mul_le_mul ?_ (M.T_le z b n x) (M.T_pos z b n x).le hE0.le
    rw [hE]
    exact (M.one_sub_q_le hN z b n x).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg (le_lref z n).1)) (Real.exp_pos _).le)
  have h2 : Integrable (fun x => M.T z b (n+1) x - M.H z b (n+1) x) μ :=
    ((M.equilibrium_comp z b).T_int n).sub ((M.equilibrium_comp z b).int n)
  rw [← hE]
  calc M.mρ z b n ≤ ∫ x, E * M.a (n+1) x ∂μ := integral_mono h2 ((M.a_int n).const_mul E) h1
    _ = E := by rw [integral_const_mul, M.a_mass, mul_one]

theorem nu_hasSum (z b : ℝ) : HasSum (fun n : ℕ => ((n:ℝ)+1) * M.mρ z b n) (M.nu z b) := by
  obtain ⟨c, _, _, hc⟩ := (M.equilibrium_comp z b).exists_limit
  have h := (M.equilibrium_comp z b).hasSum_mass hc
  exact h.summable.hasSum

theorem nu_le_half (z b : ℝ) : M.nu z b ≤ 1/2 := by
  obtain ⟨c, h0, _, hc⟩ := (M.equilibrium_comp z b).exists_limit
  rw [nu, dens_eq (M.equilibrium_comp z b) hc]
  linarith

theorem summable_row_exp {κ : ℝ} (hκ : 0 < κ) (E : ℝ) :
    Summable fun n : ℕ => ((n:ℝ)+1) * (E * Real.exp (-((n+1) * κ))) := by
  have h1 : Summable fun n : ℕ => (n:ℝ)^1 * Real.exp (-κ) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_lt_one_iff.2 (by linarith))
  have h2 := ((_root_.summable_nat_add_iff 1).2 h1).mul_left E
  refine h2.congr fun n => ?_
  rw [← Real.exp_nat_mul, pow_one]
  push_cast
  rw [show ((n:ℝ)+1) * -κ = -((n+1) * κ) by ring]
  ring

/-- ν(b, ·) is continuous on ℝ. -/
theorem continuous_nu (b : ℝ) : Continuous fun z => M.nu z b := by
  obtain ⟨N, hN⟩ := M.a_bdd
  rw [continuous_iff_continuousAt]
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · -- at zero field ν takes its maximal value 1/2, and ν is lower semicontinuous
    change Tendsto _ _ (𝓝 (M.nu 0 b))
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨s, hs⟩ := ((M.nu_hasSum 0 b).eventually (lt_mem_nhds ha)).exists
      have h1 : Tendsto (fun z => ∑ n ∈ s, ((n:ℝ)+1) * M.mρ z b n) (𝓝 0)
          (𝓝 (∑ n ∈ s, ((n:ℝ)+1) * M.mρ 0 b n)) :=
        tendsto_finsetSum _ fun n _ => (M.tendsto_mρ 0 b n).const_mul _
      filter_upwards [h1.eventually (lt_mem_nhds hs)] with z hz
      refine hz.trans_le ?_
      exact sum_le_hasSum s (fun n _ => mul_nonneg (by positivity) (M.mρ_nonneg z b n)) (M.nu_hasSum z b)
    · rw [M.nu_zero] at ha
      exact Eventually.of_forall fun z => (M.nu_le_half z b).trans_lt ha
  · have hκ : 0 < |w| / 2 := half_pos (abs_pos.2 hw)
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 w)
      (f := fun z => fun n : ℕ => ((n:ℝ)+1) * M.mρ z b n) (g := fun n : ℕ => ((n:ℝ)+1) * M.mρ w b n)
      (bound := fun n : ℕ => ((n:ℝ)+1) * (Real.exp (4 * π * |b| * M.g * N) * Real.exp (-((n+1) * (|w|/2)))))
      (summable_row_exp hκ _) (fun n => (M.tendsto_mρ w b n).const_mul _) (by
        have h1 : ∀ᶠ z in 𝓝 w, |w| / 2 < |z| :=
          (continuous_abs.tendsto w).eventually (lt_mem_nhds (half_lt_self (abs_pos.2 hw)))
        filter_upwards [h1] with z hz n
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (M.mρ_nonneg z b n))]
        refine mul_le_mul_of_nonneg_left ((M.mρ_le hN z b n).trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hz.le (by positivity))
    exact h

/-- ν(b,z) → 0 as z → -∞. -/
theorem tendsto_nu_atBot (b : ℝ) : Tendsto (fun z => M.nu z b) atBot (𝓝 0) := by
  obtain ⟨N, hN⟩ := M.a_bdd
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := (atBot : Filter ℝ))
    (f := fun z => fun n : ℕ => ((n:ℝ)+1) * M.mρ z b n) (g := fun _ : ℕ => (0:ℝ))
    (bound := fun n : ℕ => ((n:ℝ)+1) * (Real.exp (4 * π * |b| * M.g * N) * Real.exp (-((n+1) * 1))))
    (summable_row_exp one_pos _) (fun n => by
      have h1 : Tendsto (fun z : ℝ => ((n:ℝ)+1) * (Real.exp (4 * π * |b| * M.g * N) *
          Real.exp (-((n+1) * |z|)))) atBot (𝓝 (((n:ℝ)+1) * (Real.exp (4 * π * |b| * M.g * N) * 0))) := by
        refine ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul _).const_mul _
        exact tendsto_abs_atBot_atTop.const_mul_atTop (by positivity)
      rw [mul_zero, mul_zero] at h1
      exact squeeze_zero (fun z => mul_nonneg (by positivity) (M.mρ_nonneg z b n))
        (fun z => mul_le_mul_of_nonneg_left (M.mρ_le hN z b n) (by positivity)) h1) (by
      filter_upwards [eventually_le_atBot (-1)] with z hz n
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (M.mρ_nonneg z b n))]
      refine mul_le_mul_of_nonneg_left ((M.mρ_le hN z b n).trans ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_of_nonpos (by linarith)]; linarith)
  rw [tsum_zero] at h
  exact h

/-! ### The derivative in the field -/

/-- P(b,z') ≥ P(b,z) + (z' - z)(ν(b,z) - 1/2) for z' ≤ 0, z ≤ 0. -/
theorem P_subgradient (hM : M.Tails) {z z' : ℝ} (hz : z ≤ 0) (hz' : z' ≤ 0) (b : ℝ) :
    M.P z b + (M.nu z b - 1/2) * (z' - z) ≤ M.P z' b := by
  have h1 := variational_le (M.equilibrium_comp z b) hM hz' b
  have h2 := M.P_eq hM hz b
  change entropy μ (M.H z b) (M.T z b) - b * M.en z b + z' * (M.nu z b - 1/2) ≤ _ at h1
  linarith

/-- P_z = ν - 1/2 at every z ≤ 0. -/
theorem hasDerivAt_P_field (hM : M.Tails) {z : ℝ} (hz : z ≤ 0) (b : ℝ) :
    HasDerivAt (fun z => M.P z b) (M.nu z b - 1/2) z := by
  rcases hz.lt_or_eq with h0 | rfl
  · refine hasDerivAt_of_subgradient (g := fun z => M.nu z b - 1/2) ?_
      ((M.continuous_nu b).continuousAt.sub continuousAt_const)
    filter_upwards [gt_mem_nhds h0] with x hx
    exact ⟨M.P_subgradient hM hz hx.le b, M.P_subgradient hM hx.le hz b⟩
  · rw [M.nu_zero, sub_self]
    refine hasDerivAt_zero_of_even (g := fun z => M.nu z b - 1/2) (fun x => M.P_neg_field x b)
      (fun x hx => ⟨?_, M.P_subgradient hM hx le_rfl b⟩) ?_
    · have := M.P_subgradient hM le_rfl hx b
      rw [M.nu_zero] at this
      linarith
    · have h1 : Tendsto (fun x : ℝ => M.nu (-|x|) b - 1/2) (𝓝 0) (𝓝 (M.nu (-|0|) b - 1/2)) :=
        (((M.continuous_nu b).comp continuous_abs.neg).sub continuous_const).tendsto 0
      rw [abs_zero, neg_zero, M.nu_zero, sub_self] at h1
      exact h1

/-- ν(b, ·) is strictly increasing on z ≤ 0. -/
theorem strictMonoOn_nu (hM : M.Tails) (b : ℝ) : StrictMonoOn (fun z => M.nu z b) (Iic 0) := by
  intro z₁ hz₁ z₂ hz₂ h12
  have hz₁' : z₁ ≤ 0 := hz₁
  have hz₂' : z₂ ≤ 0 := hz₂
  by_contra hne
  have h3 : M.nu z₂ b ≤ M.nu z₁ b := not_lt.1 hne
  have h1 := M.P_subgradient hM hz₁' hz₂' b
  have h2 := M.P_subgradient hM hz₂' hz₁' b
  have h6 := M.P_eq hM hz₁' b
  -- the equilibrium at z₁ is also the maximizer at z₂
  have h7 : entropy μ (M.H z₁ b) (M.T z₁ b) - b * M.energy (M.H z₁ b) (M.T z₁ b) +
      z₂ * (dens μ (M.H z₁ b) (M.T z₁ b) - 1/2) = M.P z₂ b := by
    refine le_antisymm (variational_le (M.equilibrium_comp z₁ b) hM hz₂' b) ?_
    change M.P z₂ b ≤ entropy μ (M.H z₁ b) (M.T z₁ b) - b * M.en z₁ b + z₂ * (M.nu z₁ b - 1/2)
    nlinarith [mul_nonneg (sub_nonneg.2 h12.le) (sub_nonneg.2 h3)]
  have h8 := (variational_eq_iff (M.equilibrium_comp z₁ b) hM hz₂' b).1 h7
  have h9 := M.comp_T_eq (M.equilibrium_comp z₁ b) h8
  -- hence the potentials agree somewhere in every row
  obtain ⟨N, hN⟩ := M.a_bdd
  have hg := M.g_pos
  have hE : ∀ z n x, |M.l z b (n+1) x - lref z (n+1)| ≤ 4 * π * |b| * M.g * N := fun z n x =>
    (M.abs_l_sub_le z b n x).trans (mul_le_mul_of_nonneg_left (hN n x) (by positivity))
  have hmu : μ ≠ 0 := fun h => by
    have h0 : ∀ f : X → ℝ, ∫ x, f x ∂μ = 0 := fun f => by rw [h, integral_zero_measure]
    have := M.a_mass 0
    rw [h0] at this
    exact zero_ne_one this
  haveI : NeZero μ := ⟨hmu⟩
  have h10 : ∀ n : ℕ, lref z₁ (n+1) - lref z₂ (n+1) ≤ 2 * (4 * π * |b| * M.g * N) := fun n => by
    obtain ⟨x, hx⟩ := (h8 n).exists
    have e1 : M.q z₁ b (n+1) x * M.T z₁ b (n+1) x = M.q z₂ b (n+1) x * M.T z₂ b (n+1) x := hx
    rw [h9 n x] at e1
    have e2 : fill (M.l z₁ b (n+1) x) = fill (M.l z₂ b (n+1) x) :=
      mul_right_cancel₀ (M.T_pos z₂ b n x).ne' e1
    have e3 := fill_mono.injective e2
    have e4 := (abs_le.1 (hE z₁ n x)).1
    have e5 := (abs_le.1 (hE z₂ n x)).2
    rw [e3] at e4
    linarith
  -- but l⁰_j(z₁) - l⁰_j(z₂) is unbounded
  obtain ⟨ε, hε⟩ : ∃ ε, ε = z₂ - z₁ := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ sub_pos.2 h12
  have h11 : ∀ n : ℕ, (n+1) * ε - 2 * Real.log ((n:ℝ)+3) ≤ 2 * (4 * π * |b| * M.g * N) := fun n => by
    have e1 := (le_lref z₁ n).1
    have e2 := (lref_field (w := 0) (z := z₂) (by simp) n).2
    have e3 : lref 0 (n+1) ≤ 2 * Real.log ((n:ℝ)+3) := by
      unfold lref
      rw [chi_zero_field, chi_zero_field]
      have e4 : ((n+1 : ℕ):ℝ) * ((n+1+2 : ℕ):ℝ) ≤ ((n:ℝ)+3)^2 := by
        push_cast; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      refine (Real.log_le_log (by positivity) e4).trans (le_of_eq ?_)
      rw [Real.log_pow]; norm_num
    rw [abs_zero, sub_zero, abs_of_nonpos hz₂'] at e2
    rw [abs_of_nonpos hz₁'] at e1
    have e5 := h10 n
    have e6 : ((n:ℝ)+1) * ε = (n+1) * -z₁ - (n+1) * -z₂ := by rw [hε]; ring
    linarith
  have h12' : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ ε / 4 * ‖x‖ :=
    (Asymptotics.isLittleO_iff.1 Real.isLittleO_log_id_atTop) (by positivity)
  have h13 : Tendsto (fun n : ℕ => (n:ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h14 : ∀ᶠ n : ℕ in atTop, (2 * (4 * π * |b| * M.g * N) + ε) * (2 / ε) < n :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨n, h15, h16⟩ := ((h13.eventually h12').and h14).exists
  have h17 := h11 n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)+3)] at h15
  have h18 := (le_abs_self _).trans h15
  have h19 : (2 * (4 * π * |b| * M.g * N) + ε) < n * (ε / 2) := by
    have := mul_lt_mul_of_pos_right h16 (half_pos hε0)
    have e : (2 * (4 * π * |b| * M.g * N) + ε) * (2 / ε) * (ε / 2) = 2 * (4 * π * |b| * M.g * N) + ε := by
      field_simp
    rw [e] at this
    exact this
  nlinarith

/-- For 0 < ν₀ ≤ 1/2 there is exactly one z ≤ 0 with ν(b,z) = ν₀. -/
theorem exists_unique_nu (hM : M.Tails) (b : ℝ) {ν₀ : ℝ} (h0 : 0 < ν₀) (h1 : ν₀ ≤ 1/2) :
    ∃! z, z ≤ 0 ∧ M.nu z b = ν₀ := by
  obtain ⟨z₁, h2, h3⟩ := (((M.tendsto_nu_atBot b).eventually (gt_mem_nhds h0)).and
    (eventually_le_atBot 0)).exists
  have h4 : ν₀ ∈ Icc (M.nu z₁ b) (M.nu 0 b) := ⟨h2.le, by rw [M.nu_zero]; exact h1⟩
  obtain ⟨z, h5, h6⟩ := intermediate_value_Icc h3 (M.continuous_nu b).continuousOn h4
  exact ⟨z, ⟨h5.2, h6⟩, fun z' hz' =>
    (M.strictMonoOn_nu hM b).injOn hz'.1 h5.2 (hz'.2.trans h6.symm)⟩

end Model

/-! ### The statement for the actual kernels -/

/-- The dependence on the field for Δ ≥ 1, for a family (l,T) of solutions of (4.2)–(4.4). -/
structure FieldStatement (μ : Measure X) (s : X → ℝ) (a : ℕ → X → ℝ) (g : ℝ)
    (l T : ℝ → ℝ → ℕ → X → ℝ) : Prop where
  /-- the potentials are Lipschitz in the field, uniformly in x and b -/
  lipschitz : ∀ w z, |w| ≤ |z| → ∀ b j, 1 ≤ j → ∀ x,
    0 ≤ l z b j x - l w b j x ∧ l z b j x - l w b j x ≤ j * (|z| - |w|)
  /-- ν is continuous in the field -/
  continuous : ∀ b, Continuous fun z => densityTBA μ (holes (l z b) (T z b)) (T z b)
  /-- P_z = ν - 1/2 at every z ≤ 0 -/
  deriv_z : ∀ z ≤ 0, ∀ b, HasDerivAt (fun z => pressureTBA μ s a g b (l z b))
    (densityTBA μ (holes (l z b) (T z b)) (T z b) - 1/2) z
  /-- the pressure in terms of the entropy, the energy and ν, as in (1.7) -/
  pressure : ∀ z ≤ 0, ∀ b, pressureTBA μ s a g b (l z b) =
    entropyYY μ (holes (l z b) (T z b)) (T z b) - b * energyTBA μ a g (holes (l z b) (T z b)) (T z b) +
      z * (densityTBA μ (holes (l z b) (T z b)) (T z b) - 1/2)
  /-- for every 0 < ν ≤ 1/2 there is a unique z ≤ 0 with P_z(b,z) = ν - 1/2 -/
  field : ∀ b ν₀, 0 < ν₀ → ν₀ ≤ 1/2 →
    ∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressureTBA μ s a g b (l z b)) (ν₀ - 1/2) z
  /-- it is the field at which the equilibrium has density ν₀ -/
  density : ∀ b ν₀, 0 < ν₀ → ν₀ ≤ 1/2 →
    ∃! z, z ≤ 0 ∧ densityTBA μ (holes (l z b) (T z b)) (T z b) = ν₀

namespace Model
variable (M : Model X μ)

theorem field_statement (hM : M.Tails) {l T : ℝ → ℝ → ℕ → X → ℝ}
    (hl : ∀ z b, NonlinearTBA μ M.S.s M.g b z (l z b))
    (hT : ∀ z b, LinearTBA μ M.S.s (fun j x => fill (l z b j x)) (T z b)) :
    FieldStatement μ M.S.s M.a M.g l T := by
  have hV := M.variational hM hl hT
  have el : ∀ z b n x, l z b (n+1) x = M.l z b (n+1) x := fun z b n x =>
    (M.solution_eq (hl z b) (hT z b) (by omega) x).1
  have eT : ∀ z b n x, T z b (n+1) x = M.T z b (n+1) x := fun z b n x =>
    (M.solution_eq (hl z b) (hT z b) (by omega) x).2
  have eH : ∀ z b n x, holes (l z b) (T z b) (n+1) x = M.H z b (n+1) x := fun z b n x => by
    rw [holes, el, eT]; rfl
  have eP : ∀ z b, pressureTBA μ M.S.s M.a M.g b (l z b) = M.P z b := fun z b => by
    unfold pressureTBA conv
    rw [← M.S.cv_eq_convolution, ← M.S.cv_eq_convolution, P, eStar]
    congr 2
    ext x
    rw [show l z b 1 x = M.l z b 1 x from el z b 0 x]
    rfl
  have eQ : ∀ z b n, holes (l z b) (T z b) (n+1) =ᵐ[μ] M.H z b (n+1) ∧
      T z b (n+1) =ᵐ[μ] M.T z b (n+1) := fun z b n =>
    ⟨Eventually.of_forall (eH z b n), Eventually.of_forall (eT z b n)⟩
  have eν : ∀ z b, densityTBA μ (holes (l z b) (T z b)) (T z b) = M.nu z b := fun z b =>
    (M.functionals_congr (eQ z b)).2.2
  have hd : ∀ z ≤ 0, ∀ b, HasDerivAt (fun z => pressureTBA μ M.S.s M.a M.g b (l z b)) (M.nu z b - 1/2) z :=
    fun z hz b => (M.hasDerivAt_P_field hM hz b).congr_of_eventuallyEq
      (Eventually.of_forall fun z => eP z b)
  refine ⟨fun w z h b j hj x => ?_, fun b => ?_, fun z hz b => ?_, fun z hz b => ?_,
    fun b ν₀ h0 h1 => ?_, fun b ν₀ h0 h1 => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [el, el]
    push_cast
    exact M.l_field h b n x
  · simp only [eν]; exact M.continuous_nu b
  · rw [eν]; exact hd z hz b
  · exact ((hV.eq_iff z hz b _ _ (hV.admissible z b)).2 fun j _ => ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩).symm
  · obtain ⟨z, ⟨h2, h3⟩, h4⟩ := M.exists_unique_nu hM b h0 h1
    refine ⟨z, ⟨h2, h3 ▸ hd z h2 b⟩, fun z' hz' => h4 z' ⟨hz'.1, ?_⟩⟩
    have := (hd z' hz'.1 b).unique hz'.2
    linarith
  · simp only [eν]; exact M.exists_unique_nu hM b h0 h1

end Model

/-- Δ = 1: the kernels s(x) = 1/(4 cosh(πx/2)), a_j(x) = j/[π(x²+j²)] and g = 1. -/
theorem field_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => fill (l z b j x)) (T z b)) :
    FieldStatement volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 l T := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT ⊢
  exact lineModel.field_statement lineTails hl hT

/-- Δ > 1: the periodized kernel s, a_j = sinh(jt)/[2π(cosh jt - cos x)] and g = sinh t, t = arcosh Δ. -/
theorem field_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z
      (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b)) :
    FieldStatement volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) l T :=
  (circleModel Δ hΔ).field_statement (circleTails hΔ) hl hT

#print axioms Model.compare_source
#print axioms Model.l_field
#print axioms Model.hasDerivAt_P_field
#print axioms field_isotropic
#print axioms field_easyAxis
end XXZ.AnnalsGibbs.TBA
end
