import AnnalsGibbs.ClaudeTBAStrM

/-!
End of Section 5.2: from E_n = 0 for all n ≥ 1 to the string measure (1.6).
The transforms of V(nt+y) - V(nt-y) and of I_{n+1} = π K_y * (a_n - H_n) agree.  For the string measure the
same difference is computed from s * B_ij + δ_ij s = C_ij and the density equation (7.5).  A conjugation
invariant finite measure is determined by these differences.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- Almost everywhere on the product, with the second variable first. -/
theorem ae_iter {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {P : X × Y → Prop}
    (h : ∀ᵐ p ∂(μ.prod ν), P p) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) := by
  have h1 := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h1

/-- The densities in (1.6): ρ_j ≥ 0 and H_j integrable, Σ_j j ∫ρ_j < ∞, and (7.5) with
T_i = ρ_i + H_i, a_i = T_i + Σ_j B_ij * ρ_j, with absolute convergence in L¹. -/
structure Densities (M : Model X μ) (H ρ : ℕ → X → ℝ) : Prop where
  intρ : ∀ j, 1 ≤ j → Integrable (ρ j) μ
  intH : ∀ j, 1 ≤ j → Integrable (H j) μ
  nonneg : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, 0 ≤ ρ j x
  summ : Summable fun j : ℕ => (j:ℝ) * ∫ x, ρ j x ∂μ
  abs : ∀ i, 1 ≤ i → Summable fun j => ∫ x, |conv μ (Bk M i (j+1)) (ρ (j+1)) x| ∂μ
  eq : ∀ i, 1 ≤ i → ∀ᵐ x ∂μ, HasSum (fun j => conv μ (Bk M i (j+1)) (ρ (j+1)) x)
    (M.a i x - (ρ i x + H i x))

variable {M : Model X μ} {H ρ : ℕ → X → ℝ}

theorem Densities.tr_sum (D : Densities M H ρ) (Γ : Chars X μ) (n : ℕ) (k : Γ.ι) :
    HasSum (fun j => Γ.tr (Bk M (n+1) (j+1)) k * Γ.tr (ρ (j+1)) k)
      (Γ.tr (M.a (n+1)) k - (Γ.tr (ρ (n+1)) k + Γ.tr (H (n+1)) k)) := by
  have hn : 1 ≤ n + 1 := by omega
  have ic : ∀ j, Integrable (conv μ (Bk M (n+1) (j+1)) (ρ (j+1))) μ := fun j =>
    conv_int (ker_Bk M _ _) (D.intρ (j+1) (by omega))
  have h1 := hasSum_integral_of_summable_integral_norm
    (F := fun j x => Γ.c k x * ((conv μ (Bk M (n+1) (j+1)) (ρ (j+1)) x : ℝ) : ℂ)) (μ := μ)
    (fun j => Γ.int (ic j) k) ((D.abs (n+1) hn).congr fun j => by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change |_| = ‖_‖
      rw [norm_mul, Γ.norm, one_mul, Complex.norm_real, Real.norm_eq_abs])
  have e1 : ∀ j, ∫ x, Γ.c k x * ((conv μ (Bk M (n+1) (j+1)) (ρ (j+1)) x : ℝ) : ℂ) ∂μ =
      Γ.tr (Bk M (n+1) (j+1)) k * Γ.tr (ρ (j+1)) k := fun j =>
    Γ.tr_conv (ker_Bk M _ _).int (D.intρ (j+1) (by omega)) k
  have e2 : ∫ x, ∑' j, Γ.c k x * ((conv μ (Bk M (n+1) (j+1)) (ρ (j+1)) x : ℝ) : ℂ) ∂μ =
      Γ.tr (M.a (n+1)) k - (Γ.tr (ρ (n+1)) k + Γ.tr (H (n+1)) k) := by
    have hi : Integrable (fun x => ρ (n+1) x + H (n+1) x) μ := (D.intρ (n+1) hn).add (D.intH (n+1) hn)
    rw [← Γ.tr_add (D.intρ (n+1) hn) (D.intH (n+1) hn), ← Γ.tr_sub (M.a_int n) hi]
    refine integral_congr_ae ?_
    filter_upwards [D.eq (n+1) hn] with x hx
    exact ((Complex.hasSum_ofReal.2 hx).mul_left (Γ.c k x)).tsum_eq
  rw [e2] at h1
  simp only [e1] at h1
  exact h1

theorem tr_Ck (Γ : Chars X μ) (i j : ℕ) (k : Γ.ι) :
    Γ.tr (Ck M i j) k = ∑ l ∈ Finset.range (min i j), Γ.tr (M.a (gap i j + 2*l + 1)) k := by
  unfold Chars.tr
  rw [← integral_finsetSum _ fun l _ => Γ.int (M.a_int (gap i j + 2*l)) k]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change Γ.c k x * ((Ck M i j x : ℝ) : ℂ) = _
  unfold Ck
  rw [Complex.ofReal_sum, Finset.mul_sum]

variable {Γ : Chars X μ} {h : Heights M Γ}

namespace Heights

/-- s * B_ij + δ_ij s = C_ij after the transform. -/
theorem tr_Ck_eq (h : Heights M Γ) (i j : ℕ) (k : Γ.ι) :
    Γ.tr (Ck M i (j+1)) k * ((2 * Real.cosh (h.t * Γ.τ k) : ℝ) : ℂ) =
      Γ.tr (Bk M i (j+1)) k + if i = j + 1 then 1 else 0 := by
  have hs := (ker_s M)
  have hB := (ker_Bk M i (j+1))
  have h0 : ((2 * Real.cosh (h.t * Γ.τ k) : ℝ) : ℂ) ≠ 0 := by
    have : 2 * Real.cosh (h.t * Γ.τ k) ≠ 0 := by have := Real.cosh_pos (h.t * Γ.τ k); positivity
    exact_mod_cast this
  have hS : Γ.tr M.S.s k * ((2 * Real.cosh (h.t * Γ.τ k) : ℝ) : ℂ) = 1 := by
    rw [h.s_tr, ← Complex.ofReal_mul, one_div, inv_mul_cancel₀ (by exact_mod_cast h0)]
    exact Complex.ofReal_one
  have e : Ck M i (j+1) = fun x => conv μ M.S.s (Bk M i (j+1)) x + (if i = j + 1 then (1:ℝ) else 0) * M.S.s x := by
    funext x
    rw [← s_Bk M (by omega : 1 ≤ j + 1) x]
    split_ifs <;> simp
  rw [e, Γ.tr_add (Axis.conv_int hs hB.int) (hs.int.const_mul _), Γ.tr_smul, Γ.tr_conv hs.int hB.int, add_mul,
    mul_right_comm, hS, one_mul, mul_assoc, hS, mul_one]
  split_ifs <;> simp

/-- The string of length j+1 in the difference of Λ_k at (n+1)t+y and (n+1)t-y. -/
theorem string_term (J : h.Joint) {y : ℝ} (hy : |y| < h.t) (k : Γ.ι) (n j : ℕ) :
    ((∑ r ∈ Finset.Icc 1 (j+1),
      (Fr (Γ.τ k) |(((n+1 : ℕ):ℝ) * h.t + y) - (2*(r:ℝ) - ((j+1 : ℕ):ℝ) - 1) * h.t| -
        Fr (Γ.τ k) |(((n+1 : ℕ):ℝ) * h.t - y) - (2*(r:ℝ) - ((j+1 : ℕ):ℝ) - 1) * h.t|) : ℝ) : ℂ) =
      (Γ.tr (Bk M (n+1) (j+1)) k + if n + 1 = j + 1 then 1 else 0) * Γ.tr (h.Ki y) k := by
  have hy' := abs_lt.1 hy
  set ψ : ℤ → ℝ := fun p => Fr (Γ.τ k) |(p:ℝ) * h.t + y| - Fr (Γ.τ k) |(p:ℝ) * h.t - y| with hψ
  have odd : ∀ p, ψ (-p) = -ψ p := by
    intro p
    simp only [hψ]
    rw [show ((-p : ℤ):ℝ) * h.t + y = -((p:ℝ) * h.t - y) by push_cast; ring,
      show ((-p : ℤ):ℝ) * h.t - y = -((p:ℝ) * h.t + y) by push_cast; ring, abs_neg, abs_neg]
    ring
  have e1 : ∑ r ∈ Finset.Icc 1 (j+1),
      (Fr (Γ.τ k) |(((n+1 : ℕ):ℝ) * h.t + y) - (2*(r:ℝ) - ((j+1 : ℕ):ℝ) - 1) * h.t| -
        Fr (Γ.τ k) |(((n+1 : ℕ):ℝ) * h.t - y) - (2*(r:ℝ) - ((j+1 : ℕ):ℝ) - 1) * h.t|) =
      ∑ r ∈ Finset.range (j+1), ψ (((n+1 : ℕ):ℤ) + ((j+1 : ℕ):ℤ) - 1 - 2*r) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by congr 1) fun r _ => ?_
    simp only [hψ]
    congr 3 <;> push_cast <;> ring
  rw [e1, odd_sum odd, ← tr_Ck_eq h, tr_Ck, Finset.sum_mul, Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hp : (0:ℝ) < ((gap (n+1) (j+1) + 2*l + 1 : ℕ):ℝ) * h.t - |y| := by
    have h1 : (1:ℝ) ≤ ((gap (n+1) (j+1) + 2*l + 1 : ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    nlinarith [h.t_pos]
  have h2 := Fr_row J hy k (gap (n+1) (j+1) + 2*l)
  rw [← h2]
  simp only [hψ]
  rw [show (((gap (n+1) (j+1) : ℤ) + 2*l + 1 : ℤ) : ℝ) = ((gap (n+1) (j+1) + 2*l + 1 : ℕ):ℝ) by push_cast; ring,
    abs_of_pos (by linarith [neg_abs_le y]), abs_of_pos (by linarith [le_abs_self y])]

/-- Λ_k((n+1)t+y) - Λ_k((n+1)t-y) for the string measure of the densities. -/
theorem strM_row (J : h.Joint) (D : Densities M H ρ) {y : ℝ} (hy : |y| < h.t) (n : ℕ) (k : Γ.ι) :
    Γ.Lam (strM μ h.t ρ) k (((n+1 : ℕ):ℝ) * h.t + y) - Γ.Lam (strM μ h.t ρ) k (((n+1 : ℕ):ℝ) * h.t - y) =
      Γ.tr (h.Ki y) k * (Γ.tr (M.a (n+1)) k - Γ.tr (H (n+1)) k) := by
  have h1 := strM_Lam (t := h.t) Γ D.intρ D.nonneg D.summ k (((n+1 : ℕ):ℝ) * h.t + y) (((n+1 : ℕ):ℝ) * h.t - y)
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  simp only [Finset.range_one, Finset.sum_singleton] at h2
  rw [show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, Complex.ofReal_zero, mul_zero, sub_zero] at h2
  simp only [string_term J hy k n] at h2
  have h3 := D.tr_sum Γ n k
  have h4 : HasSum (fun j => if j = n then Γ.tr (ρ (n+1)) k else 0) (Γ.tr (ρ (n+1)) k) := hasSum_ite_eq n _
  have h5 := (h3.add h4).mul_right (Γ.tr (h.Ki y) k)
  have e : (fun j => Γ.tr (ρ (j+1)) k * ((Γ.tr (Bk M (n+1) (j+1)) k + if n + 1 = j + 1 then 1 else 0) *
      Γ.tr (h.Ki y) k)) = fun j => (Γ.tr (Bk M (n+1) (j+1)) k * Γ.tr (ρ (j+1)) k +
        if j = n then Γ.tr (ρ (n+1)) k else 0) * Γ.tr (h.Ki y) k := by
    funext j
    by_cases hj : j = n
    · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
    · have hj' : ¬ (n + 1 = j + 1) := by omega
      rw [ite_eq_right hj, ite_eq_right hj']; ring
  rw [e] at h2
  rw [h2.unique h5]
  ring

/-- **The identification at the end of Section 5.2.**  Let m be the finite part of a conjugation
invariant measure.  If V(nt+y) - V(nt-y) = I_{n+1}(·,y) almost everywhere for every n ≥ 1, i.e. E_n = 0,
then m = Σ_j Σ_{k=1}^j (x ↦ x + iθ_{j,k})_*(ρ_j dx). -/
theorem identify [PolishSpace X] (J : h.Joint) (D : Densities M H ρ) (hH : ∀ n, BM (H (n+1)))
    {I : ℕ → X → ℝ → ℝ} (hI : h.Momentum H I) {m : Measure (X × ℝ)} [IsFiniteMeasure m]
    (hs : m.map (fun p : X × ℝ => (p.1, -p.2)) = m)
    (hE : ∀ n : ℕ, ∀ᵐ y ∂(volume.restrict (Ioo 0 h.t)), ∀ᵐ x ∂μ,
      I (n+2) x y = h.W m (((n+1 : ℕ):ℝ) * h.t + y) (((n+1 : ℕ):ℝ) * h.t - y) x) :
    m = strM μ h.t ρ := by
  haveI := strM_finite (t := h.t) D.intρ D.nonneg D.summ
  refine Γ.ext_of_reflect h.t_pos hs strM_symm fun k n hn => ?_
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set f : ℝ → ℂ := fun y => Γ.Lam m k (((n+1 : ℕ):ℝ) * h.t + y) - Γ.Lam m k (((n+1 : ℕ):ℝ) * h.t - y) with hf
  set g : ℝ → ℂ := fun y => Γ.Lam (strM μ h.t ρ) k (((n+1 : ℕ):ℝ) * h.t + y) -
    Γ.Lam (strM μ h.t ρ) k (((n+1 : ℕ):ℝ) * h.t - y) with hg
  have c1 := Γ.continuous_Lam m k
  have c2 := Γ.continuous_Lam (strM μ h.t ρ) k
  have cf : Continuous f := by rw [hf]; fun_prop
  have cg : Continuous g := by rw [hg]; fun_prop
  have h1 := (measurePreserving_add_left (volume : Measure ℝ) (((n+1 : ℕ):ℝ) * h.t)).quasiMeasurePreserving.ae
    (ae_height m)
  have h2 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (((n+1 : ℕ):ℝ) * h.t)).quasiMeasurePreserving.ae
    (ae_height m)
  have hae : f =ᵐ[volume.restrict (Ioo 0 h.t)] g := by
    filter_upwards [hE n, ae_restrict_of_ae h1, ae_restrict_of_ae h2, ae_restrict_mem measurableSet_Ioo] with y hy h1 h2 hy0
    have hyt : |y| < h.t := abs_lt.2 ⟨by linarith [hy0.1, h.t_pos], hy0.2⟩
    have h3 := W_tr (h := h) (m := m) J h1 h2 k
    have h4 : Γ.tr (h.W m (((n+1 : ℕ):ℝ) * h.t + y) (((n+1 : ℕ):ℝ) * h.t - y)) k =
        Γ.tr (fun x => π * (conv μ (h.Ki y) (M.a (n+1)) x - conv μ (h.Ki y) (H (n+1)) x)) k := by
      refine integral_congr_ae ?_
      filter_upwards [hy] with x hx
      rw [← hx, Momentum.eq h hH hI n x hyt]
    have hK := (h.Ki_reg hyt).int
    have hHi := D.intH (n+1) (by omega)
    have i1 : Integrable (conv μ (h.Ki y) (M.a (n+1))) μ := hK.integrable_convolution _ (M.a_int n)
    have i2 : Integrable (conv μ (h.Ki y) (H (n+1))) μ := hK.integrable_convolution _ hHi
    rw [h4, Γ.tr_smul, Γ.tr_sub i1 i2, Γ.tr_conv hK (M.a_int n), Γ.tr_conv hK hHi] at h3
    have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h5 := mul_left_cancel₀ hpi h3
    rw [hf, hg]
    change _ = _
    simp only
    rw [← h5, strM_row J D hyt n k]
    ring
  have h3 := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo cf.continuousOn cg.continuousOn
  have h4 := h3.closure cf cg
  rw [closure_Ioo h.t_pos.ne] at h4
  exact fun y hy => h4 hy

end Heights
#print axioms Heights.strM_row
#print axioms Heights.identify
end XXZ.AnnalsGibbs.TBA.Axis
