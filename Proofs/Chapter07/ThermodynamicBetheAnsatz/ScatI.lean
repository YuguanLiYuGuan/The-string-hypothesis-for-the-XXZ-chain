import AnnalsGibbs.ClaudeTBAScatL

/-!
From the coupled equations back to the nearest-neighbour equations.  A row of the local operator 𝒦
is a finite combination of convolutions, so it may be exchanged with the absolutely convergent sums
in (7.5) and (7.6); then (𝒦 B_{·j})_i = B_ij - σ_j 𝒦_ij gives the equations of Section 4.4.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane
open Species

variable {α : ℝ} {N : ℕ∞}

/-! ### Convolutions with functions in L¹ + L^∞ -/

theorem CI.abs {k : ℝ → ℝ} (h : CI k) : Den fun x => |k x| :=
  ⟨h.cont.abs, h.int.abs, fun _ => abs_nonneg _, h.bdd⟩

theorem LL.int_ci {k F : ℝ → ℝ} (hk : CI k) (hF : LL F) (x : ℝ) :
    Integrable fun y => k (x - y) * F y := by
  refine (hF.integrable hk.abs x).mono
    ((hk.cont.comp (by fun_prop : Continuous fun y => x - y)).aestronglyMeasurable.mul hF.1)
    (Eventually.of_forall fun y => ?_)
  simp only [norm_mul, Real.norm_eq_abs, abs_abs]; exact le_rfl

theorem LL.of_int {F : ℝ → ℝ} (h : Integrable F) : LL F :=
  ⟨h.aestronglyMeasurable, 0, fun x => |F x|, h.abs, Eventually.of_forall fun x => by simp⟩

theorem LL.of_bm {F : ℝ → ℝ} (h : BM F) : LL F := by
  obtain ⟨M, hM⟩ := h.bdd
  exact ⟨h.meas.aestronglyMeasurable, M, fun _ => 0, integrable_zero _ _ _,
    Eventually.of_forall fun x => by simpa using hM x⟩

theorem LL.smul {F : ℝ → ℝ} (h : LL F) (c : ℝ) : LL fun x => c * F x :=
  h.of_le (h.1.const_mul c) (A := 0) (B := |c|) (abs_nonneg c)
    (Eventually.of_forall fun x => by rw [abs_mul, zero_add])

theorem LL.ite {F : ℝ → ℝ} (h : LL F) (p : Prop) [Decidable p] : LL fun x => if p then F x else 0 := by
  by_cases hp : p
  · simpa only [ite_eq_left hp] using h
  · simp only [ite_eq_right hp]; exact LL.of_int (integrable_zero _ _ _)

theorem conv_add_left {A B g : ℝ → ℝ} (hA : CI A) (hB : CI B) (hg : LL g) (x : ℝ) :
    conv (fun u => A u + B u) g x = conv A g x + conv B g x := by
  unfold conv
  rw [← integral_add (hg.int_ci hA x) (hg.int_ci hB x)]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

theorem conv_add_LL {k F G : ℝ → ℝ} (hk : CI k) (hF : LL F) (hG : LL G) (x : ℝ) :
    conv k (fun y => F y + G y) x = conv k F x + conv k G x := by
  unfold conv
  rw [← integral_add (hF.int_ci hk x) (hG.int_ci hk x)]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

theorem conv_ite_left (p : Prop) [Decidable p] (A g : ℝ → ℝ) (x : ℝ) :
    conv (fun u => if p then A u else 0) g x = if p then conv A g x else 0 := by
  by_cases h : p
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]; exact conv_zero_left g x

/-- k * (f * g) = (k * f) * g for g in L¹ + L^∞. -/
theorem conv_assoc {k f g : ℝ → ℝ} (hk : CI k) (hf : CI f) (hg : LL g) (x : ℝ) :
    conv k (conv f g) x = conv (conv k f) g x := by
  obtain ⟨hgm, C, G, hG, hle⟩ := id hg
  obtain ⟨A, hA⟩ := hk.bdd
  have i1 : Integrable (fun p : ℝ × ℝ => |k (x - p.1)| * |f (p.1 - p.2)|) (volume.prod volume) := by
    have h1 : Integrable fun y => |k (x - y)| := (hk.int.comp_sub_left x).abs
    have h2 : Integrable fun u => |f (-u)| := hf.int.comp_neg.abs
    have h3 := (h1.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) h2 (μ := volume)).swap
    refine h3.congr (Eventually.of_forall fun p => ?_)
    change |k (x - p.1)| * |f (-(p.2 - p.1))| = _
    rw [neg_sub]
  have i2 : Integrable (fun p : ℝ × ℝ => |G p.2| * |f (p.1 - p.2)|) (volume.prod volume) :=
    (hG.abs.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf.int.abs (μ := volume)).congr
      (Eventually.of_forall fun p => rfl)
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => k (x - p.1) * (f (p.1 - p.2) * g p.2))
      (volume.prod volume) :=
    ((hk.cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => x - p.1)).aestronglyMeasurable).mul
      (((hf.cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 - p.2)).aestronglyMeasurable).mul
        hgm.comp_snd)
  have hae : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), |g p.2| ≤ C + G p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hle
  have i3 : Integrable (Function.uncurry fun y w => k (x - y) * (f (y - w) * g w))
      (volume.prod volume) := by
    refine ((i1.const_mul |C|).add (i2.const_mul A)).mono' hm (hae.mono fun p hp => ?_)
    simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, Function.uncurry]
    have a1 := hA (x - p.1)
    have a2 := abs_nonneg (k (x - p.1))
    have a3 := abs_nonneg (f (p.1 - p.2))
    have a4 : |g p.2| ≤ |C| + |G p.2| := hp.trans (add_le_add (le_abs_self _) (le_abs_self _))
    have a5 := abs_nonneg (G p.2)
    calc |k (x - p.1)| * (|f (p.1 - p.2)| * |g p.2|)
        ≤ |k (x - p.1)| * (|f (p.1 - p.2)| * (|C| + |G p.2|)) := by gcongr
      _ = |C| * (|k (x - p.1)| * |f (p.1 - p.2)|) + |k (x - p.1)| * (|G p.2| * |f (p.1 - p.2)|) := by ring
      _ ≤ _ := by gcongr
  have h1 : conv k (conv f g) x = ∫ y, ∫ w, k (x - y) * (f (y - w) * g w) :=
    integral_congr_ae (Eventually.of_forall fun y => (integral_const_mul _ _).symm)
  rw [h1, integral_integral_swap i3]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change ∫ y, k (x - y) * (f (y - w) * g w) = conv k f (x - w) * g w
  have h2 : conv k f (x - w) = ∫ y, k (x - y) * f (y - w) := by
    unfold conv
    rw [← integral_sub_right_eq_self (fun y => k (x - w - y) * f y) w]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only; congr 2; ring)
  rw [h2, ← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

/-! ### Rows of 𝒦 and series -/

/-- Series that can be integrated term by term against every kernel of 𝒦. -/
structure Exch (F : ℕ → ℝ → ℝ) : Prop where
  int : ∀ {k : ℝ → ℝ}, Half k → ∀ j x, Integrable fun y => k (x - y) * F j y
  sum : ∀ {k : ℝ → ℝ}, Half k → ∀ x, Summable fun j => ∫ y, |k (x - y) * F j y|

theorem Exch.of_L1 {F : ℕ → ℝ → ℝ} (hi : ∀ j, Integrable (F j))
    (hs : Summable fun j => ∫ y, |F j y|) : Exch F where
  int hk j x := (LL.of_int (hi j)).integrable hk.den x
  sum {k} hk x := by
    obtain ⟨A, hA⟩ := hk.den.bdd
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun y => abs_nonneg _) (fun j => ?_)
      (hs.mul_left A)
    rw [← integral_const_mul]
    refine integral_mono ((LL.of_int (hi j)).integrable hk.den x).abs ((hi j).abs.const_mul A) fun y => ?_
    change |k (x - y) * F j y| ≤ A * |F j y|
    rw [abs_mul, abs_of_nonneg (hk.den.nonneg _)]
    exact mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _)

theorem Exch.of_sup {F : ℕ → ℝ → ℝ} (hm : ∀ j, Measurable (F j)) {M : ℕ → ℝ} (hM : Summable M)
    (hF : ∀ j y, |F j y| ≤ M j) : Exch F where
  int hk j x := (LL.of_bm ⟨hm j, M j, hF j⟩).integrable hk.den x
  sum {k} hk x := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun y => abs_nonneg _) (fun j => ?_)
      (hM.mul_right (∫ y, k y))
    rw [← integral_const_mul, ← integral_sub_left_eq_self (fun y => M j * k y) volume x]
    refine integral_mono ((LL.of_bm ⟨hm j, M j, hF j⟩).integrable hk.den x).abs
      ((hk.den.int.comp_sub_left x).const_mul _) fun y => ?_
    change |k (x - y) * F j y| ≤ M j * k (x - y)
    rw [abs_mul, abs_of_nonneg (hk.den.nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hF j y) (hk.den.nonneg _)

theorem Exch.hasSum {F : ℕ → ℝ → ℝ} (h : Exch F) {f : ℝ → ℝ}
    (hf : ∀ᵐ y, HasSum (fun j => F j y) (f y)) {k : ℝ → ℝ} (hk : Half k) (x : ℝ) :
    HasSum (fun j => conv k (F j) x) (conv k f x) := by
  have h1 := hasSum_integral_of_summable_integral_norm (h.int hk · x)
    (by simpa only [Real.norm_eq_abs] using h.sum hk x)
  have e : ∫ y, ∑' j, k (x-y) * F j y = conv k f x :=
    integral_congr_ae (hf.mono fun y hy => (hy.mul_left _).tsum_eq)
  rwa [e] at h1

theorem hasSum_ite {p : Prop} [Decidable p] {f : ℕ → ℝ} {a : ℝ} (h : p → HasSum f a) :
    HasSum (fun j => if p then f j else 0) (if p then a else 0) := by
  by_cases hp : p
  · simpa only [ite_eq_left hp] using h hp
  · simpa only [ite_eq_right hp] using hasSum_zero

/-- A row of 𝒦 can be exchanged with the series. -/
theorem hasSum_KP (hL : IsLen α N) {F : ℕ → ℕ → ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hF : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → Exch (F i))
    (hf : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → ∀ᵐ y, HasSum (fun j => F i j y) (f i y))
    {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ N) (x : ℝ) :
    HasSum (fun j => KP α N (fun k => F k j) i x) (KP α N f i x) := by
  have hc := hL.c_pos h1 h2
  unfold KP
  refine ((hasSum_ite fun h3 => ?_).add (hasSum_ite fun h3 => ?_)).add (hasSum_ite fun h3 => ?_)
  · have h4 : ((i-1:ℕ):ℕ∞) ≤ N := le_trans (by exact_mod_cast Nat.sub_le i 1) h2
    exact ((hF (i-1) (by omega) h4).hasSum (hf (i-1) (by omega) h4) (half_sP hc) x).mul_left _
  · have h4 := hL.succ_le h3
    exact (hF (i+1) (by omega) h4).hasSum (hf (i+1) (by omega) h4)
      (half_sP (hL.c_pos (by omega) h4)) x
  · exact (hF i h1 h2).hasSum (hf i h1 h2) (half_dP hc h3.1) x

/-- 𝒦 (F_· * g) = (𝒦 F) * g. -/
theorem KP_conv (hL : IsLen α N) {F : ℕ → ℝ → ℝ} (hF : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → CI (F i))
    {g : ℝ → ℝ} (hg : LL g) {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ N) (x : ℝ) :
    KP α N (fun k => conv (F k) g) i x = conv (KP α N F i) g x := by
  obtain ⟨p1, p2, p3⟩ := KP_parts hL hF h1 h2
  have hc := hL.c_pos h1 h2
  have q1 : CI fun x => if 2 ≤ i then (row α i).σ * (row α (i-1)).σ *
      conv (sP (row α i).c) (F (i-1)) x else 0 := CI.ite fun h3 => (p1 h3).smul _
  have q2 : CI fun x => if (i:ℕ∞) < N then conv (sP (row α (i+1)).c) (F (i+1)) x else 0 := CI.ite p2
  have q3 : CI fun x => if (row α i).sw then conv (dP (row α i).c (row α i).d) (F i) x else 0 := CI.ite p3
  have e : KP α N F i = fun x => ((if 2 ≤ i then (row α i).σ * (row α (i-1)).σ *
      conv (sP (row α i).c) (F (i-1)) x else 0) +
      (if (i:ℕ∞) < N then conv (sP (row α (i+1)).c) (F (i+1)) x else 0)) +
      if (row α i).sw then conv (dP (row α i).c (row α i).d) (F i) x else 0 := rfl
  rw [e, conv_add_left (q1.add q2) q3 hg, conv_add_left q1 q2 hg, conv_ite_left, conv_ite_left,
    conv_ite_left, conv_left_mul]
  unfold KP
  have r1 : ∀ h3 : 2 ≤ i, conv (sP (row α i).c) (conv (F (i-1)) g) x =
      conv (conv (sP (row α i).c) (F (i-1))) g x := fun h3 =>
    conv_assoc (den_sP hc).ci (hF (i-1) (by omega)
      (le_trans (by exact_mod_cast Nat.sub_le i 1) h2)) hg x
  have r2 : ∀ h3 : (i:ℕ∞) < N, conv (sP (row α (i+1)).c) (conv (F (i+1)) g) x =
      conv (conv (sP (row α (i+1)).c) (F (i+1))) g x := fun h3 =>
    conv_assoc (den_sP (hL.c_pos (by omega) (hL.succ_le h3))).ci
      (hF (i+1) (by omega) (hL.succ_le h3)) hg x
  have r3 : ∀ h3 : (row α i).sw, conv (dP (row α i).c (row α i).d) (conv (F i) g) x =
      conv (conv (dP (row α i).c (row α i).d) (F i)) g x := fun h3 =>
    conv_assoc (den_dP hc h3.1).ci (hF i h1 h2) hg x
  congr 1
  · congr 1
    · by_cases h3 : 2 ≤ i
      · rw [ite_eq_left h3, ite_eq_left h3, r1 h3]
      · rw [ite_eq_right h3, ite_eq_right h3]
    · by_cases h3 : (i:ℕ∞) < N
      · rw [ite_eq_left h3, ite_eq_left h3, r2 h3]
      · rw [ite_eq_right h3, ite_eq_right h3]
  · by_cases h3 : (row α i).sw
    · rw [ite_eq_left h3, ite_eq_left h3, r3 h3]
    · rw [ite_eq_right h3, ite_eq_right h3]

/-! ### The sum over the columns of 𝒦 -/

/-- Σ_j 𝒦_ij * w_j = (𝒦 w)_i. -/
theorem hasSum_Ker (w : ℕ → ℝ → ℝ) {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ N) (x : ℝ) :
    HasSum (fun j => if ((j+1:ℕ):ℕ∞) ≤ N then conv (Ker α N i (j+1)) (w (j+1)) x else 0)
      (KP α N w i x) := by
  have e : (fun j => if ((j+1:ℕ):ℕ∞) ≤ N then conv (Ker α N i (j+1)) (w (j+1)) x else 0) = fun j =>
      ((if 2 ≤ i then (if j = i - 2 then (row α i).σ * (row α (i-1)).σ *
          conv (sP (row α i).c) (w (i-1)) x else 0) else 0) +
        (if (i:ℕ∞) < N then (if j = i then conv (sP (row α (i+1)).c) (w (i+1)) x else 0) else 0)) +
        (if (row α i).sw then (if j = i - 1 then conv (dP (row α i).c (row α i).d) (w i) x else 0)
          else 0) := by
    funext j
    by_cases hj : ((j+1:ℕ):ℕ∞) ≤ N
    · rw [ite_eq_left hj, conv_Ker (j+1) i (by omega) hj]
      congr 1
      · congr 1
        · by_cases h3 : i = j + 1 + 1
          · subst h3
            rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left (by omega),
              show j + 1 + 1 - 1 = j + 1 by omega]
          · rw [ite_eq_right h3]
            by_cases h4 : 2 ≤ i
            · rw [ite_eq_left h4, ite_eq_right (by omega)]
            · rw [ite_eq_right h4]
        · by_cases h3 : i + 1 = j + 1
          · have h4 : j = i := by omega
            subst h4
            rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left]
            exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hj
          · rw [ite_eq_right h3, ite_eq_right (show ¬ j = i by omega), ite_self]
      · by_cases h3 : i = j + 1
        · subst h3
          rw [ite_eq_left rfl, ite_eq_left (show j = j + 1 - 1 by omega)]
        · rw [ite_eq_right h3, ite_eq_right (show ¬ j = i - 1 by omega), ite_self]
    · have hij : i < j + 1 := by
        by_contra h3
        exact hj (le_trans (by exact_mod_cast not_lt.1 h3) h2)
      rw [ite_eq_right hj]
      have e1 : (if 2 ≤ i then (if j = i - 2 then (row α i).σ * (row α (i-1)).σ *
          conv (sP (row α i).c) (w (i-1)) x else 0) else 0) = 0 := by
        by_cases h4 : 2 ≤ i
        · rw [ite_eq_left h4, ite_eq_right (by omega)]
        · exact ite_eq_right h4
      have e2 : (if (i:ℕ∞) < N then (if j = i then conv (sP (row α (i+1)).c) (w (i+1)) x else 0)
          else 0) = 0 := by
        by_cases h4 : j = i
        · subst h4
          rw [ite_eq_right]
          intro h5; exact hj (Order.add_one_le_of_lt h5)
        · rw [ite_eq_right h4, ite_self]
      rw [e1, e2, ite_eq_right (show ¬ j = i - 1 by omega), ite_self, add_zero, add_zero]
  rw [e]
  unfold KP
  exact ((hasSum_ite fun h3 => hasSum_ite_eq (i-2) _).add (hasSum_ite fun h3 =>
    hasSum_ite_eq i _)).add (hasSum_ite fun h3 => hasSum_ite_eq (i-1) _)

/-! ### 𝒦 applied to the scattering sums -/

/-- The summands B_ij * g_j over the retained rows j. -/
def rowF (α : ℝ) (N : ℕ∞) (g : ℕ → ℝ → ℝ) (i j : ℕ) (y : ℝ) : ℝ :=
  if ((j+1:ℕ):ℕ∞) ≤ N then conv (BR α i (j+1)) (g (j+1)) y else 0

theorem KP_zero_fun (i : ℕ) (x : ℝ) : KP α N (fun _ _ => 0) i x = 0 := by
  have h : ∀ k : ℝ → ℝ, conv k (fun _ => 0) x = 0 := fun k => by unfold conv; simp
  unfold KP
  rw [h, h, h, mul_zero, ite_self, ite_self, ite_self, add_zero, add_zero]

/-- One column: (𝒦 (B_{·j} * g))_i = B_ij * g - 𝒦_ij * (σ_j g). -/
theorem row_rec (hL : IsLen α N) {g : ℕ → ℝ → ℝ} (hg : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL (g j))
    {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ N) (j : ℕ) (x : ℝ) :
    (rowF α N g i j x - if ((j+1:ℕ):ℕ∞) ≤ N then
      conv (Ker α N i (j+1)) (fun y => (row α (j+1)).σ * g (j+1) y) x else 0) =
      KP α N (fun k => rowF α N g k j) i x := by
  unfold rowF
  by_cases hj : ((j+1:ℕ):ℕ∞) ≤ N
  · have hj1 : 1 ≤ j + 1 := by omega
    have hC : ∀ k : ℕ, 1 ≤ k → (k:ℕ∞) ≤ N → CI (BR α k (j+1)) := fun k a b => ci_BR hL a b hj1 hj
    have e : KP α N (fun k => BR α k (j+1)) i = fun u =>
        BR α i (j+1) u + (-(row α (j+1)).σ) * Ker α N i (j+1) u := by
      funext u
      have := B_rec hL hj1 hj h1 h2 u
      linarith
    simp only [ite_eq_left hj]
    rw [KP_conv hL hC (hg (j+1) hj1 hj) h1 h2 x, e,
      conv_add_left (hC i h1 h2) ((ci_Ker hL (j+1) h1 h2).smul _) (hg (j+1) hj1 hj),
      conv_left_mul, conv_mul_left]
    ring
  · simp only [ite_eq_right hj]
    rw [KP_zero_fun, sub_zero]

/-- 𝒦 (Σ_j B_{·j} * g_j) = Σ_j B_ij * g_j - 𝒦 (Σ g), Σ the diagonal of signs. -/
theorem apply_K (hL : IsLen α N) {g : ℕ → ℝ → ℝ} (hg : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL (g j))
    {S : ℕ → ℝ → ℝ} (hE : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → Exch (rowF α N g i))
    (hS : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → ∀ᵐ y, HasSum (fun j => rowF α N g i j y) (S i y))
    {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ N) {x : ℝ} (hx : HasSum (fun j => rowF α N g i j x) (S i x)) :
    KP α N S i x = S i x - KP α N (fun j y => (row α j).σ * g j y) i x := by
  have h3 := hasSum_KP hL hE hS h1 h2 x
  have h4 := hx.sub (hasSum_Ker (α := α) (fun j y => (row α j).σ * g j y) h1 h2 x)
  have e0 : (fun j => rowF α N g i j x - if ((j+1:ℕ):ℕ∞) ≤ N then
      conv (Ker α N i (j+1)) (fun y => (row α (j+1)).σ * g (j+1) y) x else 0) =
      fun j => KP α N (fun k => rowF α N g k j) i x := by
    funext j
    exact row_rec hL hg h1 h2 j x
  rw [e0] at h4
  exact h3.unique h4

/-! ### Linearity of rows of 𝒦 -/

theorem KP_add (hL : IsLen α N) {f g : ℕ → ℝ → ℝ} (hf : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → LL (f i))
    (hg : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → LL (g i)) {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ N) (x : ℝ) :
    KP α N (fun k y => f k y + g k y) i x = KP α N f i x + KP α N g i x := by
  have hc := hL.c_pos h1 h2
  have r1 : 2 ≤ i → conv (sP (row α i).c) (fun y => f (i-1) y + g (i-1) y) x =
      conv (sP (row α i).c) (f (i-1)) x + conv (sP (row α i).c) (g (i-1)) x := fun h3 =>
    have h4 : ((i-1:ℕ):ℕ∞) ≤ N := le_trans (by exact_mod_cast Nat.sub_le i 1) h2
    conv_add_LL (den_sP hc).ci (hf (i-1) (by omega) h4) (hg (i-1) (by omega) h4) x
  have r2 : (i:ℕ∞) < N → conv (sP (row α (i+1)).c) (fun y => f (i+1) y + g (i+1) y) x =
      conv (sP (row α (i+1)).c) (f (i+1)) x + conv (sP (row α (i+1)).c) (g (i+1)) x := fun h3 =>
    have h4 := hL.succ_le h3
    conv_add_LL (den_sP (hL.c_pos (by omega) h4)).ci (hf (i+1) (by omega) h4) (hg (i+1) (by omega) h4) x
  have r3 : (row α i).sw → conv (dP (row α i).c (row α i).d) (fun y => f i y + g i y) x =
      conv (dP (row α i).c (row α i).d) (f i) x + conv (dP (row α i).c (row α i).d) (g i) x := fun h3 =>
    conv_add_LL (den_dP hc h3.1).ci (hf i h1 h2) (hg i h1 h2) x
  have tri : ∀ {a b c a' b' c' : ℝ}, (a + a') + (b + b') + (c + c') = (a + b + c) + (a' + b' + c') :=
    by intros; ring
  unfold KP
  rw [← tri]
  congr 1
  · congr 1
    · by_cases h3 : 2 ≤ i
      · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_left h3, r1 h3, mul_add]
      · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h3, add_zero]
    · by_cases h3 : (i:ℕ∞) < N
      · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_left h3, r2 h3]
      · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h3, add_zero]
  · by_cases h3 : (row α i).sw
    · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_left h3, r3 h3]
    · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h3, add_zero]

theorem KP_smul (c : ℝ) (f : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) :
    KP α N (fun k y => c * f k y) i x = c * KP α N f i x := by
  unfold KP
  rw [conv_mul_left, conv_mul_left, conv_mul_left]
  split_ifs <;> ring

theorem KP_a (hL : IsLen α N) {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ N) (x : ℝ) :
    KP α N (fun k => (U k).a α) i x = (U i).a α x - if i = 1 then sP α x else 0 := by
  have e : ∀ k : ℕ, 1 ≤ k → (k:ℕ∞) ≤ N → ∀ y, (U k).a α y = gK α k y := fun k a b y => by
    rw [a_eq, gK_apply, Kd_of (row_KK hL a b).1 (row_KK hL a b).2]; rfl
  rw [KP_congr (h := fun k => (U k).a α) (h' := fun k y => gK α k y) e h1 h2 x, gK_eq hL h1 h2 x,
    e i h1 h2]

theorem ci_a (hL : IsLen α N) {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ N) : CI ((U i).a α) := by
  rw [funext (a_eq (U i))]
  exact (den_KK (row_KK hL h1 h2).1 (row_KK hL h1 h2).2).ci.smul _

/-! ### From (7.5) and (7.6) to the nearest-neighbour equations -/

/-- ρ̃_j = ρ_j, and ρ_+ - ρ_- in the terminal row. -/
def rtil (N : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ρ j x - if (j:ℕ∞) = N then τ x else 0

theorem holes_rtil (T ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    holes N T ρ τ j x = T j x - rtil N ρ τ j x := by unfold holes rtil; ring

theorem sgn_first {i : ℕ} (x : ℝ) : (row α i).σ * (if i = 1 then sP α x else 0) =
    if i = 1 then sP α x else 0 := by
  by_cases h : i = 1
  · subst h
    have : (row α 1).σ = 1 := rfl
    rw [this, one_mul]
  · rw [ite_eq_right h, mul_zero]

/-- The coupled equations for the densities in the rows U_i give T = e₁ s_α + 𝒦ᵀ H. -/
theorem rows_D (hL : IsLen α N) {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}
    (iT : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → Integrable (T j))
    (iρ : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → Integrable (rtil N ρ τ j))
    (hs : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → Summable fun j => ∫ y, |rowF α N (rtil N ρ τ) i j y|)
    (h : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → ∀ᵐ x, HasSum (fun j => rowF α N (rtil N ρ τ) i j x)
      ((U i).a α x - (row α i).σ * T i x))
    {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ N) :
    ∀ᵐ x, T i x = (if i = 1 then sP α x else 0) + KPt α N (holes N T ρ τ) i x := by
  have hE : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → Exch (rowF α N (rtil N ρ τ) i) := fun i a b =>
    Exch.of_L1 (fun j => by
      unfold rowF
      by_cases hj : ((j+1:ℕ):ℕ∞) ≤ N
      · simp only [ite_eq_left hj]
        exact (conv_L1_le (ci_BR hL a b (by omega) hj).int (iρ (j+1) (by omega) hj)).1
      · simp only [ite_eq_right hj]; exact integrable_zero _ _ _) (hs i a b)
  have lT : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL fun y => (row α j).σ * T j y := fun j a b =>
    (LL.of_int (iT j a b)).smul _
  have lρ : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL fun y => (row α j).σ * rtil N ρ τ j y := fun j a b =>
    (LL.of_int (iρ j a b)).smul _
  have la : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL ((U j).a α) := fun j a b => LL.of_int (ci_a hL a b).int
  filter_upwards [h i h1 h2] with x hx
  have e1 := apply_K hL (fun j a b => LL.of_int (iρ j a b))
    (S := fun k y => (U k).a α y - (row α k).σ * T k y) hE h h1 h2 hx
  have e2 : KP α N (fun k y => (U k).a α y - (row α k).σ * T k y) i x =
      KP α N (fun k => (U k).a α) i x + (-1) * KP α N (fun k y => (row α k).σ * T k y) i x := by
    rw [← KP_smul, ← KP_add hL la (fun j a b => (lT j a b).smul (-1)) h1 h2]
    exact KP_congr (fun k _ _ y => by ring) h1 h2 x
  have e3 : KP α N (fun k y => (row α k).σ * holes N T ρ τ k y) i x =
      KP α N (fun k y => (row α k).σ * T k y) i x +
        (-1) * KP α N (fun k y => (row α k).σ * rtil N ρ τ k y) i x := by
    rw [← KP_smul, ← KP_add hL lT (fun j a b => (lρ j a b).smul (-1)) h1 h2]
    exact KP_congr (fun k _ _ y => by rw [holes_rtil]; ring) h1 h2 x
  have e4 := KP_a hL h1 h2 x
  have e5 : KP α N (fun k y => (row α k).σ * holes N T ρ τ k y) i x =
      (row α i).σ * T i x - if i = 1 then sP α x else 0 := by
    rw [e3]; linarith
  unfold KPt
  rw [e5, mul_sub, ← mul_assoc, sg_sq, one_mul, sgn_first]
  ring

/-- R̃_j as a function of l: h - l, and h - l + γ in the terminal row. -/
def Rtil (N : ℕ∞) (α z : ℝ) (l : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  hP α z j (l j x) - (l j x - if (j:ℕ∞) = N then (row α j).gam z else 0)

/-- The coupled equations for the potentials in the rows U_i give
l = 4πb sin(πα) e₁ s_α + 𝒦 h. -/
theorem rows_L (hL : IsLen α N) (b z : ℝ) {l : ℕ → ℝ → ℝ}
    (hl : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL (l j))
    (hR : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL (Rtil N α z l j))
    (hE : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N →
      Exch (rowF α N (fun j y => (row α j).σ * Rtil N α z l j y) i))
    (h : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → ∀ᵐ x,
      HasSum (fun j => rowF α N (fun j y => (row α j).σ * Rtil N α z l j y) i j x)
        (l i x - (if (i:ℕ∞) = N then (row α i).gam z else 0) + z * (row α i).u -
          ampl α b * (U i).a α x))
    {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ N) :
    ∀ᵐ x, l i x = (if i = 1 then ampl α b * sP α x else 0) +
      KP α N (fun k y => hP α z k (l k y)) i x := by
  have la : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL fun y => (-ampl α b) * (U j).a α y := fun j a b =>
    (LL.of_int (ci_a hL a b).int).smul _
  have lu : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL fun y => z * const ℝ ((row α j).u : ℝ) y := fun j _ _ =>
    (LL.of_bdd (const ℝ ((row α j).u : ℝ))).smul z
  have lh : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL fun y => hP α z j (l j y) := fun j a b => by
    have h5 := ((hR j a b).add (hl j a b)).add
      (LL.of_bdd (const ℝ (-(if (j:ℕ∞) = N then (row α j).gam z else 0))))
    refine h5.congr (Eventually.of_forall fun y => ?_)
    simp only [Rtil, const_apply]; ring
  filter_upwards [h i h1 h2] with x hx
  have e1 := apply_K hL (fun j a b => (hR j a b).smul _)
    (S := fun k y => l k y - (if (k:ℕ∞) = N then (row α k).gam z else 0) + z * (row α k).u -
          ampl α b * (U k).a α y) hE h h1 h2 hx
  have e2 : KP α N (fun k y => l k y - (if (k:ℕ∞) = N then (row α k).gam z else 0) + z * (row α k).u -
          ampl α b * (U k).a α y) i x =
      ((KP α N (fun k y => hP α z k (l k y)) i x + (-1) * KP α N (Rtil N α z l) i x) +
        z * KP α N (fun k => const ℝ ((row α k).u : ℝ)) i x) +
        (-ampl α b) * KP α N (fun k => (U k).a α) i x := by
    rw [← KP_smul, ← KP_smul, ← KP_smul, ← KP_add hL lh (fun j a b => (hR j a b).smul (-1)) h1 h2,
      ← KP_add hL (fun j a b => (lh j a b).add ((hR j a b).smul (-1))) lu h1 h2,
      ← KP_add hL (fun j a b => ((lh j a b).add ((hR j a b).smul (-1))).add (lu j a b)) la h1 h2]
    exact KP_congr (fun k _ _ y => by simp only [Rtil, const_apply]; ring) h1 h2 x
  have e3 : KP α N (fun j y => (row α j).σ * ((row α j).σ * Rtil N α z l j y)) i x =
      KP α N (Rtil N α z l) i x :=
    KP_congr (fun k _ _ y => by rw [← mul_assoc, sg_sq, one_mul]) h1 h2 x
  have e4 := KP_a hL h1 h2 x
  have e6 : ampl α b * (if i = 1 then sP α x else 0) = if i = 1 then ampl α b * sP α x else 0 := by
    split_ifs <;> ring
  rw [e2, e3, e4] at e1
  by_cases h3 : (i:ℕ∞) = N
  · subst h3
    rw [KP_len_last hL, ite_eq_left rfl] at e1
    have e5 : (row α i).gam z = ((row α i).u + (row α i).v) * z / 2 := by
      unfold Step.gam; push_cast; ring
    rw [e5] at e1
    rw [← e6]; linarith
  · rw [KP_len hL h1 (lt_of_le_of_ne h2 h3), ite_eq_right h3] at e1
    rw [← e6]; linarith

#print axioms conv_assoc
#print axioms apply_K
#print axioms rows_D
#print axioms rows_L
end XXZ.AnnalsGibbs.TBA.Plane
end
