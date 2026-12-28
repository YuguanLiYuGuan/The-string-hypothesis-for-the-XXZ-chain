import AnnalsGibbs.ClaudeTBAPlaneSol

/-!
Solutions of (planeNL) almost everywhere, in the class L¹ + L^∞ for l - l⁰ and T.  They agree
almost everywhere with bounded continuous solutions at every point.  For a complete table the
elimination in the space of bounded continuous functions gives uniqueness.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {N : ℕ∞}

/-- Solutions almost everywhere with l - l⁰ and T in L¹ + L^∞. -/
structure PlaneSolAE (α : ℝ) (N : ℕ∞) (b z : ℝ) (l T H : ℕ → ℝ → ℝ) : Prop where
  l_mem : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL fun x => l j x - lP0 α z j
  T_mem : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL (T j)
  nl : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, l j x =
    (if j = 1 then 4 * π * b * Real.sin (π * α) * sP α x else 0) +
      KP α N (fun i y => hP α z i (l i y)) j x
  lin : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, T j x =
    (if j = 1 then sP α x else 0) + KPt α N H j x
  hole : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, H j x = qP α z j (l j x) * T j x

/-! ### The nonlinear functions on bounded continuous functions -/

theorem abs_phi_le {β γ : ℝ} (h : Wt β γ) (t : ℝ) : |phi β γ t| ≤ 2 * |t| := by
  have h1 := phi_sub h (const ℝ t) (const ℝ 0) 0
  rw [const_apply, const_apply, phi_zero, sub_zero, sub_zero] at h1
  rw [h1, abs_mul, abs_of_nonneg (mfl_nonneg h _ _ _)]
  exact mul_le_mul_of_nonneg_right (mfl_le h (fl_le_two h) _ _ _) (abs_nonneg _)

/-- φ ∘ w. -/
def phiB {β γ : ℝ} (h : Wt β γ) (w : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => phi β γ (w x)) ((continuous_phi h).comp (map_continuous w))
    (2 * ‖w‖) fun x => (abs_phi_le h _).trans
      (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm x) zero_le_two)

/-- φ′ ∘ w. -/
def flB {β γ : ℝ} (h : Wt β γ) (w : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => fl β γ (w x)) ((continuous_fl h).comp (map_continuous w))
    2 fun x => by
      rw [Real.norm_of_nonneg (fl_nonneg h _)]; exact fl_le_two h _

theorem hP_eq (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    hP α z j t = (row α j).refH z + phi (wt₁ α j z) (wt₂ α j z) (t - lP0 α z j) := by
  rw [← hP_shift α z hj, add_sub_cancel]

theorem qP_eq (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    qP α z j t = fl (wt₁ α j z) (wt₂ α j z) (t - lP0 α z j) := by
  rw [← qP_shift α z hj, add_sub_cancel]

theorem continuous_hP (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) : Continuous (hP α z j) := by
  rw [funext (hP_eq α z hj)]
  exact continuous_const.add ((continuous_phi (wt_wt α j z)).comp (by fun_prop))

theorem continuous_qP (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) : Continuous (qP α z j) := by
  rw [funext (qP_eq α z hj)]
  exact (continuous_fl (wt_wt α j z)).comp (by fun_prop)

theorem qP_nonneg (α z : ℝ) (j : ℕ) (t : ℝ) : 0 ≤ qP α z j t := (qP_pos α z j t).le

theorem qP_le_two (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) : qP α z j t ≤ 2 := by
  rw [qP_eq α z hj]; exact fl_le_two (wt_wt α j z) _

theorem ll_hP (z : ℝ) {j : ℕ} (hj : 1 ≤ j) {l : ℝ → ℝ} (hl : LL fun x => l x - lP0 α z j) :
    LL fun x => hP α z j (l x) := by
  have hw := wt_wt α j z
  refine hl.of_le (A := |(row α j).refH z|) (B := 2) ?_ zero_le_two (Eventually.of_forall fun x => ?_)
  · have h1 := (continuous_hP α z hj).comp_aestronglyMeasurable
      (hl.1.add (aestronglyMeasurable_const (b := lP0 α z j)))
    refine h1.congr (Eventually.of_forall fun x => ?_)
    simp
  · rw [hP_eq α z hj]
    exact (abs_add_le _ _).trans (add_le_add_right (abs_phi_le hw _) _)

theorem ll_hole (z : ℝ) {j : ℕ} (hj : 1 ≤ j) {l T : ℝ → ℝ} (hl : LL fun x => l x - lP0 α z j)
    (hT : LL T) : LL fun x => qP α z j (l x) * T x := by
  refine hT.of_le (A := 0) (B := 2) ?_ zero_le_two (Eventually.of_forall fun x => ?_)
  · have h1 := (continuous_qP α z hj).comp_aestronglyMeasurable
      (hl.1.add (aestronglyMeasurable_const (b := lP0 α z j)))
    refine (h1.mul hT.1).congr (Eventually.of_forall fun x => ?_)
    simp
  · rw [abs_mul, abs_of_nonneg (qP_nonneg α z j _), zero_add]
    exact mul_le_mul_of_nonneg_right (qP_le_two α z hj _) (abs_nonneg _)

theorem LL.sg {F : ℝ → ℝ} (h : LL F) (α : ℝ) (j : ℕ) : LL fun x => (row α j).σ * F x := by
  refine h.of_le (A := 0) (B := 1) (h.1.const_mul _) zero_le_one (Eventually.of_forall fun x => ?_)
  rw [abs_mul]
  rcases sg_cases α j with h1 | h1 <;> rw [h1] <;> simp

theorem abs_lP0 (z : ℝ) (j : ℕ) (B : ℝ →ᵇ ℝ) : LL fun x => B x - lP0 α z j :=
  LL.of_bdd (B - const ℝ (lP0 α z j))

/-- The input of the first row. -/
def inB (h : 0 < α) (c : ℝ) (j : ℕ) : ℝ →ᵇ ℝ := if j = 1 then c • (den_sP h).toB else 0

theorem inB_apply (h : 0 < α) (c : ℝ) (j : ℕ) (x : ℝ) :
    inB h c j x = if j = 1 then c * sP α x else 0 := by
  unfold inB; split_ifs <;> rfl

theorem exists_L (hL : IsLen α N) (c z : ℝ) {l : ℕ → ℝ → ℝ}
    (hl : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL fun x => l j x - lP0 α z j) (j : ℕ) :
    ∃ L : ℝ →ᵇ ℝ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ x, L x = (if j = 1 then c * sP α x else 0) +
      KP α N (fun i y => hP α z i (l i y)) j x := by
  by_cases hj : 1 ≤ j ∧ (j:ℕ∞) ≤ N
  · obtain ⟨B, hB⟩ := KP_bdd hL (f := fun i y => hP α z i (l i y))
      (fun i h1 h2 => ll_hP z h1 (hl i h1 h2)) hj.1 hj.2
    refine ⟨inB hL.pos c j + B, fun _ _ x => ?_⟩
    rw [add_apply, inB_apply, hB]
  · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩

theorem exists_B (hL : IsLen α N) {H : ℕ → ℝ → ℝ}
    (hH : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL (H j)) (j : ℕ) :
    ∃ B : ℝ →ᵇ ℝ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ x, B x = (if j = 1 then sP α x else 0) +
      KPt α N H j x := by
  by_cases hj : 1 ≤ j ∧ (j:ℕ∞) ≤ N
  · obtain ⟨B, hB⟩ := KP_bdd hL (f := fun i y => (row α i).σ * H i y)
      (fun i h1 h2 => (hH i h1 h2).sg α i) hj.1 hj.2
    refine ⟨inB hL.pos 1 j + (row α j).σ • B, fun _ _ x => ?_⟩
    have e : ((row α j).σ • B) x = (row α j).σ * B x := rfl
    unfold KPt
    rw [add_apply, inB_apply, one_mul, hB, e]
  · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩

theorem KP_hP_ae (z : ℝ) {l L : ℕ → ℝ → ℝ}
    (hl : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → l j =ᵐ[volume] L j) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    KP α N (fun i y => hP α z i (l i y)) j x = KP α N (fun i y => hP α z i (L i y)) j x :=
  KP_congr_ae (f := fun i y => hP α z i (l i y)) (f' := fun i y => hP α z i (L i y))
    (fun i h3 h4 => (hl i h3 h4).fun_comp (hP α z i)) h1 h2 x

theorem KPt_ae {H H' : ℕ → ℝ → ℝ}
    (hl : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → H j =ᵐ[volume] H' j) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) (x : ℝ) : KPt α N H j x = KPt α N H' j x := by
  unfold KPt
  rw [KP_congr_ae (f := fun i y => (row α i).σ * H i y) (f' := fun i y => (row α i).σ * H' i y)
    (fun i h3 h4 => (hl i h3 h4).fun_comp ((row α i).σ * ·)) h1 h2 x]

/-- A solution almost everywhere agrees almost everywhere with a bounded continuous solution. -/
theorem PlaneSolAE.regular (hL : IsLen α N) {b z : ℝ} {l T H : ℕ → ℝ → ℝ}
    (h : PlaneSolAE α N b z l T H) : ∃ L B : ℕ → ℝ →ᵇ ℝ,
      (∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → l j =ᵐ[volume] L j ∧ T j =ᵐ[volume] B j ∧
        H j =ᵐ[volume] fun x => qP α z j (L j x) * B j x) ∧
      (∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ x, L j x = (if j = 1 then ampl α b * sP α x else 0) +
        KP α N (fun i y => hP α z i (L i y)) j x) ∧
      (∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ x, B j x = (if j = 1 then sP α x else 0) +
        KPt α N (fun i y => qP α z i (L i y) * B i y) j x) := by
  have hH : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → LL (H j) := fun j h1 h2 =>
    (ll_hole z h1 (h.l_mem j h1 h2) (h.T_mem j h1 h2)).congr ((h.hole j h1 h2).mono fun x hx => hx.symm)
  choose L hLe using exists_L hL (ampl α b) z h.l_mem
  choose B hBe using exists_B hL hH
  have hl : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → l j =ᵐ[volume] L j := fun j h1 h2 => by
    filter_upwards [h.nl j h1 h2] with x hx
    have e : ampl α b = 4 * π * b * Real.sin (π * α) := rfl
    rw [hx, hLe j h1 h2 x, e]
  have hT : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → T j =ᵐ[volume] B j := fun j h1 h2 => by
    filter_upwards [h.lin j h1 h2] with x hx
    rw [hx, hBe j h1 h2 x]
  have hHe : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N →
      H j =ᵐ[volume] fun x => qP α z j (L j x) * B j x := fun j h1 h2 => by
    filter_upwards [h.hole j h1 h2, hl j h1 h2, hT j h1 h2] with x h3 h4 h5
    rw [h3, h4, h5]
  refine ⟨L, B, fun j h1 h2 => ⟨hl j h1 h2, hT j h1 h2, hHe j h1 h2⟩, fun j h1 h2 x => ?_,
    fun j h1 h2 x => ?_⟩
  · rw [hLe j h1 h2 x, KP_hP_ae z (L := fun i => L i) hl h1 h2 x]
  · rw [hBe j h1 h2 x, KPt_ae hHe h1 h2 x]

/-! ### Uniqueness for a complete table -/

variable {J : ℕ}

/-- A bounded continuous solution of the nonlinear equation gives a solution of the system. -/
theorem isSol_of (h : Complete α J) {c z : ℝ} {L Y : ℕ → ℝ →ᵇ ℝ}
    (hL : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x, L j x = (if j = 1 then c * sP α x else 0) +
      KP α J (fun i y => hP α z i (L i y)) j x) (hY0 : Y 0 = 0)
    (hY : ∀ i : ℕ, 1 ≤ i → ∀ y, (Y i) y = phi (wt₁ α i z) (wt₂ α i z) (L i y - lP0 α z i)) :
    (tableSys h.toAdm).IsSol repB z (inB h.pos c) Y := by
  refine ⟨hY0, fun j h1 h2 x => ?_⟩
  have h2' : (j:ℕ∞) ≤ (J:ℕ∞) := by exact_mod_cast h2
  have e1 : KP α J (fun i y => hP α z i (L i y)) j x =
      KP α J (fun i y => (const ℝ ((row α i).refH z) + Y i) y) j x :=
    KP_congr (h := fun i y => hP α z i (L i y))
      (h' := fun i y => (const ℝ ((row α i).refH z) + Y i) y) (fun i h3 _ y => by
        rw [hP_eq α z h3, add_apply, const_apply, hY i h3]) h1 h2' x
  have h3 : KP α J (fun i y => hP α z i (L i y)) j x =
      lP0 α z j + ((tableSys h.toAdm).K repB Y j) x := by
    rw [e1, KP_KB h.isLen h1 h2', KB_add, KB_const h.isLen z h1 h2', add_apply, const_apply,
      KB_eq h.toAdm le_rfl hY0 h1 h2, ite_eq_right (fun h => lt_irrefl _ h.2), add_zero]
  have e2 : repB.fn (Y j) = Y j := rfl
  have e3 : repB.fn ((tableSys h.toAdm).K repB Y j + inB h.pos c j) =
    (tableSys h.toAdm).K repB Y j + inB h.pos c j := rfl
  rw [e2, e3, hY j h1, tableSys_b₁ h.toAdm h2, tableSys_b₂ h.toAdm h2, hL j h1 h2 x, h3, add_apply,
    inB_apply]
  congr 1
  ring

/-- h - h⁰ of a bounded continuous l. -/
def devB (α z : ℝ) (L : ℕ → ℝ →ᵇ ℝ) (j : ℕ) : ℝ →ᵇ ℝ :=
  if 1 ≤ j then phiB (wt_wt α j z) (L j - const ℝ (lP0 α z j)) else 0

theorem devB_zero (z : ℝ) (L : ℕ → ℝ →ᵇ ℝ) : devB α z L 0 = 0 := ite_eq_right (by omega)

theorem devB_apply (z : ℝ) (L : ℕ → ℝ →ᵇ ℝ) {i : ℕ} (hi : 1 ≤ i) (y : ℝ) :
    devB α z L i y = phi (wt₁ α i z) (wt₂ α i z) (L i y - lP0 α z i) := by
  have : devB α z L i = phiB (wt_wt α i z) (L i - const ℝ (lP0 α z i)) := ite_eq_left hi
  rw [this]; rfl

/-- Two bounded continuous solutions of the nonlinear equation agree. -/
theorem nl_unique (h : Complete α J) {c z : ℝ} {L L' : ℕ → ℝ →ᵇ ℝ}
    (hL : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x, L j x = (if j = 1 then c * sP α x else 0) +
      KP α J (fun i y => hP α z i (L i y)) j x)
    (hL' : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x, L' j x = (if j = 1 then c * sP α x else 0) +
      KP α J (fun i y => hP α z i (L' i y)) j x) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (x : ℝ) :
    L j x = L' j x := by
  have hu := fun i (hi : i ≤ J) => (tableSys h.toAdm).sol_unique repB
    (isSol_of h hL (devB_zero z L) fun i hi => devB_apply z L hi)
    (isSol_of h hL' (devB_zero z L') fun i hi => devB_apply z L' hi) hi
  have h2' : (j:ℕ∞) ≤ (J:ℕ∞) := by exact_mod_cast h2
  have e : KP α J (fun i y => hP α z i (L i y)) j x = KP α J (fun i y => hP α z i (L' i y)) j x := by
    refine KP_congr (h := fun i y => hP α z i (L i y)) (h' := fun i y => hP α z i (L' i y))
      (fun i h3 h4 y => ?_) h1 h2' x
    have h6 : phi (wt₁ α i z) (wt₂ α i z) (L i y - lP0 α z i) =
        phi (wt₁ α i z) (wt₂ α i z) (L' i y - lP0 α z i) := by
      rw [← devB_apply z L h3, ← devB_apply z L' h3, hu i (by exact_mod_cast h4)]
    rw [hP_eq α z h3, hP_eq α z h3, h6]
  rw [hL j h1 h2 x, hL' j h1 h2 x, e]

/-- The signed holes Σ q A. -/
def sgB (α : ℝ) (q A : ℕ → ℝ →ᵇ ℝ) (i : ℕ) : ℝ →ᵇ ℝ :=
  if 1 ≤ i then (row α i).σ • (q i * A i) else 0

theorem sgB_zero (α : ℝ) (q A : ℕ → ℝ →ᵇ ℝ) : sgB α q A 0 = 0 := ite_eq_right (by omega)

theorem sgB_of (α : ℝ) (q A : ℕ → ℝ →ᵇ ℝ) {i : ℕ} (hi : 1 ≤ i) :
    sgB α q A i = (row α i).σ • (q i * A i) := ite_eq_left hi

/-- The signed holes solve the linear equation of the elimination. -/
theorem sgB_eq (h : Complete α J) {q A : ℕ → ℝ →ᵇ ℝ}
    (hA : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x, A j x = (if j = 1 then sP α x else 0) +
      KPt α J (fun i y => q i y * A i y) j x) :
    (∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x, A j x = inB h.pos 1 j x + (row α j).σ *
        ((tableSys h.toAdm).K repB (sgB α q A) j) x) ∧
      ∀ i, 1 ≤ i → i ≤ J → sgB α q A i = (row α i).σ • (q i * inB h.pos 1 i) +
        repB.mu (q i) ((tableSys h.toAdm).K repB (sgB α q A) i) := by
  have e : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x, A j x = inB h.pos 1 j x + (row α j).σ *
      ((tableSys h.toAdm).K repB (sgB α q A) j) x := by
    intro j h1 h2 x
    have h2' : (j:ℕ∞) ≤ (J:ℕ∞) := by exact_mod_cast h2
    have e1 : KP α J (fun i y => (row α i).σ * (q i y * A i y)) j x =
        KP α J (fun i y => (sgB α q A i) y) j x :=
      KP_congr (h := fun i y => (row α i).σ * (q i y * A i y)) (h' := fun i y => (sgB α q A i) y)
        (fun i h3 _ y => by rw [sgB_of α q A h3]; rfl) h1 h2' x
    have e2 : KPt α J (fun i y => q i y * A i y) j x =
        (row α j).σ * ((tableSys h.toAdm).K repB (sgB α q A) j) x := by
      unfold KPt
      rw [e1, KP_KB h.isLen h1 h2', KB_eq h.toAdm le_rfl (sgB_zero α q A) h1 h2,
        ite_eq_right (fun h => lt_irrefl _ h.2), add_zero]
    rw [hA j h1 h2 x, e2, inB_apply, one_mul]
  refine ⟨e, fun i h3 h4 => BoundedContinuousFunction.ext fun y => ?_⟩
  have e3 : ((row α i).σ • (q i * inB h.pos 1 i) +
      repB.mu (q i) ((tableSys h.toAdm).K repB (sgB α q A) i)) y =
        (row α i).σ * (q i y * inB h.pos 1 i y) +
          q i y * ((tableSys h.toAdm).K repB (sgB α q A) i) y := rfl
  have e4 : (sgB α q A i) y = (row α i).σ * (q i y * A i y) := by rw [sgB_of α q A h3]; rfl
  rw [e3, e4, e i h3 h4 y]
  have hs := sg_sq α i
  linear_combination (q i y * ((tableSys h.toAdm).K repB (sgB α q A) i) y) * hs

/-- Two bounded continuous solutions of the linear equation with the same fillings agree. -/
theorem lin_unique_cb (h : Complete α J) {q : ℕ → ℝ →ᵇ ℝ} (hq : (tableSys h.toAdm).Fill q)
    {B B' : ℕ → ℝ →ᵇ ℝ}
    (hB : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x, B j x = (if j = 1 then sP α x else 0) +
      KPt α J (fun i y => q i y * B i y) j x)
    (hB' : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x, B' j x = (if j = 1 then sP α x else 0) +
      KPt α J (fun i y => q i y * B' i y) j x) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (x : ℝ) :
    B j x = B' j x := by
  obtain ⟨e1, g1⟩ := sgB_eq h hB
  obtain ⟨e2, g2⟩ := sgB_eq h hB'
  have hu := fun i (hi : i ≤ J) => (tableSys h.toAdm).lin_unique repB hq
    (sgB_zero α q B) (sgB_zero α q B') g1 g2 hi
  have hK := (tableSys h.toAdm).K_congr repB (j := j) (hu (j-1) (by omega)) (hu j h2)
    fun h3 => hu (j+1) (by omega)
  rw [e1 j h1 h2 x, e2 j h1 h2 x, hK]

/-- Uniqueness almost everywhere. -/
theorem Complete.unique (h : Complete α J) {b z : ℝ} {l T H : ℕ → ℝ → ℝ}
    (hs : PlaneSolAE α J b z l T H) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    l j =ᵐ[volume] h.toAdm.l b z j ∧ T j =ᵐ[volume] h.toAdm.t b z j ∧
      H j =ᵐ[volume] h.toAdm.hol b z j := by
  obtain ⟨L, B, ha, hL, hB⟩ := hs.regular h.isLen
  have hP := h.planeSol b z
  have cast : ∀ {j : ℕ}, j ≤ J → (j:ℕ∞) ≤ (J:ℕ∞) := fun h => by exact_mod_cast h
  -- the solution as bounded continuous functions
  let L₀ : ℕ → ℝ →ᵇ ℝ := fun j => const ℝ (lP0 α z j) + (Sys.rowL j (h.toAdm.W (b, z))).fn
  let B₀ : ℕ → ℝ →ᵇ ℝ := fun j => (Sys.rowL j (h.toAdm.T (b, z))).fn
  have hl : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x, L j x = h.toAdm.l b z j x := fun j h1 h2 x =>
    nl_unique h (c := ampl α b) (z := z) (L := L) (L' := L₀) (fun j h1 h2 => hL j h1 (cast h2))
      (fun j h1 h2 x => hP.nl j h1 (cast h2) x) h1 h2 x
  let q : ℕ → ℝ →ᵇ ℝ := (tableSys h.toAdm).dq (srcE h.pos) (ampl α b, z)
  have hqf : (tableSys h.toAdm).Fill q := (tableSys h.toAdm).dq_fill _ _
  have hq : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x, q j x = qP α z j (h.toAdm.l b z j x) := by
    intro j h1 h2 x
    obtain ⟨i, rfl⟩ : ∃ i : Fin J, j = i + 1 := ⟨⟨j-1, by omega⟩, by simp; omega⟩
    unfold Adm.l
    rw [Sys.rowL_succ, qP_shift α z h1]
    have h4 := (tableSys h.toAdm).fil_apply z (ampl α b • Sys.e₁ J (srcE h.pos)) (h.toAdm.Y (b, z)) i x
    rw [tableSys_b₁ h.toAdm h2, tableSys_b₂ h.toAdm h2] at h4
    exact h4
  have ht : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x, B j x = h.toAdm.t b z j x := fun j h1 h2 x => by
    refine lin_unique_cb h hqf (B := B) (B' := B₀) (fun j h1 h2 x => ?_) (fun j h1 h2 x => ?_) h1 h2 x
    · rw [hB j h1 (cast h2) x]
      unfold KPt
      congr 2
      refine KP_congr (fun i h3 h4 y => ?_) h1 (cast h2) x
      have e1 := hq i h3 (by exact_mod_cast h4) y
      have e2 := hl i h3 (by exact_mod_cast h4) y
      change (row α i).σ * (qP α z i (L i y) * B i y) = (row α i).σ * (q i y * B i y)
      rw [e1, e2]
    · refine (hP.lin j h1 (cast h2) x).trans ?_
      unfold KPt
      congr 2
      refine KP_congr (fun i h3 h4 y => ?_) h1 (cast h2) x
      have e1 := hq i h3 (by exact_mod_cast h4) y
      change (row α i).σ * h.toAdm.hol b z i y = (row α i).σ * (q i y * h.toAdm.t b z i y)
      rw [e1, hP.hole i h3 h4]
  obtain ⟨a1, a2, a3⟩ := ha j h1 (cast h2)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [a1] with x hx; rw [hx, hl j h1 h2]
  · filter_upwards [a2] with x hx; rw [hx, ht j h1 h2]
  · filter_upwards [a3] with x hx; rw [hx, hl j h1 h2, ht j h1 h2, hP.hole j h1 (cast h2)]

#print axioms PlaneSolAE.regular
#print axioms Complete.unique
end XXZ.AnnalsGibbs.TBA.Plane
end
