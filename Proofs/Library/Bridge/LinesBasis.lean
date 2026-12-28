import Bridge.Lines
import StringsIX.OppSchedule

/-!
Joint eigenbases of the finite chain: existence, the orthonormal frames of the sectors in StringsIX, and the roots at negative
anisotropy.

- `exists_basis`: for every length and both signs of the anisotropy there is an orthonormal basis of joint eigenvectors of 𝐇, N
  and the transfer matrices (eq:tau); with `roots_exist` it has roots in the sense of `Roots`.
- `frame_exists`: the transformed vectors of the sector N = M form an orthonormal frame of the sector with min(M, L-M) down spins,
  with eigenvalue functions and polynomials that satisfy `Selection.Fixed`, the hypothesis on eigenvectors of StringsIX.
- `Same`, `rep`: the boundary terms of the transformed chains take finitely many values modulo 2π in the twist.
- `line_mirror`: (eq:negtau) for the roots.  The points r_k are the roots of an eigenvector of the chain with Δ = cos πα itself
  if and only if iπ - r_k are its roots in the transformed convention, at the angle 1-α.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter
open scoped Topology Real ComplexConjugate Matrix InnerProductSpace

namespace XXZ.AnnalsGibbs.TBA.Bridge.Lines
open Main Q.Generic Gibbs.Bond.FlipIX
open Q.Generic.ABA.Limit (perFull opFull row site diag)
open Q.Generic.ABA.Limit.Negative (down coefficient Period hyperbolicScale reflectPer reflectOpen phaseQ phaseQ_ne perEigen
  openEigen)
open Complex (I)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)

/-! ### Vectors of a sector -/

section Vectors
variable {L k : ℕ}

theorem lift_restr {v : Spins L → ℂ} (hs : ∀ σ, v σ ≠ 0 → Bethe.numberDown σ = k) :
    (Gibbs.Bond.liftVector (spinCoords L k (restr k v))).ofLp = v := by
  funext σ
  obtain ⟨s, rfl⟩ := (Step33.WallCount.bits L).surjective σ
  refine (lift_spinCoords (restr k v) s).trans ?_
  by_cases h : s.card = k
  · rw [dite_eq_left h]; rfl
  · rw [dite_eq_right h]
    by_contra h1
    exact h ((numberDown_bits s).symm.trans (hs _ (Ne.symm h1)))

theorem lift_frame {V : Frame L k} {v : Spins L → ℂ} (hs : ∀ σ, v σ ≠ 0 → Bethe.numberDown σ = k) {i : Sector L k}
    (h : V i = restr k v) : (Gibbs.Bond.liftVector (spinBasis V i)).ofLp = v := by
  rw [spinBasis, OrthonormalBasis.map_apply, h]
  exact lift_restr hs

/-- The scalar product of two vectors with k down spins is the one of their restrictions. -/
theorem restr_inner {v w : Spins L → ℂ} (hs : ∀ σ, v σ ≠ 0 → Bethe.numberDown σ = k) :
    star v ⬝ᵥ w = ⟪restr k v, restr k w⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  unfold dotProduct
  let G : Finset (Fin L) → ℂ := fun s => w (Step33.WallCount.bits L s) * star v (Step33.WallCount.bits L s)
  have hh := Fintype.sum_subtype_add_sum_subtype (fun s : Finset (Fin L) => s.card = k) G
  have h0 : ∑ s : {s : Finset (Fin L) // ¬ s.card = k}, G s.val = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    have : v (Step33.WallCount.bits L s.val) = 0 := by
      by_contra h1
      exact s.property ((numberDown_bits s.val).symm.trans (hs _ h1))
    simp [G, this]
  rw [h0, add_zero] at hh
  rw [← Equiv.sum_comp (Step33.WallCount.bits L)]
  exact hh.symm

theorem restr_smul (c : ℂ) (v : Spins L → ℂ) : restr k (c • v) = c • restr k v := rfl

variable {t : ℝ}

/-- The converse of `sel_of_tau`. -/
theorem tau_of_sel {d : Boundary} {v : Spins L → ℂ} (hs : ∀ σ, v σ ≠ 0 → Bethe.numberDown σ = k) {f : ℂ → ℂ}
    (h : ∀ u, Inversion.Reorder.Fusion.Selection.transfer d.per L k t d.fst d.snd u *ᵥ (restr k v).ofLp =
      f u • (restr k v).ofLp) (u : ℂ) : tau L t u d *ᵥ v = flipU d t f u • v := by
  cases d with
  | twisted φ =>
    have h1 : ∀ N, Inversion.Reorder.Fusion.Selection.transfer true L N t φ 0 u =
        Q.Generic.ABA.Limit.per N (down L) 1 (I*t) (Q.twist φ) u := fun N => by
      rw [Q.Generic.ABA.Limit.per_scale one_ne_zero]; simp [Inversion.Reorder.Fusion.Selection.transfer]; rfl
    have h2 := h u
    change Inversion.Reorder.Fusion.Selection.transfer true L k t φ 0 u *ᵥ _ = f u • _ at h2
    rw [h1] at h2
    have h3 := lift_eigenvalue (perFull (down L) 1 (I*t) (Q.twist φ) u) (fun N => Q.Generic.ABA.Limit.per N (down L) 1 (I*t)
      (Q.twist φ) u) (fun N => Q.Generic.ABA.Limit.per_restrict _ _ _ _ _) h2
    rw [lift_restr hs] at h3
    exact h3
  | fields gm gp =>
    have h1 : ∀ N u, Inversion.Reorder.Fusion.Selection.transfer false L N t gm gp u =
        Q.Generic.ABA.Limit.op N (List.finRange L) 1 (I*t) (coefficient 1 (I*t) gm) (coefficient 1 (I*t) gp) u := fun N u => by
      rw [Q.Generic.ABA.Limit.op_scale one_ne_zero, coeff_ratio, coeff_ratio]; simp [Inversion.Reorder.Fusion.Selection.transfer]
    have h2 := h (-u - I*t)
    change Inversion.Reorder.Fusion.Selection.transfer false L k t gm gp (-u - I*t) *ᵥ _ = _ at h2
    rw [h1] at h2
    have h3 := lift_eigenvalue (opFull (List.finRange L) 1 (I*t) (coefficient 1 (I*t) gm) (coefficient 1 (I*t) gp) (-u - I*t))
      (fun N => Q.Generic.ABA.Limit.op N (List.finRange L) 1 (I*t) (coefficient 1 (I*t) gm) (coefficient 1 (I*t) gp) (-u - I*t))
      (fun N => Q.Generic.ABA.Limit.op_restrict _ _ _ _ _ _) h2
    rw [lift_restr hs, op_cross (List.nodup_finRange L)] at h3
    exact h3
end Vectors

/-! ### Energies -/

section Energy
variable {L k : ℕ} {t : ℝ}

open Inversion.Reorder.Fusion in
/-- The energy of a joint eigenvector of the transfer matrices, for every length L ≥ 2. -/
theorem frame_energy {per : Bool} {a g : ℝ} (hL : 2 ≤ L) (hn : Complex.sinh (I * t) ≠ 0) {V : Frame L k} {f : Values L k}
    {q : Coeff L k} (h : Fixed per L k t a g V f q) (i : Sector L k) :
    ∃ E : ℝ, Gibbs.Bond.reduced (Real.cos t) (if per then 0 else a) (if per then 0 else g) (if per then a else 0) per L *ᵥ
      (Gibbs.Bond.liftVector (spinBasis V i)).ofLp = (E:ℂ) • (Gibbs.Bond.liftVector (spinBasis V i)).ofLp := by
  have hw : ‖Gibbs.Bond.liftVector (spinBasis V i)‖ = 1 := Gibbs.Bond.lift_unit (spinBasis V) i
  cases per
  · have h1 := h.open_line i
    exact Q.Generic.ABA.Energy.open_energy hn hL hw fun u => ⟨_, h1 u⟩
  · have h1 := h.periodic_line i
    refine Q.Generic.ABA.Energy.periodic_line hn ?_ hL hw fun u => ⟨f i u, ?_⟩
    · rw [mul_comm I, Complex.cosh_mul_I, Complex.ofReal_cos]
    · have h2 := h1 u
      rw [Twisted.basic] at h2
      have h3 := congrArg (WithLp.ofLp (p := 2)) h2
      have h4 : (Twisted.grid t).η = I * t := by
        rw [Twisted.coordinates]; exact mul_comm _ _
      rw [h4] at h3
      exact h3
end Energy

/-! ### Existence of the bases -/

section Exist
variable {n : ℕ} {t : ℝ}

theorem boldH_sel {J : ℝ} (hJ : J ≠ 0) (h' Δ : ℝ) (e : Boundary) (n : ℕ) : boldH J h' Δ e n =
    Gibbs.Bond.reduced Δ (if (e.unit J).per then 0 else (e.unit J).fst) (if (e.unit J).per then 0 else (e.unit J).snd)
      (if (e.unit J).per then (e.unit J).fst else 0) (e.unit J).per (n+2) := by
  rw [boldH_reduced hJ]
  cases e <;> simp [Boundary.unit, Boundary.hm, Boundary.hp, Boundary.ang, Boundary.per, Boundary.fst, Boundary.snd]

theorem numN_action {L M : ℕ} {ψ : Spins L → ℂ} (hs : ∀ σ, ψ σ ≠ 0 → Bethe.numberDown σ = M) : numN L *ᵥ ψ = (M:ℂ) • ψ := by
  have h1 : numN L = Matrix.diagonal fun σ => ((Chain.cnt σ : ℕ) : ℂ) := by
    have h2 := numN_eq L
    rw [Chain.num_diag, sub_eq_iff_eq_add] at h2
    rw [h2]
    ext σ τ
    rw [Matrix.add_apply, Matrix.smul_apply]
    by_cases h : σ = τ
    · subst h; simp
    · simp [h]
  funext σ
  rw [h1, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : ψ σ = 0
  · rw [h, mul_zero, mul_zero]
  · rw [show Chain.cnt σ = M from hs σ h]

section State
variable {L : ℕ} (V : ∀ M, Frame L M)

/-- The vector s of the frame of the sector M, on all configurations. -/
def st (x : Σ M, Sector L M) : Spins L → ℂ := (Gibbs.Bond.liftVector (spinBasis (V x.1) x.2)).ofLp

theorem st_supp (x : Σ M, Sector L M) (σ : Spins L) (h : st V x σ ≠ 0) : Bethe.numberDown σ = x.1 := by
  by_contra h1
  apply h
  unfold st Gibbs.Bond.liftVector
  exact dite_eq_right h1

theorem restr_st (x : Σ M, Sector L M) : restr x.1 (st V x) = V x.1 x.2 := by
  ext s
  refine (lift_spinBasis (V x.1) x.2 s.val).trans ?_
  rw [dite_eq_left s.property]

theorem st_orth (x y : Σ M, Sector L M) : star (st V x) ⬝ᵥ st V y = if x = y then 1 else 0 := by
  by_cases h : x.1 = y.1
  · rw [restr_inner (st_supp V x), restr_st]
    obtain ⟨M, s⟩ := x
    obtain ⟨M', s'⟩ := y
    dsimp only at h ⊢
    subst h
    have h1 := restr_st V ⟨M, s'⟩
    dsimp only at h1
    rw [h1, orthonormal_iff_ite.1 (V M).orthonormal]
    simp
  · rw [ite_eq_right fun h' => h (congrArg Sigma.fst h')]
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_contra h1
    have h2 : st V x σ ≠ 0 := fun h3 => (left_ne_zero_of_mul h1) (by rw [Pi.star_apply, h3, star_zero])
    exact h ((st_supp V x σ h2).symm.trans (st_supp V y σ (right_ne_zero_of_mul h1)))
end State

/-- **Existence.**  For every length there is an orthonormal basis of joint eigenvectors of 𝐇, N and the transfer matrices
(eq:tau), Δ = cos t. -/
theorem exists_own {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (ht : Complex.sinh (I * t) ≠ 0) (e : Boundary) (n : ℕ) :
    ∃ B : JointBasis J h' (Real.cos t) e n, ∀ i, ∃ f : ℂ → ℂ, ∀ u, tau (n+2) t u (e.unit J) *ᵥ B.ψ i = f u • B.ψ i := by
  choose V f hV using fun M => exists_joint (e.unit J).per (n+2) M t (e.unit J).fst (e.unit J).snd
  choose q hq using fun M => (hV M).fixed
  let x : Spins (n+2) → Σ M, Sector (n+2) M := fun i => ⟨_, ⟨(Step33.WallCount.bits (n+2)).symm i, rfl⟩⟩
  have hx : Function.Injective x := fun i j h => by
    have h1 : ((x i).2).val = ((x j).2).val := by rw [h]
    exact (Step33.WallCount.bits (n+2)).symm.injective h1
  choose E hE using fun i => frame_energy (Nat.le_add_left 2 n) ht (hq (x i).1) (x i).2
  refine ⟨⟨fun i => st V (x i), E, fun i => (x i).1, fun i j => ?_, fun i => ?_, fun i => numN_action (st_supp V (x i))⟩,
    fun i => ⟨_, tau_of_sel (st_supp V (x i)) (f := f (x i).1 (x i).2) fun u => ?_⟩⟩
  · rw [st_orth]
    exact if_congr hx.eq_iff rfl rfl
  · rw [boldH_sel hJ]
    exact hE i
  · rw [restr_st]
    exact hV (x i).1 (x i).2 u

/-- **Existence for both signs of the anisotropy**, 0 < t < π. -/
theorem exists_basis {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (h0 : 0 < t) (h1 : t < π) (neg : Bool) (e : Boundary) (n : ℕ) :
    ∃ B : JointBasis J h' (turn neg (Real.cos t)) e n, ∀ i, ∃ f : ℂ → ℂ, ∀ u,
      tau (n+2) (if neg then π - t else t) u (e.unit J) *ᵥ B.ψ i = f u • B.ψ i := by
  have hs : ∀ s : ℝ, 0 < s → s < π → Complex.sinh (I * s) ≠ 0 := fun s h2 h3 => by
    rw [mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    exact mul_ne_zero (by exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi h2 h3).ne') Complex.I_ne_zero
  cases neg
  · exact exists_own hJ h' (hs t h0 h1) e n
  · have h2 := exists_own hJ h' (hs (π - t) (by linarith) (by linarith)) e n
    have h3 : Real.cos (π - t) = turn true (Real.cos t) := Real.cos_pi_sub t
    rw [h3] at h2
    exact h2
end Exist

/-! ### The frame of a sector -/

section Sectors

/-- The reversal of all spins as a permutation of the configurations. -/
def flipE (L : ℕ) : Spins L ≃ Spins L := Function.Involutive.toPerm (fun σ j => !σ j) fun σ => funext fun j => Bool.not_not (σ j)

/-- The transformation of the vectors is unitary. -/
theorem turned_inner (neg rev : Bool) {L : ℕ} (v w : Spins L → ℂ) :
    star (turned neg rev v) ⬝ᵥ turned neg rev w = star v ⬝ᵥ w := by
  let s : Spins L → ℂ := fun ρ => if neg then ∏ j : Fin L, (if ρ j then (-1:ℂ)^j.val else 1) else 1
  have hs : ∀ ρ, star (s ρ) * s ρ = 1 := fun ρ => by
    cases neg
    · simp [s]
    · simp only [s, ite_true, star_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      by_cases h : ρ j
      · simp only [h, ite_true, star_pow, star_neg, star_one, ← mul_pow]
        norm_num
      · simp [h]
  have h1 : ∀ ρ, star (s ρ * v ρ) * (s ρ * w ρ) = star (v ρ) * w ρ := fun ρ => by
    rw [star_mul]
    linear_combination (star (v ρ) * w ρ) * hs ρ
  unfold dotProduct
  cases rev
  · exact Finset.sum_congr rfl fun σ _ => h1 σ
  · refine Eq.trans ?_ (Equiv.sum_comp (flipE L) fun σ => star v σ * w σ)
    exact Finset.sum_congr rfl fun σ _ => h1 (flipE L σ)

variable {J h' Δ α : ℝ} {neg : Bool} {e : Boundary} {n : ℕ}

open Classical in
/-- The number of the joint eigenvectors with N = M is the dimension of the sector with min(M, L-M) down spins. -/
theorem sec_card (B : JointBasis J h' Δ e n) {M : ℕ} (hM : M ≤ n+2) :
    Fintype.card (Sector (n+2) (min M (n+2-M))) = Fintype.card {i // B.M i = M} := by
  have h1 := Chain.secTr_eq B.toLib 0 M
  have h2 : Chain.secZ B.toLib 0 M = (Finset.univ.filter fun i => B.M i = M).card := by
    unfold Chain.secZ Chain.wsum Chain.sec
    simp
    rfl
  have h3 : Chain.secTr (Chain.bH J h' e.hm e.hp Δ e.ang e.per n) 0 M =
      (Finset.univ.filter fun σ : Spins (n+2) => Chain.cnt σ = M).card := by
    unfold Chain.secTr
    simp [NormedSpace.exp_zero]
  rw [h2, h3] at h1
  have h4 : Fintype.card {σ : Spins (n+2) // Chain.cnt σ = M} = Fintype.card {i // B.M i = M} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact_mod_cast h1
  rw [← h4]
  refine Fintype.card_congr ?_
  by_cases hr : n+2 < 2*M
  · refine Equiv.subtypeEquiv ((Step33.WallCount.bits (n+2)).trans (flipE (n+2))) fun s => ?_
    have h5 := reversed_count (Step33.WallCount.bits (n+2) s)
    have h6 := numberDown_bits s
    change _ ↔ Bethe.numberDown (fun j => !Step33.WallCount.bits (n+2) s j) = M
    change Bethe.numberDown (fun j => !Step33.WallCount.bits (n+2) s j) + _ = n+2 at h5
    omega
  · refine Equiv.subtypeEquiv (Step33.WallCount.bits (n+2)) fun s => ?_
    have h6 := numberDown_bits s
    change _ ↔ Bethe.numberDown (Step33.WallCount.bits (n+2) s) = M
    omega

/-- The frame V and the polynomials q of the sector with k = min(M, L-M) down spins belong to the eigenvectors ψ_i with M_i = M
and to their roots r_i: V_s is the transformed vector of i = σ(s), and r_i are the roots of the projective polynomial q_s. -/
def Matches (B : JointBasis J h' (turn neg (Real.cos (π*α))) e n) (r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool) (M : ℕ)
    (σ : Sector (n+2) (min M (n+2-M)) ≃ {i // B.M i = M}) (V : Frame (n+2) (min M (n+2-M)))
    (q : Coeff (n+2) (min M (n+2-M))) : Prop :=
  ∀ s, V s = restr (min M (n+2-M)) (turned neg (decide (n+2 < 2*M)) (B.ψ (σ s))) ∧
    ∃ C : ℂ, C ≠ 0 ∧ ∀ x, Bax.poly Complex.sinh Complex.cosh (q s) (ends ((e.conv J neg fun _ => M).at (n+2)).per
      ((e.conv J neg fun _ => M).at (n+2)).fst ((e.conv J neg fun _ => M).at (n+2)).snd) x = C * (hyperbolic α).Q (r (σ s)) x

/-- **The frame of the sector N = M** for joint eigenvectors with the roots r. -/
theorem frame_exists (B : JointBasis J h' (turn neg (Real.cos (π*α))) e n) {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool}
    (hr : Roots B r) {M : ℕ} (hM : M ≤ n+2) :
    ∃ (σ : Sector (n+2) (min M (n+2-M)) ≃ {i // B.M i = M}) (V : Frame (n+2) (min M (n+2-M)))
      (f : Values (n+2) (min M (n+2-M))) (q : Coeff (n+2) (min M (n+2-M))),
      Fixed ((e.conv J neg fun _ => M).at (n+2)).per (n+2) (min M (n+2-M)) (π*α) ((e.conv J neg fun _ => M).at (n+2)).fst
        ((e.conv J neg fun _ => M).at (n+2)).snd V f q ∧ Matches B r M σ V q := by
  classical
  have hl : ∀ i, B.M i = M → IsLine (n+2) (min M (n+2-M)) (π*α) ((e.conv J neg fun _ => M).at (n+2))
      (turned neg (decide (n+2 < 2*M)) (B.ψ i)) (r i) := by
    rintro i rfl
    exact hr i
  have hs : ∀ i, B.M i = M → ∀ σ, turned neg (decide (n+2 < 2*M)) (B.ψ i) σ ≠ 0 → Bethe.numberDown σ = min M (n+2-M) := by
    rintro i rfl
    exact turned_supp (basis_supp B i) hM neg
  let σ : Sector (n+2) (min M (n+2-M)) ≃ {i // B.M i = M} := Fintype.equivOfCardEq (sec_card B hM)
  let v : Sector (n+2) (min M (n+2-M)) → EuclideanSpace ℂ (Sector (n+2) (min M (n+2-M))) :=
    fun s => restr (min M (n+2-M)) (turned neg (decide (n+2 < 2*M)) (B.ψ (σ s)))
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro s s'
    rw [← restr_inner (hs _ (σ s).2), turned_inner, B.orth]
    exact if_congr (Subtype.val_injective.eq_iff.trans σ.injective.eq_iff) rfl rfl
  have hv := ho.linearIndependent.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm
  choose f q C hf hq hC hQ using fun s => hl _ (σ s).2
  have h1 : ∀ s, OrthonormalBasis.mk ho hv.ge s = v s := fun s => congrFun (OrthonormalBasis.coe_mk ho hv.ge) s
  refine ⟨σ, OrthonormalBasis.mk ho hv.ge, fun s => flipU _ (π*α) (f s), q, fun s => ⟨fun u => ?_, sel_of_tq (hq s)⟩,
    fun s => ⟨h1 s, C s, hC s, fun x => ?_⟩⟩
  · rw [h1]
    exact sel_of_tau (hf s) u
  · rw [← eval_eq, hQ, ← Regime.Qplane_eq, ← Regime.Qplane_eq]
end Sectors

/-! ### Boundary terms modulo 2π -/

/-- The same boundary terms: the twists are equal modulo 2π. -/
def Same : Boundary → Boundary → Prop
  | .twisted φ, .twisted ψ => ∃ m : ℤ, φ = ψ + m * (2*π)
  | .fields a b, .fields c d => a = c ∧ b = d
  | _, _ => False

theorem Same.rvs {d c : Boundary} (h : Same d c) : Same d.rvs c.rvs := by
  cases d <;> cases c
  · obtain ⟨m, rfl⟩ := h
    exact ⟨-m, by push_cast; ring⟩
  · exact h.elim
  · exact h.elim
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

theorem Same.r_eq {d c : Boundary} (h : Same d c) : d.r = c.r := by
  cases d <;> cases c <;> first | rfl | exact h.elim

theorem exp_shift (ψ : ℝ) (m : ℤ) : Complex.exp (Complex.I * ((ψ + m * (2*π) : ℝ) : ℂ)) = Complex.exp (Complex.I * ψ) := by
  rw [show Complex.I * ((ψ + m * (2*π) : ℝ) : ℂ) = Complex.I * ψ + m * (2 * π * Complex.I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem twist_shift (ψ : ℝ) (m : ℤ) : Q.twist (ψ + m * (2*π)) = Q.twist ψ := by
  unfold Q.twist
  have h := exp_shift (-ψ) (-m)
  rw [show ((-ψ + ((-m : ℤ) : ℝ) * (2*π) : ℝ) : ℂ) = -((ψ + m * (2*π) : ℝ) : ℂ) by push_cast; ring] at h
  rw [neg_mul, ← mul_neg, h]
  push_cast
  ring_nf

/-- 𝐇 depends on the twist modulo 2π. -/
theorem Same.ham {d c : Boundary} (h : Same d c) (Δ : ℝ) (n : ℕ) : boldH 1 0 Δ d n = boldH 1 0 Δ c n := by
  cases d <;> cases c
  · obtain ⟨m, rfl⟩ := h
    rename_i ψ
    have h1 := exp_shift ψ m
    have h2 := exp_shift (-ψ) (-m)
    rw [show ((-ψ + ((-m : ℤ) : ℝ) * (2*π) : ℝ) : ℂ) = -((ψ + m * (2*π) : ℝ) : ℂ) by push_cast; ring, mul_neg,
      Complex.ofReal_neg, mul_neg] at h2
    simp only [boldH, chainH, boundaryH, bondH, h1, h2]
  · exact h.elim
  · exact h.elim
  · obtain ⟨rfl, rfl⟩ := h
    rfl

theorem Same.poly {d c : Boundary} (h : Same d c) {k : ℕ} (q : Fin (k+1) → ℂ) (x : ℂ) :
    Bax.poly Complex.sinh Complex.cosh q (ends d.per d.fst d.snd) x =
      Bax.poly Complex.sinh Complex.cosh q (ends c.per c.fst c.snd) x := by
  cases d <;> cases c <;> first | rfl | exact h.elim

section Shift
open Inversion.Reorder.Fusion
variable {L k : ℕ} {t g : ℝ}

theorem transfer_shift (ψ : ℝ) (m : ℤ) : Selection.transfer true L k t (ψ + m * (2*π)) g = Selection.transfer true L k t ψ g := by
  simp only [Selection.transfer, ite_true, twist_shift]

theorem equation_shift (ψ : ℝ) (m : ℤ) : Selection.equation true L k t (ψ + m * (2*π)) g = Selection.equation true L k t ψ g := by
  funext τ
  simp only [Selection.equation, ite_true, twist_shift]

theorem Same.fixed {d c : Boundary} (h : Same d c) {V : Frame L k} {f : Values L k} {q : Coeff L k}
    (h1 : Fixed d.per L k t d.fst d.snd V f q) : Fixed c.per L k t c.fst c.snd V f q := by
  cases d <;> cases c
  · obtain ⟨m, rfl⟩ := h
    intro i
    obtain ⟨h2, h3⟩ := h1 i
    simp only [Boundary.per, Boundary.fst, Boundary.snd, transfer_shift, equation_shift] at h2 h3 ⊢
    exact ⟨h2, h3⟩
  · exact h.elim
  · exact h.elim
  · obtain ⟨rfl, rfl⟩ := h
    exact h1

theorem atAngle_shift {ψ : ℝ} (m : ℤ) {V : Frame L k} {f : Values L k} {q : Coeff L k}
    (h : Selection.AtAngle true L k t (ψ + m * (2*π)) g V f q) : Selection.AtAngle true L k t ψ g V f q := by
  obtain ⟨B, τ, c, j, h1, h2, h3, h4, h5⟩ := h
  refine ⟨B, τ, c, j, h1, h2, h3, ?_, ?_⟩
  · unfold Selection.Branches at h4 ⊢
    simpa only [transfer_shift] using h4
  · unfold Selection.Fixed at h5 ⊢
    simpa only [transfer_shift, equation_shift] using h5

theorem nonresonant_shift {p s : ℕ} (ψ : ℝ) (m : ℤ) :
    Selection.Nonresonant true L p s t (ψ + m * (2*π)) g ↔ Selection.Nonresonant true L p s t ψ g := by
  unfold Selection.Nonresonant
  simp only [ite_true, twist_shift]

/-- The prescription of 02_spectrum.tex, l. 197-211, depends on the twist modulo 2π. -/
theorem Same.prescribed {d c : Boundary} (h : Same d c) {p s : ℕ} {V : Frame L k} {f : Values L k} {q : Coeff L k}
    (h1 : Selection.Prescribed d.per L k p s t d.fst d.snd V f q) : Selection.Prescribed c.per L k p s t c.fst c.snd V f q := by
  cases d <;> cases c
  · obtain ⟨m, rfl⟩ := h
    rename_i ψ
    change Selection.Prescribed true L k p s t (ψ + m * (2*π)) 0 V f q at h1
    change Selection.Prescribed true L k p s t ψ 0 V f q
    refine ⟨fun h2 => atAngle_shift m (h1.1 ((nonresonant_shift ψ m).2 h2)), fun h2 => ?_⟩
    obtain ⟨⟨u, B, τ, c, h3, h4, h5, h6, h7⟩, h8⟩ := h1.2 fun h3 => h2 ((nonresonant_shift ψ m).1 h3)
    refine ⟨⟨fun n => u n + ((-m : ℤ) : ℝ) * (2*π), B, τ, c, ?_, fun n => ⟨?_, fun h9 => (h4 n).2 ?_⟩, fun n => ?_, h6, h7⟩, ?_⟩
    · have h9 := h3.add_const (((-m : ℤ) : ℝ) * (2*π))
      rwa [show ψ + m * (2*π) + ((-m : ℤ) : ℝ) * (2*π) = ψ by push_cast; ring] at h9
    · exact (nonresonant_shift (u n) (-m)).2 (h4 n).1
    · rw [← h9]; push_cast; ring
    · refine atAngle_shift m ?_
      rw [show u n + ((-m : ℤ) : ℝ) * (2*π) + m * (2*π) = u n by push_cast; ring]
      exact h5 n
    · rw [h8]
      unfold Selection.valueAt
      rw [transfer_shift]
  · exact h.elim
  · exact h.elim
  · obtain ⟨rfl, rfl⟩ := h
    exact h1
end Shift

/-- The boundary terms of the transformed chain, with the twist modulo 2π, at the lengths of a given parity and with a given
direction of the spin reversal: finitely many values. -/
def rep (J : ℝ) (neg : Bool) (e : Boundary) (rev odd : Bool) : Boundary :=
  let d := if neg then (e.unit J).alt (if odd then 1 else 0) else e.unit J
  if rev then d.rvs else d

theorem same_refl (d : Boundary) : Same d d := by
  cases d
  · exact ⟨0, by simp⟩
  · exact ⟨rfl, rfl⟩

theorem same_alt (d : Boundary) (L : ℕ) : Same (d.alt L) (d.alt (if decide (Odd L) then 1 else 0)) := by
  cases d
  · rename_i φ
    rcases Nat.even_or_odd' L with ⟨m, rfl | rfl⟩
    · refine ⟨m, ?_⟩
      have h : ¬ Odd (2*m) := by simp
      simp only [h, decide_false, Bool.false_eq_true, ite_false]
      push_cast; ring
    · refine ⟨m, ?_⟩
      have h : Odd (2*m+1) := ⟨m, rfl⟩
      simp only [h, decide_true, ite_true]
      push_cast; ring
  · exact ⟨rfl, rfl⟩

theorem same_rep (J : ℝ) (neg : Bool) (M : ℕ → ℕ) (e : Boundary) (L : ℕ) :
    Same ((e.conv J neg M).at L) (rep J neg e (decide (L < 2 * M (L-2))) (decide (Odd L))) := by
  rw [conv_at]
  unfold rep
  have h1 : Same (if neg then (e.unit J).alt L else e.unit J)
      (if neg then (e.unit J).alt (if decide (Odd L) then 1 else 0) else e.unit J) := by
    cases neg
    · exact same_refl _
    · exact same_alt _ L
  by_cases hr : L < 2 * M (L-2)
  · simp only [hr, decide_true, ite_true]
    exact h1.rvs
  · simp only [hr, decide_false, Bool.false_eq_true, ite_false]
    exact h1

/-! ### The reflection w → iπ - w -/

/-- The root iπ - y of the polynomial Q̃(w) = Q(iπ - w), with the two ends exchanged. -/
def mirror : ℂ ⊕ Bool → ℂ ⊕ Bool := Sum.map (fun x => π * I - x) (!·)

theorem facP_mirror (y : ℂ ⊕ Bool) : ∃ C : ℂ, C ≠ 0 ∧ ∀ x, Lim.facP (π * I - x) y = C * Lim.facP x (mirror y) := by
  rcases y with r | a
  · refine ⟨-1, by norm_num, fun x => ?_⟩
    change Complex.sinh ((π * I - x - r) / 2) = -1 * Complex.sinh ((x - (π * I - r)) / 2)
    rw [neg_one_mul, ← Complex.sinh_neg]
    congr 1; ring
  · refine ⟨Complex.exp (cond a (-1) 1 * (π * I / 2)), Complex.exp_ne_zero _, fun x => ?_⟩
    change Complex.exp (cond a (-1) 1 * ((π * I - x) / 2)) = _ * Complex.exp (cond (!a) (-1) 1 * (x / 2))
    rw [← Complex.exp_add]
    congr 1
    cases a <;> simp only [Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false] <;> ring

/-- Q(iπ - x) has the roots iπ - r_i. -/
theorem Q_mirror {m : ℕ} (r : Fin m → ℂ ⊕ Bool) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ x, Lim.Qplane r (π * I - x) = C * Lim.Qplane (fun i => mirror (r i)) x := by
  choose C hC h using fun i => facP_mirror (r i)
  refine ⟨∏ i, C i, Finset.prod_ne_zero_iff.2 fun i _ => hC i, fun x => ?_⟩
  unfold Lim.Qplane
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => h i x

section Alt
variable {L k m : ℕ} {t : ℝ} {d c : Boundary} {v : Spins L → ℂ} {r : Fin m → ℂ ⊕ Bool}

theorem IsLine.smul (a : ℂ) (h : IsLine L k t d v r) : IsLine L k t d (a • v) r := by
  obtain ⟨f, q, C, h1, h2⟩ := h
  exact ⟨f, q, C, fun u => by rw [Matrix.mulVec_smul, h1, smul_comm], h2⟩

theorem IsLine.same (hc : Same d c) (h : IsLine L k t d v r) : IsLine L k t c v r := by
  cases d <;> cases c
  · obtain ⟨m, rfl⟩ := hc
    simpa only [IsLine, tau, tq, twist_shift] using h
  · exact hc.elim
  · exact hc.elim
  · obtain ⟨rfl, rfl⟩ := hc
    exact h

/-- (eq:negtau) for the solutions of (eq:TQ): Q̃(w) = Q(iπ - w) solves the equation at iπ - η for the eigenvalues of (eq:negtau)
and the parameters φ+πL, -g_±. -/
theorem tq_alt {f : ℂ → ℂ} {q : Fin (k+1) → ℂ} (h : (tq L k t f d).RealSolution q) :
    ∃ (q' : Fin (k+1) → ℂ) (κ : ℂ), κ ≠ 0 ∧
      (tq L k (π - t) (fun u => (if d.per then (-1)^k else -1) * f (-u)) (d.alt L)).RealSolution q' ∧
      ∀ x, (tq L k (π - t) (fun u => (if d.per then (-1)^k else -1) * f (-u)) (d.alt L)).eval q' x =
        κ * (tq L k t f d).eval q (π * I - x) := by
  have e1 : (π:ℂ) * I - I * t = I * ((π - t : ℝ) : ℂ) := by push_cast; ring
  have es : Q.Generic.ABA.Limit.s 1 = Complex.sinh := funext fun u => by
    rw [Q.Generic.ABA.Limit.s_ne one_ne_zero]; simp
  have ec : Q.Generic.ABA.Limit.c 1 = Complex.cosh := funext fun u => by simp [Q.Generic.ABA.Limit.c]
  have hy := Q.Generic.ABA.Limit.Negative.hyperbolic
  cases d with
  | twisted φ =>
    have e2 : Q.twist (φ + π * L + π * L) = Q.twist φ := by
      rw [show φ + π * L + π * L = φ + ((L:ℤ):ℝ) * (2*π) by push_cast; ring, twist_shift]
    have hp : (Q.periodic L k (Q.Generic.ABA.Limit.s 1) (Q.Generic.ABA.Limit.c 1) f (I*t)
        (Q.twist (φ + π * L + π * L))).RealSolution q := by
      rw [es, ec, e2]; exact h
    have h8 := hy.per_solution hyperbolicScale hp
    have h9 := hy.eval_per L (phaseQ (π * I) k) q f (perEigen k f) (I*t) (I * ((π - t : ℝ) : ℂ)) (Q.twist φ)
      (Q.twist (φ + π * L))
    rw [e1, es, ec] at h8
    rw [es, ec] at h9
    simp only [Boundary.per, ite_true]
    exact ⟨reflectPer 1 (phaseQ (π * I) k) q, phaseQ (π * I) k, phaseQ_ne _ _, h8, fun x => congrFun h9 x⟩
  | fields gm gp =>
    have hp : (Q.openEnds L k (Q.Generic.ABA.Limit.s 1) (Q.Generic.ABA.Limit.c 1) f (I*t) gm gp).RealSolution q := by
      rw [es, ec]; exact h
    have h8 := hy.open_solution hyperbolicScale hp
    have h9 := hy.eval_open L q f (openEigen f) (I*t) (I * ((π - t : ℝ) : ℂ)) gm gp (-gm) (-gp)
    rw [e1, es, ec] at h8
    rw [es, ec] at h9
    have e3 : (fun u => (if (Boundary.fields gm gp).per then (-1:ℂ)^k else -1) * f (-u)) = openEigen f := by
      funext u
      change (if false = true then (-1:ℂ)^k else -1) * f (-u) = -f (-u)
      rw [ite_eq_right Bool.false_ne_true, neg_one_mul]
    rw [e3]
    exact ⟨reflectOpen 1 q, 1, one_ne_zero, h8, fun x => congrFun h9 x⟩

/-- **(eq:negtau) for a line**: the staggered conjugation maps a line of the chain with η = it to a line of the chain with
η = i(π-t), and its roots w_i to iπ - w_i. -/
theorem IsLine.alt (hs : ∀ σ, v σ ≠ 0 → Bethe.numberDown σ = k) (h : IsLine L k t d v r) :
    IsLine L k (π - t) (d.alt L) (V L *ᵥ v) fun i => mirror (r i) := by
  obtain ⟨f, q, C, h1, h2, hC, h3⟩ := h
  obtain ⟨C', hC', h4⟩ := Q_mirror r
  obtain ⟨q', κ, hκ, h5, h6⟩ := tq_alt h2
  have h7 : ∀ u, tau L (π - (π - t)) u d *ᵥ v = f u • v := by rwa [sub_sub_cancel]
  refine ⟨_, q', κ * (C * C'), tau_alt hs h7, h5, mul_ne_zero hκ (mul_ne_zero hC hC'), fun x => ?_⟩
  rw [h6, h3, ← Regime.Qplane_eq, ← Regime.Qplane_eq, h4]
  ring
end Alt

theorem mirror_mirror (y : ℂ ⊕ Bool) : mirror (mirror y) = y := by
  rcases y with x | a
  · exact congrArg Sum.inl (sub_sub_cancel _ _)
  · exact congrArg Sum.inr (Bool.not_not a)

/-- The staggered conjugation and the reversal of all spins commute up to a sign. -/
theorem turned_true {L : ℕ} (rev : Bool) (ψ : Spins L → ℂ) :
    ∃ a : ℂ, a * a = 1 ∧ a • (V L *ᵥ turned false rev ψ) = turned true rev ψ := by
  cases rev
  · exact ⟨1, one_mul 1, by rw [one_smul, turned_eq, turned_eq]; simp⟩
  · refine ⟨∏ j : Fin L, (-1:ℂ)^j.val, ?_, ?_⟩
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => by rw [← mul_pow]; simp
    funext σ
    rw [Pi.smul_apply, V_action, smul_eq_mul, ← mul_assoc]
    change (∏ j : Fin L, (-1:ℂ)^j.val) * (∏ j : Fin L, (if σ j then (-1:ℂ)^j.val else 1)) * (1 * ψ fun j => !σ j) =
      (∏ j : Fin L, (if (!σ j) then (-1:ℂ)^j.val else 1)) * ψ fun j => !σ j
    rw [one_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    cases h : σ j
    · simp
    · simp [← mul_pow]

theorem same_conv (J : ℝ) (e : Boundary) (neg : Bool) (M : ℕ → ℕ) (L : ℕ) :
    Same (((e.conv J neg M).at L).alt L) ((e.conv J (!neg) M).at L) := by
  rw [conv_at, conv_at]
  by_cases h : L < 2 * M (L-2) <;> cases neg <;> cases e <;>
    simp only [h, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true, Boundary.unit, Boundary.alt,
      Boundary.rvs]
  · exact ⟨L, by push_cast; ring⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨0, by push_cast; ring⟩
  · exact ⟨neg_neg _, neg_neg _⟩
  · exact ⟨0, by push_cast; ring⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨L, by push_cast; ring⟩
  · exact ⟨neg_neg _, neg_neg _⟩

/-- **The roots at negative anisotropy.**  The points r_k are the roots of ψ_i for the transfer matrices of the chain with
Δ = cos πα itself, after spin reversal for M_i > L/2, if and only if iπ - r_k are its roots in the transformed convention, at the
angle 1-α. -/
theorem line_mirror {α Δ J h' : ℝ} {e : Boundary} {n : ℕ} (B : JointBasis J h' Δ e n) (i : Spins (n+2)) {m : ℕ}
    {r : Fin m → ℂ ⊕ Bool} : IsLine (n+2) (B.minority i) (π*α) ((e.conv J false fun _ => B.M i).at (n+2))
      (turned false (decide (n+2 < 2 * B.M i)) (B.ψ i)) r ↔
    IsLine (n+2) (B.minority i) (π*(1-α)) ((e.conv J true fun _ => B.M i).at (n+2))
      (turned true (decide (n+2 < 2 * B.M i)) (B.ψ i)) fun k => mirror (r k) := by
  obtain ⟨a, ha, h1⟩ := turned_true (decide (n+2 < 2 * B.M i)) (B.ψ i)
  constructor <;> intro h
  · have h2 := (h.alt (turned_supp (basis_supp B i) (B.M_le i) false)).same (same_conv J e false _ (n+2))
    rw [← h1, show π*(1-α) = π - π*α by ring]
    exact h2.smul a
  · have h2 := (h.alt (turned_supp (basis_supp B i) (B.M_le i) true)).same (same_conv J e true _ (n+2))
    have h3 : V (n+2) *ᵥ turned true (decide (n+2 < 2 * B.M i)) (B.ψ i) =
        a • turned false (decide (n+2 < 2 * B.M i)) (B.ψ i) := by
      rw [← h1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, V_sq, Matrix.one_mulVec]
    have h4 := h2.smul a
    simp only [h3, smul_smul, ha, one_smul, mirror_mirror] at h4
    rwa [show π - π*(1-α) = π*α by ring] at h4

#print axioms tau_of_sel
#print axioms frame_energy
#print axioms exists_basis
#print axioms sec_card
#print axioms frame_exists
#print axioms Same.prescribed
#print axioms IsLine.alt
#print axioms line_mirror
end XXZ.AnnalsGibbs.TBA.Bridge.Lines
end
