import AnnalsGibbs.ClaudeTBAApprox
import AnnalsGibbs.ClaudeTBALemma45
import Mathlib.NumberTheory.Real.Irrational

/-!
The solution of (planeNL) for every α in (0, 1/2], with a finite or an infinite table.  The
functions l - l⁰, T, H are elements of L¹ ∩ C_b with the bounds of Lemma 4.5.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {N : ℕ∞}

/-! ### The number of rows -/

theorem row_d_nonneg (h : α ≤ 1/2) (j : ℕ) : 0 ≤ (row α j).d := by
  rcases j with _ | j
  · exact (row_zero_d h).le
  · rw [row_succ h, Step.next_d]; exact abs_nonneg _

/-- The number J* of rows: the first j ≥ 1 with d_j = 0, or ∞. -/
def len (α : ℝ) : ℕ∞ :=
  if h : ∃ j : ℕ, 1 ≤ j ∧ (row α j).d = 0 then ((Nat.find h : ℕ) : ℕ∞) else ⊤

theorem isLen_len (h0 : 0 < α) (h : α ≤ 1/2) : IsLen α (len α) := by
  unfold len
  split_ifs with hj
  · have h1 := Nat.find_spec hj
    refine ⟨h0, h, fun j h2 h3 => ?_, fun J hJ => ?_⟩
    · have h4 : j < Nat.find hj := by exact_mod_cast h3
      have h5 := Nat.find_min hj h4
      exact lt_of_le_of_ne (row_d_nonneg h j) (fun e => h5 ⟨h2, e.symm⟩)
    · have : Nat.find hj = J := by exact_mod_cast hJ
      rw [← this]; exact h1
  · exact ⟨h0, h, fun j h2 _ => lt_of_le_of_ne (row_d_nonneg h j) fun e => hj ⟨j, h2, e.symm⟩,
      fun J hJ => absurd hJ.symm (ENat.natCast_ne_top J)⟩

theorem IsLen.le_of (h : IsLen α N) {N' : ℕ∞} (h' : IsLen α N') : N' ≤ N := by
  by_contra hne
  have h1 : N < N' := not_le.1 hne
  obtain ⟨J, rfl⟩ : ∃ J : ℕ, (J:ℕ∞) = N := ENat.ne_top_iff_exists.1 h1.ne_top
  have h2 := h.last J rfl
  exact (h'.d_pos J h2.1 h1).ne' h2.2

theorem IsLen.eq_len (h : IsLen α N) : N = len α :=
  le_antisymm ((isLen_len h.pos h.le_half).le_of h) (h.le_of (isLen_len h.pos h.le_half))

/-- The table is infinite exactly for irrational α. -/
theorem len_eq_top_iff (h0 : 0 < α) (h : α ≤ 1/2) : len α = ⊤ ↔ Irrational α := by
  constructor
  · intro ht hq
    obtain ⟨q, rfl⟩ := hq
    have hq0 : 0 < q := by exact_mod_cast h0
    have e : (q:ℝ) = (q.num.toNat : ℝ) / q.den := by
      have h1 : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by
        rw [Int.toNat_of_nonneg (Rat.num_pos.2 hq0).le]
      have h2 : ((q.num.toNat : ℤ) : ℝ) = (q.num.toNat : ℝ) := Int.cast_natCast _
      rw [← h2, h1]
      exact_mod_cast (Rat.num_div_den q).symm
    obtain ⟨J, hJ⟩ := exists_complete (α := (q:ℝ)) q.num.toNat q.den q.den_pos e h0 h
    rw [← hJ.isLen.eq_len] at ht
    exact ENat.natCast_ne_top J ht
  · intro hi
    by_contra hne
    obtain ⟨J, hJ⟩ := ENat.ne_top_iff_exists.1 hne
    have h1 : IsLen α J := by rw [hJ]; exact isLen_len h0 h
    obtain ⟨_, p, hp, _⟩ := h1.complete.rational
    refine hi ⟨p / ((row α J).u + (row α J).v : ℕ), Eq.trans ?_ hp.symm⟩
    push_cast; rfl

theorem inf_of_irrational (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) : IsLen α ⊤ := by
  have := isLen_len h0 h
  rwa [(len_eq_top_iff h0 h).2 hi] at this

/-! ### The solution -/

/-- The properties of the solution w = l - l⁰, Y = h - h⁰, R = Σ H. -/
structure IsSolC (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ)
    (S : (ℕ → ℝ →ᵇ ℝ) × (ℕ → ℝ →ᵇ ℝ) × (ℕ → ℝ →ᵇ ℝ)) : Prop where
  sol : ∀ t : ℕ, (t:ℕ∞) ≤ len α → RSol α (len α) b z t S.1 S.2.1 S.2.2
  bd : ∀ t : ℕ, (t:ℕ∞) ≤ len α → RBd h0 h (len α) b t S.1 S.2.2
  Y_le : ∀ i, ‖S.2.1 i‖ ≤ bdD α b
  R_le : ∀ i, ‖S.2.2 i‖ ≤ bdD α b
  w0 : S.1 0 = 0
  out : ∀ i : ℕ, len α < i → S.1 i = 0 ∧ S.2.1 i = 0 ∧ S.2.2 i = 0

theorem exists_solC (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) : ∃ S, IsSolC h0 h b z S := by
  obtain ⟨w, Y, R, h1, h2, h3, h4, h5, h6⟩ := (isLen_len h0 h).exists_rsol b z
  exact ⟨(w, Y, R), h1, h2, h3, h4, h5, h6⟩

/-- w = l - l⁰, Y = h - h⁰ and R = Σ H as bounded continuous functions. -/
def solC (α b z : ℝ) : (ℕ → ℝ →ᵇ ℝ) × (ℕ → ℝ →ᵇ ℝ) × (ℕ → ℝ →ᵇ ℝ) :=
  if h : 0 < α ∧ α ≤ 1/2 then (exists_solC h.1 h.2 b z).choose else 0

theorem solC_spec (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) : IsSolC h0 h b z (solC α b z) := by
  unfold solC
  rw [dite_eq_left ⟨h0, h⟩]
  exact (exists_solC h0 h b z).choose_spec

/-- A bounded continuous function as an element of L¹ ∩ C_b, zero if it is not integrable. -/
def BInt.of (f : ℝ →ᵇ ℝ) : BInt := if h : Integrable f then BInt.mk f h else 0

theorem BInt.of_fn {f : ℝ →ᵇ ℝ} (h : Integrable f) : (BInt.of f).fn = f := by
  unfold BInt.of; rw [dite_eq_left h]; rfl

theorem integrable_of_le {f : ℝ →ᵇ ℝ} {g : BInt} {c : ℝ} (h : ∀ x, |f x| ≤ c * g.fn x) :
    Integrable f :=
  Integrable.mono' (g := fun x => c * g.fn x) (g.integrable.const_mul c)
    (map_continuous f).aestronglyMeasurable (Eventually.of_forall h)

/-- l_j - l_j⁰. -/
def dev (α b z : ℝ) (j : ℕ) : BInt := BInt.of ((solC α b z).1 j)

/-- T_j as a bounded continuous function. -/
def totB (α b z : ℝ) (j : ℕ) : ℝ →ᵇ ℝ :=
  if 1 ≤ j ∧ (j:ℕ∞) ≤ len α then
    inA α 1 j + (row α j).σ • KB α (len α) (solC α b z).2.2 j else 0

/-- T_j. -/
def tot (α b z : ℝ) (j : ℕ) : BInt := BInt.of (totB α b z j)

/-- H_j. -/
def hole (α b z : ℝ) (j : ℕ) : BInt := BInt.of ((row α j).σ • (solC α b z).2.2 j)

theorem cvB_nonneg {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℝ →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ cvB ν f x := integral_nonneg fun y => hf (x - y)

section
variable (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ)
include h0 h

theorem dev_fn (j : ℕ) : (dev α b z j).fn = (solC α b z).1 j := by
  refine BInt.of_fn ?_
  have hs := solC_spec h0 h b z
  by_cases hj : 1 ≤ j ∧ (j:ℕ∞) ≤ len α
  · exact integrable_of_le (g := mj h0 h j) ((hs.bd j hj.2).w_le j hj.1 le_rfl)
  · have e : (solC α b z).1 j = 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | h1
      · exact hs.w0
      · exact (hs.out j (not_le.1 fun h2 => hj ⟨h1, h2⟩)).1
    rw [e]; exact integrable_zero _ _ _

theorem hole_fn (j : ℕ) : (hole α b z j).fn = (row α j).σ • (solC α b z).2.2 j := by
  refine BInt.of_fn ?_
  have hs := solC_spec h0 h b z
  by_cases hj : 1 ≤ j ∧ (j:ℕ∞) ≤ len α
  · refine integrable_of_le (g := mj h0 h j) (c := 1) fun x => ?_
    have h1 := (hs.bd j hj.2).R_nonneg j hj.1 le_rfl x
    have h2 := (hs.bd j hj.2).R_le j hj.1 le_rfl x
    change |(row α j).σ * (solC α b z).2.2 j x| ≤ _
    rw [abs_of_nonneg h1, one_mul]; exact h2
  · have e : (solC α b z).2.2 j = 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | h1
      · exact (hs.sol 0 (by simp)).R0
      · exact (hs.out j (not_le.1 fun h2 => hj ⟨h1, h2⟩)).2.2
    rw [e, smul_zero]; exact integrable_zero _ _ _

omit h in
theorem totB_apply {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) (x : ℝ) : totB α b z j x =
    (if j = 1 then sP α x else 0) + (row α j).σ * KB α (len α) (solC α b z).2.2 j x := by
  unfold totB
  rw [ite_eq_left ⟨h1, h2⟩, add_apply, inA_apply h0, one_mul]
  rfl

theorem totB_ge {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) (x : ℝ) :
    (if j = 1 then sP α x else 0) + cvB (sM (row α j).c) (hole α b z (j-1)).fn x ≤
      totB α b z j x := by
  have h3 := ((solC_spec h0 h b z).bd j h2).T_ge j h1 le_rfl x
  rw [totB_apply h0 b z h1 h2, hole_fn h0 h, map_smul]
  exact h3

theorem hole_nonneg (j : ℕ) (x : ℝ) : 0 ≤ (hole α b z j).fn x := by
  have hs := solC_spec h0 h b z
  rw [hole_fn h0 h]
  by_cases hj : 1 ≤ j ∧ (j:ℕ∞) ≤ len α
  · exact (hs.bd j hj.2).R_nonneg j hj.1 le_rfl x
  · have e : (solC α b z).2.2 j = 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | h1
      · exact (hs.sol 0 (by simp)).R0
      · exact (hs.out j (not_le.1 fun h2 => hj ⟨h1, h2⟩)).2.2
    rw [e, smul_zero]; exact le_rfl

theorem totB_nonneg (j : ℕ) (x : ℝ) : 0 ≤ totB α b z j x := by
  by_cases hj : 1 ≤ j ∧ (j:ℕ∞) ≤ len α
  · refine le_trans ?_ (totB_ge h0 h b z hj.1 hj.2 x)
    refine add_nonneg ?_ (cvB_nonneg (hole_nonneg h0 h b z _) x)
    split_ifs
    · exact (sP_pos h0 x).le
    · exact le_rfl
  · unfold totB; rw [ite_eq_right hj]; exact le_rfl

theorem totB_le (j : ℕ) (x : ℝ) : totB α b z j x ≤ (mj h0 h j).fn x := by
  by_cases hj : 1 ≤ j ∧ (j:ℕ∞) ≤ len α
  · rw [totB_apply h0 b z hj.1 hj.2]
    exact ((solC_spec h0 h b z).bd j hj.2).T_le j hj.1 le_rfl x
  · unfold totB; rw [ite_eq_right hj]; exact BInt.nonneg_iff.1 (mj_nonneg h0 h j) x

theorem tot_fn (j : ℕ) : (tot α b z j).fn = totB α b z j := by
  refine BInt.of_fn (integrable_of_le (g := mj h0 h j) (c := 1) fun x => ?_)
  rw [abs_of_nonneg (totB_nonneg h0 h b z j x), one_mul]
  exact totB_le h0 h b z j x

theorem tot_nonneg (j : ℕ) (x : ℝ) : 0 ≤ (tot α b z j).fn x := by
  rw [tot_fn h0 h]; exact totB_nonneg h0 h b z j x

theorem tot_le (j : ℕ) (x : ℝ) : (tot α b z j).fn x ≤ (mj h0 h j).fn x := by
  rw [tot_fn h0 h]; exact totB_le h0 h b z j x

theorem hole_le (j : ℕ) (x : ℝ) : (hole α b z j).fn x ≤ (mj h0 h j).fn x := by
  have hs := solC_spec h0 h b z
  by_cases hj : 1 ≤ j ∧ (j:ℕ∞) ≤ len α
  · rw [hole_fn h0 h]; exact (hs.bd j hj.2).R_le j hj.1 le_rfl x
  · have e : (solC α b z).2.2 j = 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | h1
      · exact (hs.sol 0 (by simp)).R0
      · exact (hs.out j (not_le.1 fun h2 => hj ⟨h1, h2⟩)).2.2
    rw [hole_fn h0 h, e, smul_zero]; exact BInt.nonneg_iff.1 (mj_nonneg h0 h j) x

theorem dev_le (j : ℕ) (x : ℝ) : |(dev α b z j).fn x| ≤ |ampl α b| * (mj h0 h j).fn x := by
  have hs := solC_spec h0 h b z
  rw [dev_fn h0 h]
  by_cases hj : 1 ≤ j ∧ (j:ℕ∞) ≤ len α
  · exact (hs.bd j hj.2).w_le j hj.1 le_rfl x
  · have e : (solC α b z).1 j = 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | h1
      · exact hs.w0
      · exact (hs.out j (not_le.1 fun h2 => hj ⟨h1, h2⟩)).1
    rw [e]
    change |(0:ℝ)| ≤ _
    rw [abs_zero]
    exact mul_nonneg (abs_nonneg _) (BInt.nonneg_iff.1 (mj_nonneg h0 h j) x)

/-- The functions l⁰ + w, T, H solve (planeNL). -/
theorem planeSol : PlaneSol α (len α) b z (fun j x => lP0 α z j + (dev α b z j).fn x)
    (fun j x => (tot α b z j).fn x) (fun j x => (hole α b z j).fn x) := by
  have h1 := RSol.planeSol (isLen_len h0 h) (solC_spec h0 h b z).sol
  have h2 : ∀ j x, (row α j).σ * (solC α b z).2.2 j x = (hole α b z j).fn x := fun j x => by
    rw [hole_fn h0 h]; rfl
  refine ⟨fun j h3 h4 x => ?_, fun j h3 h4 x => ?_, fun j h3 h4 x => ?_⟩
  · simp only [dev_fn h0 h]
    exact h1.nl j h3 h4 x
  · have h5 := h1.lin j h3 h4 x
    simp only [h2] at h5
    rw [← h5, tot_fn h0 h, totB_apply h0 b z h3 h4]
  · have h5 := h1.hole j h3 h4 x
    rw [tot_fn h0 h, totB_apply h0 b z h3 h4, dev_fn h0 h, ← h2]
    exact h5

theorem pos_all : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → ∀ x,
    0 < (tot α b z j).fn x ∧ 0 < (hole α b z j).fn x := by
  intro j
  induction j with
  | zero => intro h1; omega
  | succ n ih =>
    intro h1 h2 x
    have key : 0 < (tot α b z (n+1)).fn x := by
      rw [tot_fn h0 h]
      refine lt_of_lt_of_le ?_ (totB_ge h0 h b z h1 h2 x)
      rw [Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact add_pos_of_pos_of_nonneg (sP_pos h0 x) (cvB_nonneg (hole_nonneg h0 h b z _) x)
      · have hc := (((isLen_len h0 h).adm h1 h2).inv (n+1) le_rfl).c_pos
        rw [ite_eq_right (by omega), ← conv_sP hc]
        refine add_pos_of_nonneg_of_pos le_rfl (conv_pos (den_sP hc) (sP_pos hc) _ ?_ x)
        exact fun y => (ih hn (le_trans (by exact_mod_cast Nat.le_succ n) h2) y).2
    refine ⟨key, ?_⟩
    rw [(planeSol h0 h b z).hole (n+1) h1 h2 x]
    exact mul_pos (qP_pos α z (n+1) _) key

theorem mj_abs_le {f : BInt} {c : ℝ} (hc : 0 ≤ c) {j : ℕ}
    (hf : ∀ x, |f.fn x| ≤ c * (mj h0 h j).fn x) : ‖f‖ ≤ c * bdC α := by
  have h1 : |f| ≤ |c • mj h0 h j| := BInt.le_iff.2 fun x => by
    rw [BInt.fn_abs, BInt.fn_abs]
    exact (hf x).trans (le_abs_self _)
  refine (norm_le_norm_of_abs_le_abs h1).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (mj_norm h0 h j) hc

theorem tot_norm (j : ℕ) : ‖tot α b z j‖ ≤ bdC α := by
  have := mj_abs_le h0 h (f := tot α b z j) zero_le_one (j := j) fun x => by
    rw [abs_of_nonneg (tot_nonneg h0 h b z j x), one_mul]; exact tot_le h0 h b z j x
  rwa [one_mul] at this

theorem hole_norm (j : ℕ) : ‖hole α b z j‖ ≤ bdC α := by
  have := mj_abs_le h0 h (f := hole α b z j) zero_le_one (j := j) fun x => by
    rw [abs_of_nonneg (hole_nonneg h0 h b z j x), one_mul]; exact hole_le h0 h b z j x
  rwa [one_mul] at this

theorem abs_ampl : |ampl α b| = 4 * π * Real.sin (π * α) * |b| := by
  have hs : 0 ≤ Real.sin (π * α) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le h0.le) (by nlinarith [Real.pi_pos])
  unfold ampl
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos (by positivity : 0 < 4*π)]; ring

theorem dev_norm (j : ℕ) : ‖dev α b z j‖ ≤ 4 * π * Real.sin (π * α) * |b| * bdC α := by
  rw [← abs_ampl h0 h]
  exact mj_abs_le h0 h (abs_nonneg _) (dev_le h0 h b z j)

end

#print axioms len_eq_top_iff
#print axioms planeSol
#print axioms pos_all
#print axioms dev_norm
end XXZ.AnnalsGibbs.TBA.Plane
end
