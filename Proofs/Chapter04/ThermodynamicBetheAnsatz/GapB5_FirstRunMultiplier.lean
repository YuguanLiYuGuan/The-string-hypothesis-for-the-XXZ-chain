import AnnalsGibbs.ClaudeTBAGap
import AnnalsGibbs.ClaudeTBAResp
import AnnalsGibbs.ClaudeTBAConv

/-!
The majorant in the proof of Lemma 4.5 (08_easyplane.tex:130-151).  Let the rows r, …, t form a run, c_* = A_r and
H_{r+i-1}^max = (C_{c_*-ic}/C_{c_*}) H_{r-1}, with H_0 = δ_0.  Then 0 < s_{c_j} * H_{j-1} ≤ T_j ≤ H_j^max/m_j at every point,
for finite and infinite tables.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical

namespace XXZ.AnnalsGibbs.TBA.Plane
variable {α : ℝ}

/-! ### Products of the probability kernels -/

/-- (C_x/C_y)(C_y/C_w) = C_x/C_w. -/
theorem kM_comp {x y w : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyw : y < w) : kM x y ∗ kM y w = kM x w := by
  refine Measure.ext_of_charFun (funext fun k => ?_)
  rw [charFun_conv, charFun_kM hx hxy, charFun_kM (hx.trans hxy.le) hyw, charFun_kM hx (hxy.trans hyw), ← Complex.ofReal_mul]
  congr 1
  have h1 := Ch_pos y k
  have h2 := Ch_pos w k
  field_simp

/-- κ_{y,x} as an element of L¹ ∩ C_b, zero if the parameters are not in the range 0 ≤ y < x. -/
def capE (y x : ℝ) : BInt := if h : 0 ≤ y ∧ y < x then (den_kap h.1 h.2).toE else 0

theorem capE_fn {y x : ℝ} (hy : 0 ≤ y) (hx : y < x) (w : ℝ) : (capE y x).fn w = kap y x w := by
  unfold capE; rw [dite_eq_left ⟨hy, hx⟩]; rfl

theorem cvE_capE {x y w : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyw : y < w) : cvE (kM x y) (capE y w) = capE x w := by
  have hy : 0 ≤ y := hx.trans hxy.le
  have h1 := conv_dens (den_kap hy hyw) (kM x y)
  rw [← kM_of hy hyw, kM_comp hx hxy hyw, kM_of hx (hxy.trans hyw)] at h1
  have h2 := dens_inj (den_kap hx (hxy.trans hyw)) ((den_kap hy hyw).mcv (kM x y)) h1
  refine BInt.ext (BoundedContinuousFunction.ext fun u => ?_)
  have e : (cvE (kM x y) (capE y w)).fn u = mcv (kM x y) (kap y w) u := by
    rw [fn_cvE, cvB_apply]
    exact integral_congr_ae (Eventually.of_forall fun v => capE_fn hy hyw _)
  rw [e, capE_fn hx (hxy.trans hyw)]
  exact (congrFun h2 u).symm

theorem cvE_kM_congr {y y' x x' : ℝ} (hy : y = y') (hx : x = x') (f : BInt) : cvE (kM y x) f = cvE (kM y' x') f := by
  subst hy; subst hx; rfl

theorem conv_kap {y x : ℝ} (hy : 0 ≤ y) (hx : y < x) (φ : ℝ →ᵇ ℝ) (w : ℝ) : conv (kap y x) φ w = cvB (kM y x) φ w := by
  rw [conv_eq (den_kap hy hx)]
  change _ = mcv (kM y x) φ w
  rw [kM_of hy hx]

/-! ### The rows of one run -/

/-- On a run starting at r one has c_j = c_r and d_j = A_r - (j-r+1) c_r. -/
theorem run_step (h : α ≤ 1/2) {r j : ℕ} (hrj : r ≤ j) (hd : ∀ i, r ≤ i → i < j → 0 < (row α i).d)
    (hr : ∀ i, r ≤ i → i < j → ¬ (row α i).sw) :
    (row α j).c = (row α r).c ∧ (row α j).d = (row α r).A - (j - r + 1 : ℝ) * (row α r).c := by
  induction j, hrj using Nat.le_induction with
  | base => refine ⟨rfl, ?_⟩; unfold Step.d; ring
  | succ j hj ih =>
    obtain ⟨h1, h2⟩ := ih (fun i a b => hd i a (by omega)) fun i a b => hr i a (by omega)
    obtain ⟨h3, -, h4⟩ := next_run h (j := j) fun h5 => hr j hj (Nat.lt_succ_self j) ⟨hd j hj (Nat.lt_succ_self j), h5⟩
    refine ⟨h3.trans h1, ?_⟩
    rw [h4, h2, h1]; push_cast; ring

/-- Every row lies in a run which ends at an interchange or at the terminal row. -/
theorem exists_end (h0 : 0 < α) (h : α ≤ 1/2) {j : ℕ} (h2 : (j:ℕ∞) ≤ len α) :
    ∃ t, j ≤ t ∧ (t:ℕ∞) ≤ len α ∧ ((row α t).sw ∨ (t:ℕ∞) = len α) := by
  have hL := isLen_len h0 h
  by_cases hN : len α = ⊤
  · have hi : Inf α := fun i hi => hL.d_pos i hi (by rw [hN]; exact ENat.natCast_lt_top i)
    obtain ⟨t, h3, h4⟩ := hi.exists_sw h0 h j
    exact ⟨t, h3, by rw [hN]; exact le_top, Or.inl h4⟩
  · obtain ⟨J, hJ⟩ := ENat.ne_top_iff_exists.1 hN
    exact ⟨J, by rw [← hJ] at h2; exact_mod_cast h2, hJ.le, Or.inr hJ⟩

section Solution
variable (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ)
include h0 h

/-- s_{c_j} * H_{j-1} with H_0 = δ_0. -/
def inpT (h0 : 0 < α) (b z : ℝ) (j : ℕ) : BInt :=
  if j = 1 then srcE h0 else cvE (sM (row α j).c) (hole α b z (j-1))

/-- κ_{d_j,A_r} * H_{r-1} with H_0 = δ_0. -/
def capT (α b z : ℝ) (r j : ℕ) : BInt :=
  if r = 1 then capE (row α j).d (row α r).A else cvE (kM (row α j).d (row α r).A) (hole α b z (r-1))

/-- The equation of T_j in L¹ ∩ C_b. -/
theorem tot_eq {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) : tot α b z j = inpT h0 b z j +
    (if (j:ℕ∞) < len α then ((row α (j+1)).σ * (row α j).σ) • cvE (sM (row α (j+1)).c) (hole α b z (j+1)) else 0) +
    (if (row α j).sw then cvE (dM (row α j).c (row α j).d) (hole α b z j) else 0) := by
  have hL := isLen_len h0 h
  have hc := hL.c_pos h1 h2
  refine BInt.ext (BoundedContinuousFunction.ext fun x => ?_)
  rw [(planeSol h0 h b z).lin j h1 h2 x, KPt_eq]
  have e1 : (inpT h0 b z j).fn x = (if j = 1 then sP α x else 0) +
      (if 2 ≤ j then 1 * conv (sP (row α j).c) (fun y => (hole α b z (j-1)).fn y) x else 0) := by
    unfold inpT
    by_cases hj : j = 1
    · subst hj
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by norm_num), add_zero, srcE_fn]
    · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_left (show 2 ≤ j by omega), zero_add, one_mul, fn_cvE, ← conv_sP hc]
  have e2 : (if (j:ℕ∞) < len α then ((row α (j+1)).σ * (row α j).σ) • cvE (sM (row α (j+1)).c) (hole α b z (j+1)) else 0 :
      BInt).fn x = if (j:ℕ∞) < len α then (row α (j+1)).σ * (row α j).σ *
        conv (sP (row α (j+1)).c) (fun y => (hole α b z (j+1)).fn y) x else 0 := by
    by_cases hj : (j:ℕ∞) < len α
    · rw [ite_eq_left hj, ite_eq_left hj, conv_sP (hL.c_pos (by omega) (hL.succ_le hj))]; rfl
    · rw [ite_eq_right hj, ite_eq_right hj]; rfl
  have e3 : (if (row α j).sw then cvE (dM (row α j).c (row α j).d) (hole α b z j) else 0 : BInt).fn x =
      if (row α j).sw then 1 * conv (dP (row α j).c (row α j).d) (fun y => (hole α b z j).fn y) x else 0 := by
    by_cases hj : (row α j).sw
    · rw [ite_eq_left hj, ite_eq_left hj, one_mul, conv_dP hc hj.1]; rfl
    · rw [ite_eq_right hj, ite_eq_right hj]; rfl
  rw [BInt.fn_add, BInt.fn_add, add_apply, add_apply, e1, e2, e3, add_assoc, add_assoc, add_assoc]

/-- H_j ≤ m_j T_j. -/
theorem hole_le_tot {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) : hole α b z j ≤ mr α j • tot α b z j :=
  BInt.le_iff.2 fun x => by
    rw [(planeSol h0 h b z).hole j h1 h2 x]
    exact mul_le_mul_of_nonneg_right (qP_mem α z j _).2.le (tot_nonneg h0 h b z j x)

theorem hole_nn (j : ℕ) : 0 ≤ hole α b z j := BInt.nonneg_iff.2 (hole_nonneg h0 h b z j)

theorem A_eq_one_run {j : ℕ} : (row α j).A = (row α j).c + (row α j).d := by unfold Step.d; ring

/-- κ = s + 𝒟 * κ in row j. -/
theorem capT_step {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) (hd : 0 < (row α j).d) :
    capT α b z j j = inpT h0 b z j + cvE (dM (row α j).c (row α j).d) (capT α b z j j) := by
  have hI := ((isLen_len h0 h).adm h1 h2).inv j le_rfl
  unfold capT inpT
  by_cases hj : j = 1
  · subst hj
    have e1 : (row α 1).d = 1 - 2*α := by change 1 - α - α = _; ring
    have e2 : capE (row α 1).d (row α 1).A = topE h0 h := by
      rw [e1]
      refine BInt.ext (BoundedContinuousFunction.ext fun x => ?_)
      rw [capE_fn (by linarith) (by change _ < 1 - α; linarith), topE_fn]; rfl
    rw [ite_eq_left rfl, ite_eq_left rfl, e2, e1]
    exact topE_eq h0 h (by linarith)
  · rw [ite_eq_right hj, ite_eq_right hj]
    have e := kM_row hI hd
    have e2 : cvE (kM (row α j).d (row α j).A) =
        cvE (sM (row α j).c) + cvE (dM (row α j).c (row α j).d) * cvE (kM (row α j).d (row α j).A) := by
      rw [← cvE_conv, ← cvE_add]
      exact repE.cv_congr e
    nth_rewrite 1 [e2]
    rfl

/-- κ_{0,c} = 2 s_c in the terminal row. -/
theorem capT_end {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) (hd : (row α j).d = 0) :
    capT α b z j j = (2:ℝ) • inpT h0 b z j := by
  have hI := ((isLen_len h0 h).adm h1 h2).inv j le_rfl
  have hA : (row α j).A = (row α j).c := sub_eq_zero.1 hd
  unfold capT inpT
  by_cases hj : j = 1
  · subst hj
    have ha : α = 1/2 := by have : 1 - α - α = 0 := hd; linarith
    rw [ite_eq_left rfl, ite_eq_left rfl, hd, hA]
    refine BInt.ext (BoundedContinuousFunction.ext fun x => ?_)
    rw [capE_fn le_rfl hI.c_pos, kap_zero hI.c_pos]
    change sP α x + sP α x = 2 * sP α x
    ring
  · rw [ite_eq_right hj, ite_eq_right hj, cvE_kM_congr hd hA]
    have e2 : cvE (kM 0 (row α j).c) = cvE (sM (row α j).c) + cvE (sM (row α j).c) := by
      rw [← cvE_add]; exact repE.cv_congr (kM_zero hI.c_pos)
    rw [e2, two_smul]; rfl

omit h0 h in
/-- A positive solution of e ≥ D e is nonnegative. -/
theorem nonneg_of_ge {D : BInt →L[ℝ] BInt} (hD : Pos D) (hn : ‖D‖ < 1) {e : BInt} (he : D e ≤ e) : 0 ≤ e := by
  have h1 : e = (e - D e) + D e := by abel
  rw [eq_geo hn h1]
  exact geo_pos hD hn _ (sub_nonneg.2 he)

/-- T_j ≤ s * H_{j-1} + 𝒟 * T_j implies T_j ≤ κ_{d_j,A_j} * H_{j-1}. -/
theorem tot_le_of {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) (hd : 0 < (row α j).d)
    (hT : tot α b z j ≤ inpT h0 b z j + cvE (dM (row α j).c (row α j).d) (tot α b z j)) : tot α b z j ≤ capT α b z j j := by
  have hc := (isLen_len h0 h).c_pos h1 h2
  have hn : ‖cvE (dM (row α j).c (row α j).d)‖ < 1 :=
    ((cvE_norm _).trans (dM_mass _ _ hc hd).le).trans_lt (by norm_num)
  refine sub_nonneg.1 (nonneg_of_ge (cvE_pos _) hn ?_)
  have e := capT_step h0 h b z h1 h2 hd
  rw [map_sub]
  nth_rewrite 2 [e]
  have h3 : inpT h0 b z j + cvE (dM (row α j).c (row α j).d) (capT α b z j j) - tot α b z j -
      (cvE (dM (row α j).c (row α j).d) (capT α b z j j) - cvE (dM (row α j).c (row α j).d) (tot α b z j)) =
        inpT h0 b z j + cvE (dM (row α j).c (row α j).d) (tot α b z j) - tot α b z j := by abel
  exact sub_nonneg.1 (h3 ▸ sub_nonneg.2 hT)

omit h0 h in
theorem mr_ord {j : ℕ} (hd : 0 < (row α j).d) : mr α j = 1 := ite_eq_right hd.ne'

/-- m_j T_j ≤ κ_{d_j,A_j} * H_{j-1} in every row. -/
theorem tot_le_row {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) : mr α j • tot α b z j ≤ capT α b z j j := by
  have hL := isLen_len h0 h
  obtain ⟨t, hjt, htN, ht⟩ := exists_end h0 h h2
  -- the last row of a run
  have hsw : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ len α → (row α i).sw → mr α i • tot α b z i ≤ capT α b z i i := fun i a1 a2 hs => by
    rw [mr_ord hs.1, one_smul]
    refine tot_le_of h0 h b z a1 a2 hs.1 ?_
    have a3 := hole_le_tot h0 h b z a1 a2
    rw [mr_ord hs.1, one_smul] at a3
    have a4 : (if (i:ℕ∞) < len α then ((row α (i+1)).σ * (row α i).σ) • cvE (sM (row α (i+1)).c) (hole α b z (i+1)) else 0 :
        BInt) ≤ 0 := by
      split_ifs with a5
      · have a6 := sg_succ (hL.adm (by omega) (hL.succ_le a5)) (Nat.lt_succ_self i)
        rw [ite_eq_left hs] at a6
        rw [a6, neg_mul, sg_sq, neg_one_smul]
        exact neg_nonpos.2 (cvE_pos _ _ (hole_nn h0 h b z _))
      · exact le_rfl
    nth_rewrite 1 [tot_eq h0 h b z a1 a2]
    rw [ite_eq_left hs]
    calc _ ≤ inpT h0 b z i + 0 + cvE (dM (row α i).c (row α i).d) (tot α b z i) :=
          add_le_add (add_le_add le_rfl a4) ((cvE_pos _).mono a3)
      _ = _ := by rw [add_zero]
  have hend : (t:ℕ∞) = len α → mr α t • tot α b z t ≤ capT α b z t t := fun e => by
    have a1 : 1 ≤ t := h1.trans hjt
    have hd := (hL.last t e.symm).2
    have hm : mr α t = 2 := ite_eq_left hd
    have hs : ¬ (row α t).sw := fun hs => hs.1.ne' hd
    rw [hm, capT_end h0 h b z a1 htN hd, tot_eq h0 h b z a1 htN, ite_eq_right hs, ite_eq_right e.not_lt, add_zero, add_zero]
  -- downward induction
  have key : ∀ n i, i + n = t → 1 ≤ i → mr α i • tot α b z i ≤ capT α b z i i := by
    intro n
    induction n with
    | zero =>
      intro i hi a1
      obtain rfl : i = t := by omega
      rcases ht with ht | ht
      · exact hsw i a1 htN ht
      · exact hend ht
    | succ n ih =>
      intro i hi a1
      have a2 : i < t := by omega
      have a2' : (i:ℕ∞) < len α := lt_of_lt_of_le (by exact_mod_cast a2) htN
      by_cases hs : (row α i).sw
      · exact hsw i a1 a2'.le hs
      · have hd := hL.d_pos i a1 a2'
        rw [mr_ord hd, one_smul]
        refine tot_le_of h0 h b z a1 a2'.le hd ?_
        have a3 := hole_le_tot h0 h b z a1 a2'.le
        rw [mr_ord hd, one_smul] at a3
        have a6 := sg_succ (hL.adm (by omega) (hL.succ_le a2')) (Nat.lt_succ_self i)
        rw [ite_eq_right hs] at a6
        have a7 : hole α b z (i+1) ≤ cvE (kM (row α (i+1)).d (row α (i+1)).A) (hole α b z i) := by
          refine (hole_le_tot h0 h b z (by omega) (hL.succ_le a2')).trans
            ((ih (i+1) (by omega) (by omega)).trans (le_of_eq ?_))
          unfold capT; rw [ite_eq_right (by omega)]; rfl
        have a8 : cvE (sM (row α (i+1)).c) (cvE (kM (row α (i+1)).d (row α (i+1)).A) (hole α b z i)) =
            cvE (dM (row α i).c (row α i).d) (hole α b z i) := by
          have e1 : sM (row α (i+1)).c ∗ kM (row α (i+1)).d (row α (i+1)).A = dM (row α i).c (row α i).d := by
            rw [row_succ h, next_dM]
          have e2 : cvE (sM (row α (i+1)).c) * cvE (kM (row α (i+1)).d (row α (i+1)).A) = cvE (dM (row α i).c (row α i).d) := by
            rw [← cvE_conv]; exact repE.cv_congr e1
          rw [← e2]; rfl
        nth_rewrite 1 [tot_eq h0 h b z a1 a2'.le]
        rw [ite_eq_right hs, ite_eq_left a2', a6, sg_sq, one_smul, add_zero]
        refine add_le_add le_rfl (((cvE_pos _).mono a7).trans ?_)
        rw [a8]
        exact (cvE_pos _).mono a3
  exact key (t - j) j (by omega) h1

/-- **The majorant of a run** (08_easyplane.tex:134-148): if the rows r, …, j belong to one run,
m_j T_j ≤ κ_{d_j,A_r} * H_{r-1} with H_0 = δ_0. -/
theorem tot_le_run {r j : ℕ} (hr1 : 1 ≤ r) (hrj : r ≤ j) (h2 : (j:ℕ∞) ≤ len α)
    (hr : ∀ i, r ≤ i → i < j → ¬ (row α i).sw) :
    mr α j • tot α b z j ≤ capT α b z r j := by
  have hL := isLen_len h0 h
  induction j, hrj using Nat.le_induction with
  | base => exact tot_le_row h0 h b z hr1 h2
  | succ j hj ih =>
    have a2 : (j:ℕ∞) < len α := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) h2
    have a1 : 1 ≤ j := hr1.trans hj
    have hs := hr j hj (Nat.lt_succ_self j)
    have hd := hL.d_pos j a1 a2
    have hI := (hL.adm (by omega) h2).inv (j+1) le_rfl
    have hIj := (hL.adm a1 a2.le).inv j le_rfl
    have hA : (row α (j+1)).A = (row α j).d := by
      rw [row_succ h, Step.next_A]; exact max_eq_right (not_lt.1 fun h5 => hs ⟨hd, h5⟩)
    have b1 : (row α (j+1)).d < (row α j).d := by
      rw [← hA]; have := hI.c_pos; unfold Step.d; linarith
    have b2 : (row α j).d < (row α r).A := by
      have h3 := A_anti (hL.adm a1 a2.le) hj le_rfl
      have := hIj.c_pos
      have h4 : (row α j).d = (row α j).A - (row α j).c := rfl
      linarith
    refine (tot_le_row h0 h b z (by omega) h2).trans ?_
    have e : capT α b z (j+1) (j+1) = cvE (kM (row α (j+1)).d (row α j).d) (hole α b z j) := by
      unfold capT; rw [ite_eq_right (by omega)]; exact cvE_kM_congr rfl hA _
    rw [e]
    have b3 := (hole_le_tot h0 h b z a1 a2.le).trans (ih a2.le fun i c1 c2 => hr i c1 (by omega))
    refine ((cvE_pos _).mono b3).trans (le_of_eq ?_)
    unfold capT
    by_cases h5 : r = 1
    · rw [ite_eq_left h5, ite_eq_left h5]
      exact cvE_capE hI.d_nonneg b1 b2
    · rw [ite_eq_right h5, ite_eq_right h5]
      have e2 : cvE (kM (row α (j+1)).d (row α j).d) * cvE (kM (row α j).d (row α r).A) =
          cvE (kM (row α (j+1)).d (row α r).A) := by
        rw [← cvE_conv]; exact repE.cv_congr (kM_comp hI.d_nonneg b1 b2)
      rw [← e2]; rfl

/-- H_j^max = (C_{d_j}/C_{A_r}) H_{r-1} for a row j of the run starting at r, with H_0 = δ_0. -/
def Hmax (α b z : ℝ) (r j : ℕ) (x : ℝ) : ℝ :=
  if r = 1 then kap (row α j).d (row α r).A x else conv (kap (row α j).d (row α r).A) (hole α b z (r-1)).fn x

theorem run_range {r j : ℕ} (hr1 : 1 ≤ r) (hrj : r ≤ j) (h2 : (j:ℕ∞) ≤ len α) :
    0 ≤ (row α j).d ∧ (row α j).d < (row α r).A := by
  have hA := (isLen_len h0 h).adm (hr1.trans hrj) h2
  have hI := hA.inv j le_rfl
  have h3 := A_anti hA hrj le_rfl
  have := hI.c_pos
  have h4 : (row α j).d = (row α j).A - (row α j).c := rfl
  exact ⟨hI.d_nonneg, by linarith⟩

theorem capT_fn {r j : ℕ} (hr1 : 1 ≤ r) (hrj : r ≤ j) (h2 : (j:ℕ∞) ≤ len α) (x : ℝ) :
    (capT α b z r j).fn x = Hmax α b z r j x := by
  obtain ⟨a1, a2⟩ := run_range h0 h hr1 hrj h2
  unfold capT Hmax
  by_cases h5 : r = 1
  · rw [ite_eq_left h5, ite_eq_left h5, capE_fn a1 a2]
  · rw [ite_eq_right h5, ite_eq_right h5, conv_kap a1 a2]; rfl

/-- **Bounds of the densities** (08_easyplane.tex:134-148): if the rows r, …, j belong to one run, then
0 < s_{c_j} * H_{j-1} ≤ T_j and m_j T_j ≤ H_j^max = (C_{d_j}/C_{A_r}) H_{r-1} at every point, with H_0 = δ_0. -/
theorem density_chain {r j : ℕ} (hr1 : 1 ≤ r) (hrj : r ≤ j) (h2 : (j:ℕ∞) ≤ len α)
    (hr : ∀ i, r ≤ i → i < j → ¬ (row α i).sw) (x : ℝ) :
    0 < (if j = 1 then sP α x else conv (sP (row α j).c) (hole α b z (j-1)).fn x) ∧
      (if j = 1 then sP α x else conv (sP (row α j).c) (hole α b z (j-1)).fn x) ≤ (tot α b z j).fn x ∧
      mr α j * (tot α b z j).fn x ≤ Hmax α b z r j x := by
  have h1 : 1 ≤ j := hr1.trans hrj
  have hc := (isLen_len h0 h).c_pos h1 h2
  refine ⟨?_, ?_, ?_⟩
  · by_cases hj : j = 1
    · rw [ite_eq_left hj]; exact sP_pos h0 x
    · rw [ite_eq_right hj]
      refine conv_pos (den_sP hc) (sP_pos hc) _ (fun y => (pos_all h0 h b z (j-1) (by omega) (le_trans ?_ h2) y).2) x
      exact_mod_cast Nat.sub_le j 1
  · have h3 := totB_ge h0 h b z h1 h2 x
    rw [tot_fn h0 h]
    refine le_trans (le_of_eq ?_) h3
    by_cases hj : j = 1
    · subst hj
      have h4 : (hole α b z (1-1)).fn = 0 := by
        rw [hole_fn h0 h, ((solC_spec h0 h b z).sol 0 (by simp)).R0, smul_zero]
      rw [ite_eq_left rfl, ite_eq_left rfl, h4, map_zero]
      exact (add_zero _).symm
    · rw [ite_eq_right hj, ite_eq_right hj, zero_add, conv_sP hc]
  · rw [← capT_fn h0 h b z hr1 hrj h2]
    exact BInt.le_iff.1 (tot_le_run h0 h b z hr1 hrj h2 hr) x

/-- The transform of the kernel of H_j^max is C_{c_*-ic}/C_{c_*} with i = j-r+1, c_* = A_r and c = c_r. -/
theorem cap_transform {r j : ℕ} (hr1 : 1 ≤ r) (hrj : r ≤ j) (h2 : (j:ℕ∞) ≤ len α)
    (hr : ∀ i, r ≤ i → i < j → ¬ (row α i).sw) (k : ℝ) :
    charFun (kM (row α j).d (row α r).A) k =
      ((Real.cosh (π * ((row α r).A - (j - r + 1 : ℝ) * (row α r).c) * k) / Real.cosh (π * (row α r).A * k) : ℝ) : ℂ) := by
  obtain ⟨a1, a2⟩ := run_range h0 h hr1 hrj h2
  have h3 := (run_step h hrj (fun i b1 b2 => (isLen_len h0 h).d_pos i (hr1.trans b1)
    (lt_of_lt_of_le (by exact_mod_cast b2) h2)) hr).2
  rw [charFun_kM a1 a2, ← h3]
  rfl

/-- The closed form of the iterated majorant on a run: M_j = (C_{d_j}/C_{A_r}) M_{r-1} for r ≥ 2. -/
theorem mj_run {r j : ℕ} (hr1 : 2 ≤ r) (hrj : r ≤ j) (h2 : (j:ℕ∞) ≤ len α) (hr : ∀ i, r ≤ i → i < j → ¬ (row α i).sw) :
    mj h0 h j = cvE (kM (row α j).d (row α r).A) (mj h0 h (r-1)) := by
  have hL := isLen_len h0 h
  have hone : ∀ i, 2 ≤ i → mj h0 h i = cvE (kM (row α i).d (row α i).A) (mj h0 h (i-1)) := fun i hi => by
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
    rfl
  induction j, hrj using Nat.le_induction with
  | base => exact hone r hr1
  | succ j hj ih =>
    have a2 : (j:ℕ∞) < len α := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) h2
    have hs := hr j hj (Nat.lt_succ_self j)
    have hd := hL.d_pos j (by omega) a2
    have hI := (hL.adm (by omega) h2).inv (j+1) le_rfl
    have hA : (row α (j+1)).A = (row α j).d := by
      rw [row_succ h, Step.next_A]; exact max_eq_right (not_lt.1 fun h5 => hs ⟨hd, h5⟩)
    have b1 : (row α (j+1)).d < (row α j).d := by
      rw [← hA]; have := hI.c_pos; unfold Step.d; linarith
    have b2 := (run_range h0 h (by omega) hj a2.le).2
    rw [hone (j+1) (by omega), Nat.add_sub_cancel, ih a2.le fun i c1 c2 => hr i c1 (by omega), cvE_kM_congr rfl hA]
    have e2 : cvE (kM (row α (j+1)).d (row α j).d) * cvE (kM (row α j).d (row α r).A) =
        cvE (kM (row α (j+1)).d (row α r).A) := by
      rw [← cvE_conv]; exact repE.cv_congr (kM_comp hI.d_nonneg b1 b2)
    rw [← e2]; rfl

/-- m_j T_j ≤ M_j for the iterated majorant. -/
theorem tot_le_mj {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) (x : ℝ) :
    mr α j * (tot α b z j).fn x ≤ (mj h0 h j).fn x := by
  refine (BInt.le_iff.1 (tot_le_row h0 h b z h1 h2) x).trans (BInt.le_iff.1 ?_ x)
  unfold capT
  by_cases hj : j = 1
  · subst hj
    rw [ite_eq_left rfl]
    refine le_of_eq (BInt.ext (BoundedContinuousFunction.ext fun y => ?_))
    obtain ⟨a1, a2⟩ := run_range h0 h le_rfl le_rfl h2
    rw [capE_fn a1 a2]
    change kap (1 - α - α) (1 - α) y = (topE h0 h).fn y
    rw [topE_fn]
    congr 1
    ring
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
    rw [ite_eq_right hj]
    exact (cvE_pos _).mono (BInt.le_iff.2 (hole_le h0 h b z (n+1)))

omit h0 h in
/-- C_{x-y}/C_x ≤ 2 e^{-πy|k|} for 0 ≤ y ≤ x. -/
theorem ratio_le {x y : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) (k : ℝ) :
    Real.cosh (π * (x - y) * k) / Real.cosh (π * x * k) ≤ 2 * Real.exp (-(π * y * |k|)) := by
  have hpi := Real.pi_pos
  have h1 : Real.cosh (π * (x - y) * k) ≤ Real.exp (π * (x - y) * |k|) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_nonneg (mul_nonneg hpi.le (sub_nonneg.2 hx)), Real.cosh_eq]
    have h2 : 0 ≤ π * (x - y) * |k| := mul_nonneg (mul_nonneg hpi.le (sub_nonneg.2 hx)) (abs_nonneg _)
    have h3 := Real.exp_le_exp.2 (by linarith : -(π * (x - y) * |k|) ≤ π * (x - y) * |k|)
    linarith
  have h2 : Real.exp (π * x * |k|) / 2 ≤ Real.cosh (π * x * k) := by
    rw [← Real.cosh_abs (π * x * k), abs_mul, abs_of_nonneg (mul_nonneg hpi.le (hy.trans hx)), Real.cosh_eq]
    have := Real.exp_pos (-(π * x * |k|))
    linarith
  rw [div_le_iff₀ (Real.cosh_pos _)]
  calc _ ≤ Real.exp (π * (x - y) * |k|) := h1
    _ = 2 * Real.exp (-(π * y * |k|)) * (Real.exp (π * x * |k|) / 2) := by
        have : π * (x - y) * |k| = -(π * y * |k|) + π * x * |k| := by ring
        rw [this, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Multipliers of the first run** (08_easyplane.tex:149): 0 < C_{1-α-iα}/C_{1-α} ≤ 2 e^{-πα|k|} in every row i of the
first run. -/
theorem first_run_multiplier {i : ℕ} (h1 : 1 ≤ i) (h2 : (i:ℕ∞) ≤ len α) (hr : ∀ j, 1 ≤ j → j < i → ¬ (row α j).sw) (k : ℝ) :
    (row α i).d = 1 - α - i * α ∧ 0 < Real.cosh (π * (row α i).d * k) / Real.cosh (π * (1 - α) * k) ∧
      Real.cosh (π * (row α i).d * k) / Real.cosh (π * (1 - α) * k) ≤ 2 * Real.exp (-(π * α * |k|)) := by
  have hL := isLen_len h0 h
  have h3 := (run_step h h1 (fun j b1 b2 => hL.d_pos j b1 (lt_of_lt_of_le (by exact_mod_cast b2) h2)) hr).2
  have hd : (row α i).d = 1 - α - i * α := by
    rw [h3]
    change 1 - α - ((i:ℝ) - ((1:ℕ):ℝ) + 1) * α = _
    push_cast; ring
  have hd0 := (run_range h0 h le_rfl h1 h2).1
  rw [hd] at hd0
  have hi : (1:ℝ) ≤ i := by exact_mod_cast h1
  have hia : α ≤ i * α := le_mul_of_one_le_left h0.le hi
  refine ⟨hd, by positivity, ?_⟩
  rw [hd]
  refine (ratio_le (by linarith) (by linarith) k).trans ?_
  have hpi := Real.pi_pos
  have : π * α * |k| ≤ π * (i * α) * |k| := by gcongr
  have h5 := Real.exp_le_exp.2 (neg_le_neg this)
  linarith

end Solution

#print axioms density_chain
#print axioms cap_transform
#print axioms mj_run
#print axioms tot_le_mj
#print axioms first_run_multiplier
end XXZ.AnnalsGibbs.TBA.Plane
end
