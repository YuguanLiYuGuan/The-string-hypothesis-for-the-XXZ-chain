import XXZ.PhaseThreeTangentTips
import XXZ.PhaseThreeTangentRow
import XXZ.PhaseThreePrimitiveSignals

/-! Common signs in Step 26 §3 give the endpoint data used by the
difference quotients. At an empty negative endpoint the square vanishes.
Above the last row one may instead evaluate the common limiting layer. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor.Sheet
open Comparison FusionPhysicalFrozenShift
variable {n : ℕ} {p p' : ℕ → Line n} (s : Sheet p) (s' : Sheet p')

theorem tip_eq_end (i : Fin (2*n)) (x : Line n) :
    Fused.tip s.f x (i.val+1) = endScaled s.shape i x := by
  rw [Fused.tip,endScaled,endValue,
    show H s.shape i = height s.f (i.val+1) from ShapeData.tail s.data s.total i,
    zpow_neg,zpow_natCast,div_eq_mul_inv,mul_comm]

private theorem height_eq_col (i : Fin (2*n)) :
    height s.f i.val = col s.shape i + H s.shape i := by
  rw [height_step,show col s.shape i = FusionPhysicalFrozenShift.width s.f i.val from ShapeData.column s.data s.total i,
    show H s.shape i = height s.f (i.val+1) from ShapeData.tail s.data s.total i]

theorem empty_scaled_zero (i : Fin (2*n)) (ac : 0 < height s.f i.val)
    (he : evenRow i = true) (hm : -1 ∉ s.O i) {r : ℂ}
    (hr : Tendsto (fun k => endScaled s.shape i (p k)) atTop (𝓝 r)) : r = 0 := by
  let S := {z : ℂ | Tendsto
      (fun k => (p k).q^(-(H s.shape i:ℤ)) * Fused.value (p k) (i.val+1) z) atTop
      (𝓝 (z^(2*n-H s.shape i)*(s.B i).eval z))}
  have hS : S.Infinite := Set.infinite_iff_frequently_cofinite.mpr
    (s.low i (s.live.mpr ac)).frequently
  have hh := Fused.signed_sq (B := s.B i) s.small
    (show Even (i.val+1) from Nat.even_iff.mpr (of_decide_eq_true he))
    (size_le s.area i).2 (ShapeData.parity s.data s.total i he) hS (fun _ hz => hz)
  have hsq : r^2 = (s.B i).eval (-1)/2 := tendsto_nhds_unique (hr.pow 2) hh
  have hv := congrArg (eval (-1)) (s.row i ac).factor
  simp only [G,he,ite_true,eval_mul,eval_add,eval_one,eval_X,add_neg_cancel,mul_zero] at hv
  have hz := (mul_eq_zero.mp hv.symm).resolve_left (mt (occ_eval _ _).mp hm)
  rw [hz,zero_div] at hsq
  exact Classical.byContradiction fun ne => pow_ne_zero 2 ne hsq

private theorem same_global {b : ℂ}
    (hb : Tendsto (fun i => globalValue (p i)) atTop (𝓝 b))
    (hb' : Tendsto (fun i => globalValue (p' i)) atTop (𝓝 b)) :
    ∀ᶠ i in atTop, globalValue (p i) = globalValue (p' i) := by
  have hsq : b^2 = ((4:ℂ)^n)^2 := tendsto_nhds_unique (hb.pow 2)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (global_sq (p i)).symm))
  have nb : b ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at hsq
    exact (pow_ne_zero _ (pow_ne_zero _ (by norm_num : (4:ℂ) ≠ 0))) hsq.symm
  have nbb : b+b ≠ 0 := by rw [←two_mul]; exact mul_ne_zero two_ne_zero nb
  filter_upwards [(hb.add hb').eventually_ne nbb] with i hi
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((global_sq (p i)).trans (global_sq (p' i)).symm) with h|h
  · exact h
  · exact (hi (by rw [h,neg_add_cancel])).elim

theorem endpoints {r r' : Fin (2*n) → ℂ} {b : ℂ} (ho : s.O = s'.O)
    (hr : ∀ j, evenRow j = true →
      Tendsto (fun i => endScaled s.shape j (p i)) atTop (𝓝 (r j)))
    (hr' : ∀ j, evenRow j = true →
      Tendsto (fun i => endScaled s'.shape j (p' i)) atTop (𝓝 (r' j)))
    (hb : Tendsto (fun i => globalValue (p i)) atTop (𝓝 b))
    (hb' : Tendsto (fun i => globalValue (p' i)) atTop (𝓝 b))
    (hs : ∀ j, -1 ∈ s.O j → (r j)^2 = (s.B j).eval (-1)/2)
    (sign : ∀ j, -1 ∈ s.O j → r j = r' j) : RowDiff.Endpoints p p' s.f s.b := by
  have eq : s.shape = s'.shape := funext fun j => congrArg Multiset.card (congrFun ho j)
  constructor
  · simp only [Fused.tip_zero s.total]
    exact same_global hb hb'
  intro j he
  cases j with
  | zero =>
    simp only [Fused.tip_zero s.total]
    exact ⟨b,hb,hb',fun k h => (Nat.succ_ne_zero k h.symm).elim⟩
  | succ k =>
    by_cases ac : 0 < height s.f k
    · have hk : k < 2*n := by
        by_contra! h
        exact ac.ne' (ShapeData.done s.data (s.total.trans_le h))
      let i : Fin (2*n) := ⟨k,hk⟩
      have ev : evenRow i = true := decide_eq_true (Nat.even_iff.mp he)
      have ac' : 0 < height s'.f i.val := by
        rw [s'.height_eq_col,←eq,←s.height_eq_col]
        exact ac
      have er : r i = r' i := by
        by_cases hm : -1 ∈ s.O i
        · exact sign i hm
        rw [s.empty_scaled_zero i ac ev hm (hr i ev),
          s'.empty_scaled_zero i ac' ev (by rw [←ho];exact hm) (hr' i ev)]
      refine ⟨r i,?_,?_,?_⟩
      · change Tendsto (fun t => Fused.tip s.f (p t) (i.val+1)) atTop _
        simp only [s.tip_eq_end i]
        exact hr i ev
      · change Tendsto (fun t => Fused.tip s.f (p' t) (i.val+1)) atTop _
        simp only [s.tip_eq_end i,eq,er]
        exact hr' i ev
      · intro l e h
        have hki : k = l := Nat.succ.inj e
        subst l
        intro z
        have ne := div_ne_zero ((s.row i ac).nonzero (-1) h) two_ne_zero
        rw [←hs i h,z,zero_pow (by decide : 2 ≠ 0)] at ne
        exact ne rfl
    · have hz : height s.f (k+1) = 0 := by have := height_step s.f k;omega
      have h := s.atShift_limit (k+1+1) (-1)
      have h' := s.second_limit s' ho (k+1+1) (-1)
      simp only [RowDiff.above_empty hz] at h h'
      refine ⟨_,h,h',?_⟩
      intro l e hm
      have hkl : k = l := Nat.succ.inj e
      subst l
      exact (ac (ShapeData.occupied s.data
        (Multiset.card_pos.mpr fun z => by rw [z] at hm; simp at hm))).elim

end XXZ.Step61.Fixed.Anchor.Sheet
