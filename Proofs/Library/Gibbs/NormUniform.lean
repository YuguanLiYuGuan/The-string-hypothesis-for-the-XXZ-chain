import AnnalsGibbs.NormContinuous
import AnnalsGibbs.NormNear
import AnnalsGibbs.NormQuotDecay

/-! Lemma 3.1, operator bound in (boundK), regular hyperbolic weights.
The constant works for all site permutations in a neighbourhood. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

open Filter Line Step61.Site.Fusion.Spin.Exchange
open scoped Topology
variable {X : Type} [TopologicalSpace X] {b : Bool} {α u y : X → ℝ}

theorem J_cont (ha : Continuous α) (hy : Continuous y) (h : ∀ z, Valid m b (α z) (y z))
    {C : X → PairMatrix m m} (hc : Continuous C) (hu : ∀ z, IsUnit (C z)) (Z : EndSpace m) :
    Continuous fun z => J (C z) (density m b (α z)) (rad m (α z) (y z)) Z Z := by
  have hs := strip ha (continuous_const (y:=(1:ℝ))) hy h (fun _ => one_ne_zero)
  have hr := rad_cont m ha hy
  have hi := inv_cont hr (fun z => valid_unit (h z))
  have hx : Continuous fun z => auxB m (auxAdj (density m b (α z)) Z) := by
    apply continuous_matrix
    intro i j
    by_cases e : i.1=j.1
    · simp only [auxB,Matrix.of_apply,e,ite_true,auxAdj,adj]
      have he (k : Fin (m+1)) : Continuous fun z => (density m b (α z) k.val : ℂ) :=
        Complex.continuous_ofReal.comp (hs.weights k.val (by omega))
      exact ((he j.2).div (he i.2)
        (fun z => Complex.ofReal_ne_zero.mpr (density_pos (h z) _ (by omega)).ne')).mul
          continuous_const
    simp only [auxB,Matrix.of_apply,e,ite_false]
    exact continuous_const
  exact (hc.mul (((hx.mul hr).mul continuous_const).mul hi)).mul (inv_cont hc hu)

theorem local_U {M : ℕ} (ha : Continuous α) (hx : Continuous u) (hy : Continuous y)
    (h : ∀ z, Valid (M+1) b (α z) (y z)) (hne : ∀ z, u z ≠ 0) (s : X) :
    ∃ H : ℝ, ∀ᶠ z in 𝓝 s, ∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (i j c d : Fin (M+2)),
      ‖U M (anisotropy (α z)) (point (M+1) b (α z) (u z) (y z)) p i j c d‖ ≤ H := by
  let m := M+1
  have hs := strip ha hx hy h hne
  obtain ⟨C,hc,hn⟩ := continuous_basis (T_cont ha hy h) (fun z => T_pos (h z))
  let F (z : X) := J (C z) (density m b (α z)) (rad m (α z) (y z))
  let Q (z : X) := Line.value m b (α z) (u z) (y z)
  have hp (G : EndSpace m) (hG : G ≠ 0) : 0 < Q s G :=
    (hs.identity s).positive (hs.regular s) (hs.pure s) (hs.first_ne s)
      (nonnegative (h s) (hne s)) hG
  obtain ⟨K,hK,hk⟩ := field_near Q s hs.continuous (fun _ => form_smul _ _) hp
  let k := K / ((m:ℝ)+1)
  have hkop : 0 ≤ k := by unfold k;positivity
  let G (q : Fin (M+2) × Fin (M+2)) : EndSpace m := Matrix.single q.1 q.2 1
  let r (q : Fin (M+2) × Fin (M+2)) (z : X) :=
    Real.sqrt (k * (Fintype.card (DoubleIndex m m) * ‖F z (G q) (G q)‖))
  have hr (q) : Continuous (r q) :=
    (continuous_const.mul (continuous_const.mul
      (J_cont ha hy h hc (fun z => (hn z).1) (G q)).norm)).sqrt
  obtain ⟨B,hB⟩ := (Set.finite_range (fun q => r q s)).bddAbove
  have hi (q) : ∀ᶠ z in 𝓝 s, r q z < B+1 :=
    (hr q).continuousAt.eventually (gt_mem_nhds
      (lt_add_of_le_of_pos (hB (Set.mem_range_self q)) one_pos))
  refine ⟨B+1,?_⟩
  filter_upwards [hk,eventually_all.mpr hi] with z hz hz' n p i j c d
  have hC := metric_of_fixes (T_fixes (h z) _ (hne z)) (hn z).1 (hn z).2
  have ht := hC.identity (valid_unit (h z)) (hs.nonzero z) (hs.pure z) (hs.second_ne z)
    (by rw [delta]; rfl) (hs.balance z) (hs.mirror z)
  have hb (Z : EndSpace m) (a l : Fin (m+1)) :
      ‖Z a l‖^2 ≤ k * (F z Z Z).trace.re := by
    apply (hz Z a l).trans_eq
    unfold F k Q Line.value form rad
    rw [J_trace (hn z).1, delta]
    ring
  exact (ht.coordinate (J_linear (hn z).1) (G (i,j)) hkop hb p c d).trans (hz' (i,j)).le

theorem operator_local {M : ℕ} (ha : Continuous α) (hx : Continuous u) (hy : Continuous y)
    (h : ∀ z, Valid (M+1) b (α z) (y z)) (hne : ∀ z, u z ≠ 0) (s : X) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 s, ∀ (n : ℕ) (p : Equiv.Perm (Fin n))
      (i j r v : Fin (M+2)) (k l : Index M),
      let η := anisotropy (α z)
      let w := point (M+1) b (α z) (u z) (y z)
      ‖U M η w p i j r v‖ + ‖entry M η w p k l‖ ≤ B := by
  obtain ⟨_,hb⟩ := local_U ha hx hy h hne s
  exact local_U_W ha hx hy h hne s hb

#print axioms J_cont
#print axioms local_U
#print axioms operator_local
end XXZ.AnnalsGibbs.Product.PassNorm
end
