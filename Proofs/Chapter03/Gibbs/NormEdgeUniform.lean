import AnnalsGibbs.NormEdgeValue

noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}
open Filter Line Step61.Site.Fusion.Spin.Exchange
open scoped Topology ComplexOrder MatrixOrder
variable {b : Bool} {a t x : ℝ} {X : Type} [TopologicalSpace X] {α u y : X → ℝ}
namespace Admissible
theorem J_cont (ha : Continuous α) (hy : Continuous y) (h : ∀ z, Admissible m b (α z) (y z))
    {C : X → PairMatrix m m} (hc : Continuous C) (hu : ∀ z, IsUnit (C z)) (Z : EndSpace m) :
    Continuous fun z => J (C z) (density m b (α z)) (rad m (α z) (y z)) Z Z := by
  have hr := rad_cont m ha hy
  have hi := inv_cont hr (fun z => (h z).rad_unit)
  have hx : Continuous fun z => auxB m (auxAdj (density m b (α z)) Z) := by
    apply continuous_matrix
    intro i j
    by_cases e : i.1=j.1
    · simp only [auxB,Matrix.of_apply,e,ite_true,auxAdj,adj]
      have he (k : Fin (m+1)) : Continuous fun z => (density m b (α z) k.val : ℂ) :=
        Complex.continuous_ofReal.comp (den_cont ha h k.val (by omega))
      exact ((he j.2).div (he i.2)
        (fun z => Complex.ofReal_ne_zero.mpr (positive_weight (h z) _ (by omega)).ne')).mul
          continuous_const
    simp only [auxB,Matrix.of_apply,e,ite_false]
    exact continuous_const
  exact (hc.mul (((hx.mul hr).mul continuous_const).mul hi)).mul (inv_cont hc hu)

theorem local_U {M : ℕ} (ha : Continuous α) (_hx : Continuous u) (hy : Continuous y)
    (h : ∀ z, Admissible (M+1) b (α z) (y z)) (hne : ∀ z, u z ≠ 0) (s : X) :
    ∃ H : ℝ, ∀ᶠ z in 𝓝 s, ∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (i j c d : Fin (M+2)),
      ‖U M (anisotropy (α z)) (point (M+1) b (α z) (u z) (y z)) p i j c d‖ ≤ H := by
  let m := M+1
  obtain ⟨C,hc,hn⟩ := continuous_basis (T_cont ha hy h) (fun z => T_pos (h z))
  let F (z : X) := J (C z) (density m b (α z)) (rad m (α z) (y z))
  let Q (z : X) := Line.value m b (α z) (u z) (y z)
  have hp := (h s).value_pos (hne s)
  obtain ⟨K,hK,hk⟩ := field_near Q s (value_cont ha hy u h) (fun _ => form_smul _ _) hp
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
  have ht := (h z).site_identity (hne z) (hn z).1 (hn z).2
  have hb (Z : EndSpace m) (a l : Fin (m+1)) :
      ‖Z a l‖^2 ≤ k * (F z Z Z).trace.re := by
    apply (hz Z a l).trans_eq
    unfold F k Q Line.value form rad
    rw [J_trace (hn z).1, delta]
    ring
  exact (ht.coordinate (J_linear (hn z).1) (G (i,j)) hkop hb p c d).trans (hz' (i,j)).le

#print axioms local_U

end Admissible
end XXZ.AnnalsGibbs.Product.PassNorm
end
