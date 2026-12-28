import AnnalsGibbs.DVIIILinear
import AnnalsGibbs.DVIIIRatBlocks

/-! Use the same coordinate argument as DVIIIOperator after replacing
the auxiliary matrices by their linear-weight versions. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.L2Operator
open Step61.Site.Fusion
open Step61.Site.Fusion.Spin (spinLift EndSpace)
open Step61.Site.Fusion.Spin.Exchange
open Step61.Site.Fusion.Spin.MetricForm hiding Balance Mirror adj_action adj_L adj_inverse
open PassNorm (J_trace J_linear inv_cont continuous_basis field_near)
set_option maxHeartbeats 1100000

variable {m : ℕ} {η v w : ℂ} {R C : PairMatrix m m} {ε : ℂ} {ρ : ℕ → ℝ}



open scoped ComplexOrder MatrixOrder
variable {t x : ℝ} {X : Type} [TopologicalSpace X] {y u : X → ℝ}

theorem site_identity (h : |t| < 1) (hx : x ≠ 0)
    (hF : fixes m I (pt m x t) (pt m x (-t)) (metricPair m t))
    {C : PairMatrix m m} (hu : IsUnit C) (he : C * metricPair m t * Cᴴ = 1) :
    Identity I (pt m x t) (PassNorm.J C (den m) (restricted m 0 (t*I)))
      (part (lifted C I (pt m x t) (pt m x (-t)))) := by
  have hw : (pt m x (-t) + I).re ≠ 0 := by simp [pt,hx]
  have h₀ := rll m (pt m x t + I) hw
  rw [add_sub_add_right_eq_sub,delta] at h₀
  exact (metric_of_fixes hF hu he).identity (invertible m h) ((pt_shifts m (-t) hx).scalar_ne m)
    h₀ (balance m) (mirror_pt m x t)

theorem conjugate_cont (hy : Continuous y) (h : ∀ z, |y z| < 1)
    {C : X → PairMatrix m m} (hc : Continuous C) (hu : ∀ z, IsUnit (C z)) (Z : EndSpace m) :
    Continuous fun z => PassNorm.J (C z) (den m) (restricted m 0 (y z*I)) Z Z := by
  have hr : Continuous fun z => restricted m 0 (y z*I) :=
    (restricted_arg_cont m).comp ((continuous_ofReal.comp hy).mul continuous_const)
  have hi := inv_cont hr (fun z => invertible m (h z))
  exact (hc.mul (((continuous_const.mul hr).mul continuous_const).mul hi)).mul (inv_cont hc hu)

theorem local_bound {M : ℕ} (_hx : Continuous u) (hy : Continuous y)
    (h : ∀ z, |y z| < 1) (hne : ∀ z, u z ≠ 0) (s : X)
    (hcP : Continuous fun z => metricPair (M+1) (y z))
    (hpP : ∀ z, (metricPair (M+1) (y z)).PosDef)
    (hF : ∀ z, fixes (M+1) I (pt (M+1) (u z) (y z)) (pt (M+1) (u z) (-y z))
      (metricPair (M+1) (y z))) :
    ∃ H : ℝ, ∀ᶠ z in 𝓝 s, ∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (i j c d : Fin (M+2)),
      ‖U M I (pt (M+1) (u z) (y z)) p i j c d‖ ≤ H := by
  let m := M+1
  obtain ⟨C,hc,hn⟩ := continuous_basis hcP hpP
  let F (z : X) := PassNorm.J (C z) (den m) (restricted m 0 (y z*I))
  let Q (z : X) := value m (y z)
  have hp := value_positive m (h s) (hne s)
  obtain ⟨K,hK,hk⟩ := field_near Q s (value_cont m hy h) (fun _ => form_smul _ _) hp
  let k := K / ((m:ℝ)+1)
  have hkop : 0 ≤ k := by unfold k;positivity
  let G (q : Fin (M+2) × Fin (M+2)) : EndSpace m := Matrix.single q.1 q.2 1
  let r (q : Fin (M+2) × Fin (M+2)) (z : X) :=
    Real.sqrt (k * (Fintype.card (DoubleIndex m m) * ‖F z (G q) (G q)‖))
  have hr (q) : Continuous (r q) :=
    (continuous_const.mul (continuous_const.mul
      (conjugate_cont hy h hc (fun z => (hn z).1) (G q)).norm)).sqrt
  obtain ⟨B,hB⟩ := (Set.finite_range (fun q => r q s)).bddAbove
  have hi (q) : ∀ᶠ z in 𝓝 s, r q z < B+1 :=
    (hr q).continuousAt.eventually (gt_mem_nhds
      (lt_add_of_le_of_pos (hB (Set.mem_range_self q)) one_pos))
  refine ⟨B+1,?_⟩
  filter_upwards [hk,eventually_all.mpr hi] with z hz hz' n p i j c d
  have ht := site_identity (m:=m) (h z) (hne z) (hF z) (hn z).1 (hn z).2
  have hb (Z : EndSpace m) (a l : Fin (m+1)) :
      ‖Z a l‖^2 ≤ k * (F z Z Z).trace.re := by
    apply (hz Z a l).trans_eq
    unfold F k Q value form
    rw [J_trace (hn z).1]
    ring
  exact (ht.coordinate (J_linear (hn z).1) (G (i,j)) hkop hb p c d).trans (hz' (i,j)).le

#print axioms site_identity
#print axioms conjugate_cont
#print axioms local_bound
end XXZ.AnnalsGibbs.Product.Rational
end
