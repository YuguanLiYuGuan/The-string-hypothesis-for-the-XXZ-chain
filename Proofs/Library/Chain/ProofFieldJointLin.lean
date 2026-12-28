import Bridge.AxisSplitThm

/-! Rational weight. Continuity of a finite differentiated pass and
uniform decay of its quotient on compact parameter sets. -/
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open AnnalsGibbs
open Matrix Finset Product StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion hiding Aux
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.Exchange (ordered ordered_entry blocks Outside)
open StringsIX.Resonance.Opp (chainK path line path_length path_join chainK_nil chainK_cons Aux)
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (Both)
set_option maxHeartbeats 1000000

namespace LinearWeight

/-- Extend the two continuity statements of reg_localF to each finite word. -/
theorem reg_chain {V : Set ℂ} {φ : ℂ → ℂ} {M : ℕ} {η : ℂ}
    (hφ : ∀ v, AnalyticAt ℂ φ v) (hg : ∀ u ∈ V, scalarF φ M η u ≠ 0)
    (w : List Model.Letter) (i j : Aux M) :
    Reg V fun u s => chainK (localF φ M η u) w s i j := by
  induction w generalizing i j with
  | nil =>
    simp only [chainK_nil]
    exact Reg.const continuousOn_const
  | cons a w ih =>
    simp only [chainK_cons,Matrix.mul_apply]
    exact Reg.sum _ fun k _ => (ih i k).mul (reg_localF hφ hg a k j)

theorem derR_continuous {T : Type} [TopologicalSpace T] {M : ℕ} {u : T → ℂ}
    (hu : Continuous u) (h0 : ∀ s, (u s).re ≠ 0) (n : ℕ) (i j : Aux M) :
    Continuous fun s => derR (localF id M Complex.I (u s)) n false i j := by
  apply continuous_matrix
  intro x y
  exact (reg_chain (V:={u : ℂ | u.re ≠ 0}) (φ:=id) (η:=Complex.I) (fun _ => analyticAt_id)
    (fun _ hv => scalar_rat_ne M hv) (path false x y) i j).der.comp_continuous hu h0

end LinearWeight

section
variable {T : Type} [TopologicalSpace T] [CompactSpace T] {x y b z Δ : T → ℝ}

theorem res_decay_compact (M : ℕ) (cx : Continuous x) (cy : Continuous y)
    (hx : ∀ s, x s ≠ 0) (hy : ∀ s, |y s| < 1)
    (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ) :
    ∃ W g : ℝ, 0 < W ∧ 0 < g ∧ ∀ s n i j, Both (rootAt (b s) (z s) (Δ s))
      (resR (localF id (M+1) Complex.I (Product.Rational.pt (M+1) (x s) (y s)))
        (lineF id (M+1) Complex.I) (dualF id (M+1) Complex.I) n i j) (W * Real.exp (-g*n)) := by
  obtain ⟨C,hρ⟩ := Gibbs.Bond.free_actual hb hz hΔ
  obtain ⟨W,g,hW,hg,hw⟩ := Product.Rational.compact_decay (M:=M) cx cy hy hx hρ
  have o : Nonempty (ScalarQuotient.Coord (M+1)) := ⟨⟨(1,0),fun h => one_ne_zero (congrArg Prod.fst h)⟩⟩
  let c (i j : Aux (M+1)) (l k : ScalarQuotient.Coord (M+1)) : ℂ :=
    ampF id (M+1) Complex.I i.2.rev.val / ampF id (M+1) Complex.I j.2.rev.val * ScalarQuotient.unit l i.1 i.2.rev *
      ScalarQuotient.coords (M+1) (Matrix.single j.1 j.2.rev 1) k
  obtain ⟨J,hJ⟩ := (Set.finite_range (fun p : (Aux (M+1) × Aux (M+1)) ×
    ScalarQuotient.Coord (M+1) × ScalarQuotient.Coord (M+1) => ‖c p.1.1 p.1.2 p.2.1 p.2.2‖)).bddAbove
  obtain ⟨E,hE⟩ := (Set.finite_range (fun i : Aux (M+1) => ‖lineF id (M+1) Complex.I i‖ + ‖dualF id (M+1) Complex.I i‖)).bddAbove
  have hc' (i j l k) : ‖c i j l k‖ ≤ |J| := (hJ (Set.mem_range_self ((i,j),l,k))).trans (le_abs_self J)
  have he (i : Aux (M+1)) : ‖lineF id (M+1) Complex.I i‖ ≤ |E| :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hE (Set.mem_range_self i))).trans (le_abs_self E)
  have hf (i : Aux (M+1)) : ‖dualF id (M+1) Complex.I i‖ ≤ |E| :=
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (hE (Set.mem_range_self i))).trans (le_abs_self E)
  let q : ℝ := Fintype.card (ScalarQuotient.Coord (M+1))
  let a : ℝ := Fintype.card (Aux (M+1))
  let V := q * (q * (|J| * W))
  refine ⟨V + |E| * (a * (|E| * V)) + 1,g,by positivity,hg,?_⟩
  intro s n i j
  have hu : (Product.Rational.pt (M+1) (x s) (y s)).re ≠ 0 := by
    rw [pt_re]
    exact div_ne_zero (hx s) two_ne_zero
  have h1 (i j : Aux (M+1)) : StringsIX.Resonance.Opp.Both (rootAt (b s) (z s) (Δ s))
      (offR M (Product.Rational.pt (M+1) (x s) (y s)) n false i j) (V * Real.exp (-g*n)) := by
    refine (StringsIX.Resonance.Opp.Both.sum fun l => StringsIX.Resonance.Opp.Both.sum fun k =>
      (StringsIX.Resonance.Opp.Both.of_add (hw s s n false l k)).scale (hc' i j l k)).le (le_of_eq ?_)
    simp only [V]
    ring
  rw [resR_split hu]
  refine ((h1 i j).minus ((StringsIX.Resonance.Opp.Both.sum fun k => (h1 k j).scale (hf k)).scale (he i))).le ?_
  have h2 : V * Real.exp (-g*n) + |E| * ((Fintype.card (Aux (M+1)):ℝ) * (|E| * (V * Real.exp (-g*n)))) =
      (V + |E| * (a * (|E| * V))) * Real.exp (-g*n) := by
    simp only [a]
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

end

#print axioms LinearWeight.derR_continuous
#print axioms res_decay_compact
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end
