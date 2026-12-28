import AFSingle

/- annals_final, Proposition 3.10(ii). Reduce a SINGLE block on constant
   coordinate vectors before composing with the moving site parameter.
   Uses group_reduced and the trace computation of StepsColMatrix. -/
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1900000
noncomputable section
open Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open StringsIX StringsIX.QtmClose
open Distinct (phi)
open Distinct.ColumnTrace
open XXZ.Bethe
open Step61.Site.Fusion (Aux)
open Step61.Site.Fusion.Spin (slot inc Space)
open StringsIX.QtmClose.Expansion
open AxisPair ExtraAxis
open Column (Qs Qs_add Qs_zero)
local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity
variable {J : Type} (m : J → ℕ) [DecidableEq J] {W : Q.Weights}


variable [Fintype J] {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {U : Set P}

theorem blocks_joint (hW : Physical W) (hw : W.s W.η ≠ 0) (hm : ∀ j, 0 < m j)
    (M : ℕ) (ξ : P → J → ℂ) (y : P → ℂ) (e : P → ℕ → Vector m)
    (hξ : ∀ j, AnalyticOnNhd ℂ (fun p => ξ p j) U) (hy : AnalyticOnNhd ℂ y U)
    (he : ∀ k X, AnalyticOnNhd ℂ (fun p => e p k X) U) (a : List J) :
    ∃ g : P → ℕ → Vector m, (∀ k X, AnalyticOnNhd ℂ (fun p => g p k X) U) ∧
      ∀ p, ∀ k ≤ M, ∀ x, ordered W.s M W.η (shifted W (expand m W.η (ξ p)) M (y p))
        (blocks m a) (fun k => lift m (e p k)) k x =
          (a.map fun j => Qs (phi W) W.η (m j - M) (ξ p j - y p)).prod * lift m (g p k) x := by
  induction a with
  | nil => exact ⟨e, he, fun p k _ x => by simp [ordered, blocks]⟩
  | cons j a ih =>
    obtain ⟨g,hg,H⟩ := ih
    obtain ⟨g', hg', H'⟩ := single_site_joint m hW hw (hm j) M ξ y g (hξ j) hy hg
    refine ⟨g', hg', fun p k hk x => ?_⟩
    let v := shifted W (expand m W.η (ξ p)) M (y p)
    have h2 : ordered W.s M W.η v (blocks m (j :: a)) (fun k => lift m (e p k)) =
        ordered W.s M W.η v (sites m j)
          (ordered W.s M W.η v (blocks m a) (fun k => lift m (e p k))) := by
      rw [blocks_cons]; exact List.foldr_append
    rw [h2, ordered_congr (H p) _ _ k hk x, ordered_smul, H' p k hk x, List.map_cons, List.prod_cons]
    ring

theorem column_joint (hW : Physical W) (hw : W.s W.η ≠ 0) (hm : ∀ j, 0 < m j)
    (M : ℕ) (z : ℝ) (ξ : P → J → ℂ) (y : P → ℂ) (w : P → Vector m)
    (hξ : ∀ j, AnalyticOnNhd ℂ (fun p => ξ p j) U) (hy : AnalyticOnNhd ℂ y U)
    (hw' : ∀ X, AnalyticOnNhd ℂ (fun p => w p X) U) (a : List J) (x : Points m → Bool) :
    ∃ g : P → ℂ, AnalyticOnNhd ℂ g U ∧ ∀ p,
      column W z (expand m W.η (ξ p)) (blocks m a) M (y p) (lift m (w p)) x =
        g p * (a.map fun j => Qs (phi W) W.η (m j - M) (ξ p j - y p)).prod := by
  let e (k : ℕ) (p : P) (r : ℕ) (X : Config m) := if r = k then w p X else 0
  have he (k r : ℕ) (X : Config m) : AnalyticOnNhd ℂ (fun p => e k p r X) U := by
    by_cases hr : r = k
    · simpa only [e,hr,ite_true] using hw' X
    · simp only [e,hr,ite_false]
      exact fun _ _ => analyticAt_const
  choose g hg H using fun k => blocks_joint m hW hw hm M ξ y (e k) hξ hy (he k) a
  refine ⟨fun p => twist z M * ∑ k ∈ Finset.range (M+1), Complex.exp z ^ k * g k p k (coords m x),
    fun p hp => analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun k _ =>
      analyticAt_const.mul (hg k k _ p hp)), fun p => ?_⟩
  have heq (k : ℕ) : slot k (lift m (w p)) = fun r => lift m (e k p r) := by
    funext r u
    by_cases hr : r = k <;> simp [slot, e, lift, hr]
  rw [column, action, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [heq k, H k p k (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) x]
  unfold lift
  ring

#print axioms column_joint
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
