import Bridge.StepsColMatrix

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

theorem restrict_ordered {I : Type} [DecidableEq I] {f : ℂ → ℂ} {M : ℕ} {η : ℂ}
    {v w : I → ℂ} (a : List I) (e : Aux I) (he : ∀ i ∈ a, v i = w i) :
    ordered f M η v a e = ordered f M η w a e := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [ordered_cons, ordered_cons, he i (by simp), ih fun j hj => he j (List.mem_cons_of_mem _ hj)]

variable [Fintype J] {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {U : Set P}

theorem single_site_joint (hW : Physical W) (hw : W.s W.η ≠ 0) {j : J} (hj : 0 < m j)
    (M : ℕ) (ξ : P → J → ℂ) (y : P → ℂ) (e : P → ℕ → Vector m)
    (hξ : AnalyticOnNhd ℂ (fun p => ξ p j) U) (hy : AnalyticOnNhd ℂ y U)
    (he : ∀ k X, AnalyticOnNhd ℂ (fun p => e p k X) U) :
    ∃ g : P → ℕ → Vector m, (∀ k X, AnalyticOnNhd ℂ (fun p => g p k X) U) ∧
      ∀ p, ∀ k ≤ M, ∀ x, ordered W.s M W.η (shifted W (expand m W.η (ξ p)) M (y p))
        (sites m j) (fun k => lift m (e p k)) k x =
          Qs (phi W) W.η (m j - M) (ξ p j - y p) * lift m (g p k) x := by
  classical
  let v (t : ℕ × Config m) (r : ℕ) (X : Config m) : ℂ :=
    if r = t.1 then (if X = t.2 then 1 else 0) else 0
  let S := Finset.product (Finset.range (M+1)) (Finset.univ : Finset (Config m))
  have h := fun t => group_reduced m hW hw 0 hj M 0 (fun _ => v t)
    (fun _ _ => differentiable_const _)
  choose g hg hq using h
  let b (p : P) := y p - ξ p j
  refine ⟨fun p r X => ∑ t ∈ S, e p t.1 t.2 * g t (b p) r X, ?_, ?_⟩
  · intro r X p hp
    refine Finset.analyticAt_fun_sum _ fun t _ => (he _ _ p hp).mul ?_
    exact ((hg t r X).analyticAt (b p)).comp (f := b) (x := p) ((hy p hp).sub (hξ p hp))
  intro p k hk x
  let c (t : ℕ × Config m) := e p t.1 t.2
  let F (t : ℕ × Config m) : Aux (Points m) := fun r => lift m (v t r)
  have hdec : ∀ r ≤ M, ∀ X, lift m (e p r) X = ∑ t ∈ S, c t * F t r X := by
    intro r hr X
    rw [Finset.sum_eq_single (r,coords m X)]
    · simp [c,F,lift,v]
    · intro t _ ht
      simp only [c,F,lift,v]
      split_ifs <;> first | exact mul_zero _ | grind
    · simp [S, Nat.lt_succ_of_le hr]
  let w := shifted W (expand m W.η (0 : J → ℂ)) M (b p + 0)
  have hp : ∀ i ∈ sites m j, shifted W (expand m W.η (ξ p)) M (y p) i = w i := by
    intro i hi
    simp only [w, shifted, expand, site_of_mem m hi, Pi.zero_apply, b]
    ring
  rw [restrict_ordered _ _ hp, ordered_congr hdec w _ k hk x, ordered_sum]
  unfold lift
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hq' := hq t (b p) k hk x
  change _ * ordered _ _ _ _ _ (fun r => lift m (v t r)) k x = _
  unfold w
  rw [hq']
  simp only [b, Pi.zero_apply, sub_add_eq_sub_sub, sub_zero, zero_sub, neg_sub, lift, c]
  ring

#print axioms single_site_joint
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
