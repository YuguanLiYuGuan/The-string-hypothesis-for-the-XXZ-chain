import XXZ.PhaseThreeJacExact
import XXZ.PhaseThreeChartSample

/-! Step 61, resolve §5. On any two monic Baxter branches, equality
of the first jets of the transfer values forces the shifted determinant
to vanish to at least second order. Use the interpolation nodes of
the coefficient map and the homogeneous shift argument in finitebranch §1. -/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step61.Chart.FirstOrder
open Step37 FcWronskian Step60.Fusion Orbit
variable {n : ℕ} {α : ℂ} {P Q : ℂ → ℂ[X]} {T U : ℂ → ℂ → ℂ}

structure Branch (n : ℕ) (α : ℂ) (P : ℂ → ℂ[X]) (T : ℂ → ℂ → ℂ) : Prop where
  poly : Family P α
  monic : ∀ᶠ z in 𝓝 α, (P z).IsMonicOfDegree n
  regular : ∀ u : ℂ, AnalyticAt ℂ (fun z => T z u) α
  baxter : ∀ᶠ z in 𝓝 α, solves n z (T z) (P z)

theorem low (hn : 0 < n) {A B : ℂ[X]} (ha : A.IsMonicOfDegree n)
    (hb : B.IsMonicOfDegree n) (hs : sinh α ≠ 0) :
    (W α A B).natDegree < 2*n := by
  have hW : W α A B = W α (A-B) B := by
    apply positive_ext
    intro v hv
    have ht : s (v+α/2) - s (v-α/2) ≠ 0 := by
      rw [two_shifts,←sinh_two_mul]
      exact mul_ne_zero (sinh_right (v:=2*v) (by simp;linarith)) hs
    apply mul_left_cancel₀ ht
    rw [W_eval,W_eval,eval_sub,eval_sub]
    ring
  rw [hW]
  apply (W_le hs _ _).trans_lt
  rw [hb.natDegree_eq]
  have h := ha.natDegree_sub_lt hn.ne' hb
  omega

theorem slope_zero {F : ℂ → ℂ} {a : ℂ} (hd : HasDerivAt F a α) (h : F α = 0) :
    Tendsto (fun z => F z / (z-α)) (𝓝[≠] α) (𝓝 a) := by
  refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' (Eventually.of_forall fun z => ?_)
  rw [slope_def_field,h,sub_zero]

/-- Division by the parameter increment, still permitting a moving argument. -/
theorem first_poly (hn : 0 < n) (hs : sinh α ≠ 0)
    (hp : Branch n α P T) (hq : Branch n α Q U) (h : T α = U α) :
    ∃ F : ℂ[X], F.natDegree < 2*n ∧ ∀ x : ℂ → ℂ, ContinuousAt x α →
      Tendsto (fun z => (W z (P z) (Q z)).eval (x z)/(z-α)) (𝓝[≠] α)
        (𝓝 (F.eval (x α))) := by
  have h0 := shift_zero hs (low hn hp.monic.self_of_nhds hq.monic.self_of_nhds hs)
    (solves.shift_relation hs hp.baxter.self_of_nhds (h.symm ▸ hq.baxter.self_of_nhds))
  let v : Fin (2*n) → ℂ := fun i => s (Chart.node i)
  have hi : Function.Injective v := nodes.comp Fin.val_injective
  let f (i : Fin (2*n)) (z : ℂ) := (W z (P z) (Q z)).eval (v i)
  let a (i : Fin (2*n)) := deriv (f i) α
  have hf (i : Fin (2*n)) : Tendsto (fun z => f i z / (z-α)) (𝓝[≠] α) (𝓝 (a i)) :=
    slope_zero (Family.W_at hp.poly hq.poly analyticAt_id hs
      (node_pos i)).differentiableAt.hasDerivAt (by simp [f,h0])
  let F := Lagrange.interpolate univ v a
  refine ⟨F,?_,fun x hx => ?_⟩
  · by_cases hF : F = 0
    · rw [hF,natDegree_zero];omega
    have hlt : F.degree < #(univ : Finset (Fin (2*n))) :=
      Lagrange.degree_interpolate_lt a hi.injOn
    rw [degree_eq_natDegree hF,card_univ,Fintype.card_fin] at hlt
    exact WithBot.coe_lt_coe.mp hlt
  have hv : ∀ᶠ z in 𝓝[≠] α, W z (P z) (Q z) =
      Lagrange.interpolate univ v (fun i => f i z) := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hp.monic,hq.monic,(show ContinuousAt sinh α by fun_prop).eventually_ne hs]
      with z hz hz' ht
    refine Lagrange.eq_interpolate hi.injOn ?_
    rw [card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (low hn hz hz' ht))
  let b (i : Fin (2*n)) := Lagrange.basis univ v i
  have ha (i : Fin (2*n)) : ContinuousAt (fun z => (b i).eval (x z)) α :=
    (b i).continuousAt.comp hx
  have hc := tendsto_finsetSum (univ : Finset (Fin (2*n))) fun i _ =>
    (hf i).mul ((ha i).tendsto.mono_left nhdsWithin_le_nhds)
  simp only [F,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]
  refine hc.congr' ?_
  filter_upwards [hv] with z hz
  simp only [hz,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,sum_div, b,
    div_mul_eq_mul_div]

end XXZ.Step61.Chart.FirstOrder

