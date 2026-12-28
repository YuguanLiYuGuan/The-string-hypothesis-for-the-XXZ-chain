import StringsIX.QtmCloseSites

/-! Commute the two fundamental columns on the expanded spins,
then cancel all scalar factors by continuity. In particular the
original product of gates at spectral parameter zero commutes
with the entire family even if a scalar factor vanishes there. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
namespace Expansion
open Function
variable {J : Type} (m : J → ℕ)

variable {W : Q.Weights}

theorem divisor_away (hw : W.s W.η ≠ 0) (hs : W.s = sinh) (ξ : J → ℂ) (a : List J) :
    ∀ᶠ y in codiscrete ℂ, divisor m W.η ξ a y ≠ 0 := by
  induction a with
  | nil => exact Eventually.of_forall fun _ => by simp [divisor,coeff]
  | cons j a ih =>
    have h : ∀ᶠ y in codiscrete ℂ, ∀ k ∈ range (m j-1),
        Spin.S W.η (origin m W.η ξ y j) (k+1) ≠ 0 := by
      refine (eventually_all_finset _).mpr fun k _ => ?_
      filter_upwards [endpoint_away hw (ξ j-m j*W.η+2*((k+1:ℕ):ℂ)*W.η)] with y hy
      rw [phi,hs,show (-y+(ξ j-m j*W.η+2*((k+1:ℕ):ℂ)*W.η))/2 =
        origin m W.η ξ y j + ((k+1:ℕ):ℂ)*W.η by unfold origin;ring] at hy
      exact hy
    filter_upwards [h,ih] with y h hy
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr h) hy

variable [DecidableEq J]

theorem product_scale (η : ℂ) (u : J → ℂ) (a : List J) (b : Bool) (w : Vector m) (d : ℂ) :
    product m η u a (entry m b (d • w)) = d • product m η u a (entry m b w) := by
  induction a with
  | nil =>
    funext r x
    by_cases he : r = b <;> simp [product,entry,he]
  | cons j a ih =>
    change gateAt m η (u j) j (product m η u a _) = d • gateAt m η (u j) j _
    rw [ih]
    funext r x
    exact gateAt_scale m η (u j) j d _ r x

theorem raw_scale (η : ℂ) (z : ℝ) (ξ : J → ℂ) (a : List J) (y : ℂ)
    (w : Vector m) (d : ℂ) :
    raw m η z ξ a y (d • w) = d • raw m η z ξ a y w := by
  funext x
  simp only [raw,product_scale,Pi.smul_apply,smul_eq_mul]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E}

theorem raw_analytic (η : ℂ) (z : ℝ) {ξ : E → J → ℂ} (a : List J) {y : E → ℂ}
    {w : E → Vector m} (hξ : ∀ i, AnalyticAt ℂ (fun t => ξ t i) p)
    (hy : AnalyticAt ℂ y p) (hw : ∀ x, AnalyticAt ℂ (fun t => w t x) p)
    (x : Config m) : AnalyticAt ℂ (fun t => raw m η z (ξ t) a (y t) (w t) x) p := by
  have hd (j : J) (k : ℕ) :
      AnalyticAt ℂ (fun t => sinh (origin m η (ξ t) (y t) j+k*η)) p := by
    exact (Complex.analyticAt_sinh.comp
      (f:=fun t => origin m η (ξ t) (y t) j+k*η)
      ((((hξ j).sub hy).sub analyticAt_const).div_const (c:=2) |>.add analyticAt_const))
  have ha (b r : Bool) (u : Config m) :
      AnalyticAt ℂ (fun t => product m η (origin m η (ξ t) (y t)) a (entry m b (w t)) r u) p := by
    induction a generalizing r u with
    | nil =>
      simp only [product,List.foldr_nil,entry]
      split_ifs
      · exact hw _
      exact analyticAt_const
    | cons j a ih =>
      let g := fun t => product m η (origin m η (ξ t) (y t)) a (entry m b (w t))
      have hs (k : ℕ) (v : Unit → Bool) :
          AnalyticAt ℂ (fun t => slice m j u (g t) k v) p := by
        simp only [slice]
        split_ifs
        · exact ih _ _
        exact analyticAt_const
      change AnalyticAt ℂ (fun t => gateAt m η (origin m η (ξ t) (y t) j) j (g t) r u) p
      simp only [gateAt,gate]
      split_ifs <;> first
        | exact ((hd j _).mul (hs _ _)).add (analyticAt_const.mul (hs _ _))
        | exact ((hd j _).mul (hs _ _)).add analyticAt_const
  exact analyticAt_const.mul ((ha _ _ _).add (analyticAt_const.mul (ha _ _ _)))

variable [Fintype J]

theorem expanded_commute {ι : Type} [DecidableEq ι] [Fintype ι] (hW : Physical W)
    (z : ℝ) (ξ : ι → ℂ) {a : List ι} (hn : a.Nodup) (ha : ∀ i, i ∈ a)
    (y r : ℂ) (w : SpinAmplitudes ι) :
    column W z ξ a 1 y (column W z ξ a 1 r w) =
      column W z ξ a 1 r (column W z ξ a 1 y w) := by
  let θ := fun i => -ξ i/2
  let u := fun t : ℂ => (-t-W.η)/2
  let A := fun t => action W.s 1 W.η (exp z) (fun i => u t-θ i) a
  have hc : A y (A r w) = A r (A y w) := by
    obtain ⟨b,hb⟩ := hW
    unfold A
    rw [hb]
    exact scaled_commute hn ha W.η θ (exp z) _ _ b w
  have he (t : ℂ) (v : SpinAmplitudes ι) :
      column W z ξ a 1 t v = twist z 1 • A t v := by
    have hs : shifted W ξ 1 t = fun i => u t-θ i := by
      funext i
      unfold shifted u θ
      push_cast
      ring
    funext x
    rw [column,hs]
    rfl
  funext x
  rw [he r w,he y w,column_smul,column_smul,he,he,hc]

theorem commute_via_lift {X Y : Type}
    (C : ℂ → (X → ℂ) → (X → ℂ)) (D : ℂ → (Y → ℂ) → (Y → ℂ))
    (f : (X → ℂ) → (Y → ℂ)) (d : ℂ → ℂ)
    (hi : Injective f) (hd : ∀ᶠ y in codiscrete ℂ, d y ≠ 0)
    (hl : ∀ y w, D y (f w) = d y • f (C y w))
    (hm : ∀ y v c x, D y (c • v) x = c * D y v x)
    (h : ∀ y r v, D y (D r v) = D r (D y v))
    (w : X → ℂ)
    (hc : ∀ (p : ℂ) (u v : ℂ → ℂ), AnalyticAt ℂ u p → AnalyticAt ℂ v p →
      ∀ x, ContinuousAt (fun t => C (u t) (C (v t) w) x) p)
    (y r : ℂ) : C y (C r w) = C r (C y w) := by
  have hg (t u : ℂ) (ht : d t ≠ 0) (hu : d u ≠ 0) : C t (C u w) = C u (C t w) := by
    apply hi
    funext x
    have he := congrFun (h t u (f w)) x
    rw [hl u w,hl t w,hm,hm,hl,hl] at he
    simp only [Pi.smul_apply,smul_eq_mul] at he
    rw [←mul_assoc,←mul_assoc,mul_comm (d t)] at he
    exact mul_left_cancel₀ (mul_ne_zero hu ht) he
  funext x
  refine continuous_ext (hc y id (fun _ => r) analyticAt_id analyticAt_const x)
    (hc y (fun _ => r) id analyticAt_const analyticAt_id x) ?_
  filter_upwards [hd] with t ht
  refine continuous_ext (hc r (fun _ => t) id analyticAt_const analyticAt_id x)
    (hc r id (fun _ => t) analyticAt_id analyticAt_const x) ?_
  filter_upwards [hd] with u hu
  exact congrFun (hg t u ht hu) x

theorem raw_commute (hm : ∀ j, 0 < m j) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hs : W.s = sinh) (z : ℝ) (ξ : J → ℂ) {a : List J} (hn : a.Nodup) (ha : ∀ j, j ∈ a)
    (y r : ℂ) (w : Vector m) :
    raw m W.η z ξ a y (raw m W.η z ξ a r w) =
      raw m W.η z ξ a r (raw m W.η z ξ a y w) := by
  let C := raw m W.η z ξ a
  have hc (p : ℂ) (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (x : Config m) :
      ContinuousAt (fun t => C (f t) (C (g t) w) x) p :=
    (raw_analytic m W.η z (ξ:=fun _ => ξ) a (w:=fun t => C (g t) w)
      (fun _ => analyticAt_const) hf (raw_analytic m W.η z (ξ:=fun _ => ξ) a (w:=fun _ => w)
        (fun _ => analyticAt_const) hg (fun _ => analyticAt_const)) x).continuousAt
  exact commute_via_lift C (column W z (expand m W.η ξ) (blocks m a) 1)
    (lift m) (divisor m W.η ξ a) (lift_injective m) (divisor_away m hw hs ξ a)
    (restrict_column m hm W hs z ξ a) (column_smul z _ _ _)
    (expanded_commute hW z _ (blocks_nodup m hn) (blocks_mem m ha)) w hc y r

end Expansion
#print axioms XXZ.StringsIX.QtmClose.Expansion.divisor_away
#print axioms XXZ.StringsIX.QtmClose.Expansion.raw_scale
#print axioms XXZ.StringsIX.QtmClose.Expansion.raw_analytic
#print axioms XXZ.StringsIX.QtmClose.Expansion.expanded_commute
#print axioms XXZ.StringsIX.QtmClose.Expansion.raw_commute
end XXZ.StringsIX.QtmClose
end
