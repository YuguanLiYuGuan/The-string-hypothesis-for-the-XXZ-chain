import Bridge.PairAxisGrid
import Bridge.PairAxisRow

/-!
The column with n temperature pairs and one extra pair for every weight s of the model: simplicity of the leading eigenvalue at
zero displacement, and the limit of the traces (05_column.tex:37-67, (3.17)-(3.19)).

The extra row of `PairAxisRow` is here the double pass `AxPass.localF` of dimension D = m + 1 at v = (u - Dη)/2, with the scalar
line and its dual.  `localF_laws` states the properties used there, for every function f with f(0) = 0 and
f(v+a)f(v+b) - f(a)f(b) = f(v+a+b)f(v).  The exponential decay of the pass without its part on the scalar line, `Decays`, is the
only premise about the row, and it is proved for the sine and the rational weight in `PairAxisSine` and `PairAxisRational`.

* `simplePair_of_decay`: `AxisPair.SimplePair`;
* `pair_limit`: for every continuation `A : PairLine W n m z u` of the leading eigenvector the n-th derivatives in b at b = 0 of
  the means of L⁻¹∂_λ of the pass in the open chain of L sites tend to ∂_{β_1}⋯∂_{β_n}∂_λ log Λ at zero displacements, where the
  displacements of the temperature pairs are 2 s(η)β_i.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.PairAxis
open Distinct.ColumnTrace.Charge.Grid Distinct.ColumnTrace.Charge.Grid.Extra
open Finset Matrix Filter
open scoped Topology
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion StringsIX.Resonance
open Distinct.ColumnTrace (Variables Jets.mixed direction Physical Reduction.rest)
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge (sing)
open AxisPair PairCol AxPass
variable {n m : ℕ}

/-! ### The laws of the double pass -/

section laws
variable {f : ℂ → ℂ} {η v : ℂ}

theorem locF_analytic (hf : ∀ u, AnalyticAt ℂ f u) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (m : ℕ) (η : ℂ) (a b : Bool)
    (i j : Fin (m+1)) : AnalyticAt ℂ (fun s => blockF f m η (g s) a b i j) 0 := by
  simp only [blockF, locF, Matrix.of_apply]
  exact (((hf _).comp (f := fun s => g s + _) (hg.add analyticAt_const)).mul analyticAt_const).add analyticAt_const

theorem localF_analytic (hf : ∀ u, AnalyticAt ℂ f u) (m : ℕ) (η v : ℂ) (a : Model.Letter) (i j : Opp.Aux m) :
    AnalyticAt ℂ (fun s => localF f m η v a s i j) 0 := by
  simp only [localF, Matrix.smul_apply, Matrix.sum_apply, Step61.Site.Fusion.Spin.Pass.pair, Matrix.of_apply, smul_eq_mul]
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun c _ => ?_)
  have h1 : AnalyticAt ℂ (fun s : ℂ => v + η + s/4) 0 := analyticAt_const.add (analyticAt_id.div_const)
  have h2 : AnalyticAt ℂ (fun s : ℂ => v - s/4) 0 := analyticAt_const.sub (analyticAt_id.div_const)
  exact (locF_analytic hf h1 m η _ _ _ _).mul (locF_analytic hf h2 m η _ _ _ _)

/-- (3.17): the two gates of the extra pair at zero displacement act on the scalar line as the identity. -/
theorem localF_unit (h0 : f 0 = 0) (hd : ∀ v a b, f (v+a) * f (v+b) - f a * f b = f (v+(a+b)) * f v)
    (h : ∀ j, j < m → f (((m-j:ℕ):ℂ)*η) ≠ 0) (hg : scalarF f m η v ≠ 0) (a : Model.Letter) :
    localF f m η v a 0 *ᵥ lineF f m η = if a.1 = a.2 then lineF f m η else 0 := by
  funext i
  obtain ⟨j, k⟩ := i
  have hb := bothF_sing h0 hd h (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ k.isLt) v
    (fun r => if r = a.2 then (1:ℂ) else 0) a.1
  simp only [actF_block h0] at hb
  have h1 : (localF f m η v a 0 *ᵥ lineF f m η) (j, k) = (scalarF f m η v)⁻¹ *
      ∑ e : Bool, ∑ l, blockF f m η (v+η) a.1 e j l * ∑ e' : Bool, ∑ l', blockF f m η v e e' k l' *
        (singF f m η l.val l'.val * if e' = a.2 then (1:ℂ) else 0) := by
    simp only [localF, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, zero_div, add_zero, sub_zero]
    congr 1
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Matrix.sum_apply, Step61.Site.Fusion.Spin.Pass.pair, Matrix.of_apply, Finset.sum_mul, mul_ite, mul_one, mul_zero]
    conv_rhs =>
      enter [2, e, 2, l, 2]
      rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show (∑ x, ∑ y, ∑ e : Bool, blockF f m η (v+η) a.1 e j x * blockF f m η v e a.2 k y * lineF f m η (x, y)) =
      ∑ x, ∑ e : Bool, ∑ y, blockF f m η (v+η) a.1 e j x * blockF f m η v e a.2 k y * lineF f m η (x, y) from
        sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    refine sum_congr rfl fun e _ => sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun l' _ => mul_assoc _ _ _
  rw [h1, hb]
  have h2 : f v * f (v + ((m+1:ℕ):ℂ)*η) = scalarF f m η v := mul_comm _ _
  rw [h2, inv_mul_cancel_left₀ hg]
  by_cases he : a.1 = a.2
  · rw [ite_eq_left he, ite_eq_left he, mul_one]; rfl
  · rw [ite_eq_right he, ite_eq_right he, mul_zero]; rfl

theorem ampF_ne (h : ∀ j, j < m → f (((m-j:ℕ):ℂ)*η) ≠ 0) {j : ℕ} (hj : j ≤ m) : ampF f m η j ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
  have hl := Finset.mem_range.mp hl
  have h1 := h (m-(l+1)) (by omega)
  rw [show m - (m-(l+1)) = l+1 by omega] at h1
  exact div_ne_zero (neg_ne_zero.mpr h1) (h l (by omega))

theorem dualF_line (h : ∀ j, j < m → f (((m-j:ℕ):ℂ)*η) ≠ 0) : ∑ i, dualF f m η i * lineF f m η i = 1 := by
  have hm : (m:ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  have h1 : ∀ i : Opp.Aux m, dualF f m η i * lineF f m η i = if i.1.val + i.2.val = m then ((m:ℂ)+1)⁻¹ else 0 := by
    intro i
    simp only [dualF, lineF]
    split_ifs
    · rw [mul_inv, mul_assoc, inv_mul_cancel₀ (ampF_ne h (Nat.le_of_lt_succ i.1.isLt)), mul_one]
    · rw [zero_mul]
  have h2 : ∀ j : Fin (m+1), ∑ k : Fin (m+1), (if j.val + k.val = m then ((m:ℂ)+1)⁻¹ else 0) = ((m:ℂ)+1)⁻¹ := by
    intro j
    have hj := Nat.le_of_lt_succ j.isLt
    rw [Finset.sum_eq_single j.rev (fun k _ hk => ite_eq_right fun hs => hk (Fin.ext (by rw [Fin.val_rev]; omega)))
      (fun h => (h (mem_univ _)).elim), ite_eq_left (by rw [Fin.val_rev]; omega)]
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ hm

/-- The laws of the double pass for every weight with the product law. -/
theorem localF_laws (hf : ∀ u, AnalyticAt ℂ f u) (h0 : f 0 = 0)
    (hd : ∀ v a b, f (v+a) * f (v+b) - f a * f b = f (v+(a+b)) * f v) (h : ∀ j, j < m → f (((m-j:ℕ):ℂ)*η) ≠ 0)
    (hg : scalarF f m η v ≠ 0) : Laws (localF f m η v) (lineF f m η) (dualF f m η) where
  smooth := fun a i j => (localF_analytic hf m η v a i j).differentiableAt
  unit := localF_unit h0 hd h hg
  dual := dualF_line h

theorem lineF_top (f : ℂ → ℂ) (m : ℕ) (η : ℂ) : lineF f m η (0, Fin.last m) = 1 := by
  simp [lineF, ampF]

end laws

/-! ### Simplicity -/

section column
variable {W : Q.Weights} {z : ℝ} {u : ℂ}

theorem singF_pair (hw : W.s W.η ≠ 0) (x : Distinct.ColumnTrace.Charge.Pair) :
    singF W.s 1 W.η (x false).toNat (x true).toNat = sing x := by
  cases h : x false <;> cases h' : x true <;>
    simp [singF, amplitudeF, sing, Distinct.ColumnTrace.Singlet.sign, h, h', neg_div, div_self hw]

/-- The scalar vector in the coordinates `index`. -/
theorem tensorF_index (hw : W.s W.η ≠ 0) (q : Label m n) :
    tensorF W.s (Extra.size n m) W.η (index q) = refA (lineF W.s m W.η) n q := by
  rw [tensorF, Fin.prod_univ_castSucc, refA, sings, mul_comm, size_last]
  simp only [index_val, indexVal_last, indexVal_cast, size_cast, singF_pair hw]
  rfl

theorem shiftG_zero (W : Q.Weights) : shiftG W (0 : ℂ × Variables n) = 0 := by
  funext j
  induction j using Fin.lastCases with
  | last => rw [shiftG_last]; rfl
  | cast k => rw [shiftG_cast]; exact shift_zero _

/-- The reduced operator of `simple_of_decay` in the coordinates `index`. -/
theorem quotient_grid (hw : W.s W.η ≠ 0) (q : Expansion.Vector (mult n m)) (r : Label m n) :
    quotient (colF W.s (Extra.size n m) W.η z (Extra.center n u) 0) (character z) (distinguished (Extra.size n m))
        (tensorF W.s (Extra.size n m) W.η) q (index r) =
      (Reduction.rest (topA (0, Fin.last m) n) (refA (lineF W.s m W.η) n)
        (normA W z (localF W.s m W.η (AxisPair.par W m u)) n) *ᵥ fun r => q (index r)) r := by
  have h : ∀ r : Label m n, colF W.s (Extra.size n m) W.η z (Extra.center n u) 0 q (index r) =
      (gridA W z (localF W.s m W.η (AxisPair.par W m u)) 0 *ᵥ fun r => q (index r)) r := by
    intro r
    have h1 := colF_grid hw z u (0 : ℂ × Variables n) q r
    rw [shiftG_zero] at h1
    exact h1
  rw [rest_apply, ← tensorF_index hw, normA]
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [← h, ← h, show index (topA (0, Fin.last m) n) = distinguished (Extra.size n m) from index_base]
  change (character z)⁻¹ * (_ - _ * _) = _
  ring

theorem iterate_grid (hw : W.s W.η ≠ 0) (q : Expansion.Vector (mult n m)) (l : ℕ) (r : Label m n) :
    (quotient (colF W.s (Extra.size n m) W.η z (Extra.center n u) 0) (character z) (distinguished (Extra.size n m))
        (tensorF W.s (Extra.size n m) W.η))^[l] q (index r) =
      ((Reduction.rest (topA (0, Fin.last m) n) (refA (lineF W.s m W.η) n)
        (normA W z (localF W.s m W.η (AxisPair.par W m u)) n))^l *ᵥ fun r => q (index r)) r := by
  induction l generalizing r with
  | zero => rw [pow_zero, Matrix.one_mulVec]; rfl
  | succ l ih => rw [Function.iterate_succ_apply', quotient_grid hw, funext ih, pow_succ', Matrix.mulVec_mulVec]

theorem pair_laws (hW : Physical W) (hr : ∀ j, j < m → W.s (((m-j:ℕ):ℂ)*W.η) ≠ 0)
    (hg : W.s (AxisPair.par W m u) * W.s (AxisPair.par W m u + ((m+1:ℕ):ℂ)*W.η) ≠ 0) :
    Laws (localF W.s m W.η (AxisPair.par W m u)) (lineF W.s m W.η) (dualF W.s m W.η) :=
  localF_laws (weight_analytic hW) W.zero (weight_law hW) hr (by rw [scalarF, mul_comm]; exact hg)

/-- **The eigenvalue 2cosh(z/2) of the column (3.18) with an extra pair is simple at zero displacement** (05_column.tex:37-43),
for every weight and every number n of temperature pairs, if the pass of the extra pair without its part on the scalar line
decays in the state at b = 0. -/
theorem simplePair_of_decay (hW : Physical W) (hw : W.s W.η ≠ 0) (hr : ∀ j, j < m → W.s (((m-j:ℕ):ℂ)*W.η) ≠ 0)
    (hg : W.s (AxisPair.par W m u) * W.s (AxisPair.par W m u + ((m+1:ℕ):ℂ)*W.η) ≠ 0) {Δ : ℝ}
    (hD : Decays (localF W.s m W.η (AxisPair.par W m u)) (lineF W.s m W.η) (dualF W.s m W.η) z Δ) :
    SimplePair W m z u := by
  intro n
  have hd := gridA_decay hW hw (pair_laws hW hr hg) (lineF_top W.s m W.η) hD n
  refine simple_of_decay (colF_affine _ _ _ _ _) (col_zero hW hw hr hg) (character_ne z) (tensorF_one _ _ _) fun q i => ?_
  obtain ⟨r, rfl⟩ := (index (m := m) (n := n)).surjective i
  have h1 : Tendsto (fun l : ℕ => ∑ s, ((Reduction.rest (topA (0, Fin.last m) n) (refA (lineF W.s m W.η) n)
      (normA W z (localF W.s m W.η (AxisPair.par W m u)) n))^l) r s * q (index s)) atTop (𝓝 (∑ _s : Label m n, 0)) := by
    refine tendsto_finsetSum _ fun s _ => ?_
    have h2 := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd r) s).mul_const (q (index s))
    rw [Matrix.zero_apply, zero_mul] at h2
    exact h2
  rw [Finset.sum_const_zero] at h1
  exact h1.congr fun l => (iterate_grid hw q l r).symm

/-! ### The limit of the traces -/

/-- `shiftG` as a continuous linear map. -/
def shiftGL (W : Q.Weights) (n : ℕ) : (ℂ × Variables n) →L[ℂ] Variables (n+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := shiftG W
      map_add' := fun p q => by
        funext j
        induction j using Fin.lastCases with
        | last => rw [Pi.add_apply, shiftG_last, shiftG_last, shiftG_last]; rfl
        | cast k => rw [Pi.add_apply, shiftG_cast, shiftG_cast, shiftG_cast]; exact mul_add _ _ _
      map_smul' := fun t p => by
        funext j
        induction j using Fin.lastCases with
        | last => rw [Pi.smul_apply, shiftG_last, shiftG_last]; rfl
        | cast k => rw [Pi.smul_apply, shiftG_cast, shiftG_cast]; exact mul_left_comm _ _ _ }

theorem shiftGL_apply (W : Q.Weights) (p : ℂ × Variables n) : shiftGL W n p = shiftG W p := rfl

/-- The directions `shiftDir`: λ for the extra pair and λ_i = 2 s(η)β_i for the temperature pairs. -/
theorem shiftGL_dirs (W : Q.Weights) (n : ℕ) (i : Fin (n+1)) :
    shiftGL W n (Projected.dirs direction i) = shiftDir W n i := by
  rw [shiftGL_apply]
  funext j
  induction i using Fin.lastCases with
  | last =>
    rw [shiftDir, ite_eq_left rfl, show Projected.dirs (direction (n := n)) (Fin.last n) = ((1:ℂ), (0 : Variables n)) by
      simp [Projected.dirs]]
    induction j using Fin.lastCases with
    | last => rw [shiftG_last, direction, Pi.single_eq_same]
    | cast k =>
      rw [shiftG_cast, direction, Pi.single_eq_of_ne (Fin.castSucc_ne_last k)]
      exact shift_zero _
  | cast i =>
    rw [shiftDir, ite_eq_right (Fin.castSucc_ne_last i), show Projected.dirs (direction (n := n)) i.castSucc =
      ((0:ℂ), direction i) by simp [Projected.dirs]]
    induction j using Fin.lastCases with
    | last =>
      rw [shiftG_last, Pi.smul_apply, show direction i.castSucc (Fin.last n) = (0:ℂ) from
        Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm _, smul_zero]
    | cast k =>
      rw [shiftG_cast, Pi.smul_apply, smul_eq_mul, displacement]
      change 2 * W.s W.η * direction i k = _
      congr 1
      by_cases h : k = i
      · subst h; rw [direction, direction, Pi.single_eq_same, Pi.single_eq_same]
      · rw [direction, direction, Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun e => h (Fin.castSucc_injective _ e))]

/-- **The second line of (3.19) on the finite chain** (05_column.tex:49-87) for every weight, if the pass of the extra pair
without its part on the scalar line decays in the state at b = 0. -/
theorem pair_limit (hW : Physical W) (hw : W.s W.η ≠ 0) {Δ : ℝ} (hΔ : W.c W.η = Δ)
    (hr : ∀ j, j < m → W.s (((m-j:ℕ):ℂ)*W.η) ≠ 0)
    (hg : W.s (AxisPair.par W m u) * W.s (AxisPair.par W m u + ((m+1:ℕ):ℂ)*W.η) ≠ 0)
    (hD : Decays (localF W.s m W.η (AxisPair.par W m u)) (lineF W.s m W.η) (dualF W.s m W.η) z Δ) (A : PairLine W n m z u) :
    Tendsto (fun L : ℕ => iteratedDeriv n (fun b : ℝ => finiteR (localF W.s m W.η (AxisPair.par W m u)) (lineF W.s m W.η)
        (dualF W.s m W.η) b z Δ L) 0) atTop
      (𝓝 (Jets.mixed (shiftDir W n) Finset.univ (fun l => Complex.log (A.value l)) 0)) := by
  have hc : Tendsto (shiftGL W n) (𝓝 0) (𝓝 0) := by
    have h := (shiftGL W n).continuous.tendsto 0
    rwa [map_zero] at h
  have hv := A.value_zero hW hw hr hg
  have h1 : AnalyticAt ℂ (fun p => A.value (shiftGL W n p)) 0 := by
    have h : AnalyticAt ℂ A.value (shiftGL W n 0) := by rw [map_zero]; exact A.value_analytic hW
    exact h.comp ((shiftGL W n).analyticAt 0)
  have h2 : ContinuousAt (fun (p : ℂ × Variables n) (q : Label m n) => A.w (shiftGL W n p) (index q)) 0 := by
    have h : ContinuousAt A.w (shiftGL W n 0) := by rw [map_zero]; exact A.analytic.continuousAt
    have h' : ContinuousAt (fun p => A.w (shiftGL W n p)) 0 :=
      ContinuousAt.comp (f := shiftGL W n) (g := A.w) h (shiftGL W n).continuous.continuousAt
    exact tendsto_pi_nhds.mpr fun q => (tendsto_pi_nhds.mp h' (index q))
  have h3 : ∀ᶠ p in 𝓝 (0 : ℂ × Variables n), gridA W z (localF W.s m W.η (AxisPair.par W m u)) p *ᵥ
      (fun q : Label m n => A.w (shiftGL W n p) (index q)) =
        A.value (shiftGL W n p) • fun q : Label m n => A.w (shiftGL W n p) (index q) := by
    filter_upwards [hc.eventually A.simple] with p hp
    funext q
    exact (colF_grid hw z u p (A.w (shiftGL W n p)) q).symm.trans (congrFun hp.eigen (index q))
  have h4 := grid_limit hW hw hΔ (localF_analytic (weight_analytic hW) m W.η _) (pair_laws hW hr hg) (lineF_top W.s m W.η) hD
    h1 (by rw [map_zero]; exact hv) h2 (by
      funext q
      rw [map_zero, A.init]
      exact tensorF_index hw q) h3
  have h5 : A.value 0 ∈ Complex.slitPlane := by
    rw [hv, show character z = ((2 * Real.cosh (z/2) : ℝ) : ℂ) by rw [character]; push_cast; rfl]
    exact Complex.ofReal_mem_slitPlane.mpr (by positivity)
  have h6 : AnalyticAt ℂ (fun l => Complex.log (A.value l)) (shiftGL W n 0) := by
    rw [map_zero]; exact (A.value_analytic hW).clog h5
  have h7 := mixed_comp (shiftGL W n) (Projected.dirs direction) h6 Finset.univ
  rw [map_zero, show (fun i => shiftGL W n (Projected.dirs direction i)) = shiftDir W n from funext (shiftGL_dirs W n)] at h7
  rw [h7] at h4
  exact h4

end column

#print axioms localF_laws
#print axioms simplePair_of_decay
#print axioms pair_limit
end XXZ.AnnalsGibbs.TBA.Bridge.PairAxis
end
