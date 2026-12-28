import Bridge.PairSimple
import Bridge.Column

/-!
The limit of L⁻¹ log Tr(W^L D) for the column with n temperature pairs and one extra pair, with its mixed derivatives at zero
displacements (05_column.tex:44-47), and the second line of (3.19) on the finite chain (05_column.tex:49-67).

For an analytic continuation `A` of the leading eigenvector let `valueT A` be its eigenvalue Λ in the variables (λ, β), with
λ_i = 2 sinh(η)β_i for the temperature pairs.  D is the closing matrix `colD` of the finite chain: the matrix e ⊗ ℓ of the scalar
line of the extra pair and the closing matrix of the open chain on each temperature pair.  Near zero displacement
Tr(W^L D) = Λ^L Tr((W/Λ)^L D) (`openedP_product`).  D fixes the leading eigenvector at zero (`colD_keeps`) and the powers of the
reduced column tend to zero (`strict_decay`), so the second factor tends to 1 as L → ∞ and the displacements tend to zero
(`factorT_one`).  The mixed derivatives of L⁻¹ log Tr(W^L D) therefore converge to those of log Λ (`mixed_openedP`).  By
`answerP_jet` the coefficient of λβ_1⋯β_n of log Tr(W^L D) is the n-th derivative in b at b = 0 of the mean of the differentiated
pass, and this gives `extra_trace`.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.PairCol
open Distinct.ColumnTrace.Charge.Grid Distinct.ColumnTrace.Charge.Grid.Extra
open Finset Matrix Filter
open scoped Kronecker Topology
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion StringsIX.Resonance
open Distinct.ColumnTrace (Variables Jets.mixed direction)
open Step61.Site.Fusion.Spin (scalar)
open Product.ScalarQuotient (Interior)
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge (Spins sing sectionK)
variable {n m : ℕ} {η v : ℂ}

section maps

/-- Mixed derivatives of f ∘ T for a continuous linear map T. -/
theorem mixed_comp {ι E F : Type} [LinearOrder ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (T : E →L[ℂ] F) (e : ι → E) {f : F → ℂ} {x : E} (hf : AnalyticAt ℂ f (T x)) (S : Finset ι) :
    Jets.mixed e S (fun p => f (T p)) x = Jets.mixed (fun i => T (e i)) S f (T x) := by
  have h := (dirFold_comp T ((S.sort (· ≤ ·)).map e) hf).self_of_nhds
  rw [dirFold, dirFold, List.map_map, List.foldr_map, List.foldr_map] at h
  exact h

/-- `shiftT` as a continuous linear map. -/
def shiftL (c : Resonance.Model) (n : ℕ) : (ℂ × Variables n) →L[ℂ] Variables (n+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := shiftT c
      map_add' := fun p q => by
        funext j
        induction j using Fin.lastCases with
        | last => rw [Pi.add_apply, shiftT_last, shiftT_last, shiftT_last]; rfl
        | cast k => rw [Pi.add_apply, shiftT_cast, shiftT_cast, shiftT_cast]; exact mul_add _ _ _
      map_smul' := fun t p => by
        funext j
        induction j using Fin.lastCases with
        | last => rw [Pi.smul_apply, shiftT_last, shiftT_last]; rfl
        | cast k => rw [Pi.smul_apply, shiftT_cast, shiftT_cast]; exact mul_left_comm _ _ _ }

theorem shiftL_apply (c : Resonance.Model) (p : ℂ × Variables n) : shiftL c n p = shiftT c p := rfl

/-- The directions of `ExtraResponse`: λ for the extra pair and λ_i = 2 sinh(η)β_i for the temperature pairs. -/
theorem shiftL_dirs (a : Angle) (n : ℕ) (i : Fin (n+1)) :
    shiftL a.model n (Projected.dirs direction i) = Extra.displacement a.η n i := by
  rw [shiftL_apply]
  funext j
  induction i using Fin.lastCases with
  | last =>
    rw [Extra.extra_direction, show Projected.dirs (direction (n := n)) (Fin.last n) = ((1:ℂ), (0 : Variables n)) by
      simp [Projected.dirs]]
    induction j using Fin.lastCases with
    | last => rw [shiftT_last, direction, Pi.single_eq_same]
    | cast k =>
      rw [shiftT_cast, direction, Pi.single_eq_of_ne (Fin.castSucc_ne_last k)]
      exact shift_zero _
  | cast i =>
    rw [Extra.thermal_direction, show Projected.dirs (direction (n := n)) i.castSucc = ((0:ℂ), direction i) by
      simp [Projected.dirs]]
    induction j using Fin.lastCases with
    | last =>
      rw [shiftT_last, Pi.smul_apply, show direction i.castSucc (Fin.last n) = (0:ℂ) from
        Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm _, smul_zero]
    | cast k =>
      rw [shiftT_cast, Pi.smul_apply, smul_eq_mul, displacement]
      change 2 * Complex.sinh a.η * direction i k = _
      congr 1
      by_cases h : k = i
      · subst h; rw [direction, direction, Pi.single_eq_same, Pi.single_eq_same]
      · rw [direction, direction, Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun e => h (Fin.castSucc_injective _ e))]

theorem indices_univ (n : ℕ) : Projected.indices (Finset.univ : Finset (Fin n)) = Finset.univ := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [Projected.indices]
  | cast k => simp [Projected.indices]

end maps

section line
variable {a : Angle} {z : ℝ} {u : ℂ} (A : Extra.Line n m a z u)

/-- The eigenvalue in the variables (λ, β). -/
def valueT (p : ℂ × Variables n) : ℂ := A.value (shiftL a.model n p)

theorem value_zero (hm : m < a.s) (hu : u.re ≠ 0) : A.value 0 = character z := by
  have hr : ∀ i, Pair.Regular (Extra.size n m i) a.η := fun i _ hj => Pair.weights_ne a (Extra.bounded n hm i) hj
  have hg := denominator_ne (Extra.size n m) a (Extra.good a n m hu)
  rw [Eigenline.value, A.init, W_zero _ hr z hg, Pi.smul_apply, tensor_one, smul_eq_mul, mul_one]

theorem value_analytic : AnalyticAt ℂ A.value 0 := by
  have h1 : AnalyticAt ℂ (fun b : Variables (n+1) => (b, A.w b)) 0 := analyticAt_id.prod A.analytic
  have h2 := W_analytic (Extra.size n m) a.η z (Extra.center n u) (A.w 0)
  exact (analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun b : Variables (n+1) => (b, A.w b)) (x := 0) h2 h1))
    (distinguished (Extra.size n m))

theorem valueT_zero (hm : m < a.s) (hu : u.re ≠ 0) : valueT A 0 = ((2 * Real.cosh (z/2) : ℝ) : ℂ) := by
  rw [valueT, map_zero, value_zero A hm hu, character]
  push_cast
  rfl

theorem valueT_analytic : AnalyticAt ℂ (valueT A) 0 := by
  have h : AnalyticAt ℂ A.value (shiftL a.model n 0) := by rw [map_zero]; exact value_analytic A
  exact h.comp ((shiftL a.model n).analyticAt 0)

/-- The column divided by its eigenvalue. -/
def scaledM (p : ℂ × Variables n) : Square (Label m n) ℂ := (valueT A p)⁻¹ • colM a.model m z (par m a u) p

/-- The eigenvector in the coordinates `index`. -/
def lineT (p : ℂ × Variables n) (q : Label m n) : ℂ := A.w (shiftL a.model n p) (index q)

theorem colM_analytic (a : Angle) (m : ℕ) (z : ℝ) (u : ℂ) (q r : Label m n) :
    AnalyticAt ℂ (fun p : ℂ × Variables n => colM a.model m z (par m a u) p q r) 0 := by
  have h1 : ∀ p : ℂ × Variables n, colM a.model m z (par m a u) p q r =
      W (Extra.size n m) a.η z (Extra.center n u) (shiftL a.model n p) (Pi.single (index r) 1) (index q) := by
    intro p
    have h := W_grid a.model z u p (Pi.single (index r) 1) q
    have h2 : (fun s : Label m n => (Pi.single (index r) 1 : Expansion.Vector (mult n m)) (index s)) = Pi.single r 1 := by
      funext s
      by_cases hs : s = r
      · subst hs; rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hs, Pi.single_eq_of_ne fun e => hs (index.injective e)]
    rw [h2, Matrix.mulVec_single_one] at h
    exact h.symm
  have h3 := W_analytic (Extra.size n m) a.η z (Extra.center n u) (Pi.single (index r) 1)
  have h4 : AnalyticAt ℂ (fun p : ℂ × Variables n =>
      (shiftL a.model n p, (Pi.single (index r) 1 : Expansion.Vector (mult n m)))) 0 :=
    ((shiftL a.model n).analyticAt 0).prod analyticAt_const
  have h5 := AnalyticAt.comp_of_eq (f := fun p : ℂ × Variables n =>
      (shiftL a.model n p, (Pi.single (index r) 1 : Expansion.Vector (mult n m)))) (x := 0) h3 h4 (by rw [map_zero])
  exact ((analyticAt_pi_iff.1 h5) (index q)).congr (Eventually.of_forall fun p => (h1 p).symm)

theorem scaledM_analytic (hm : m < a.s) (hu : u.re ≠ 0) :
    ∀ᶠ p in 𝓝 (0 : ℂ × Variables n), ∀ q r, AnalyticAt ℂ (fun p => scaledM A p q r) p := by
  have h0 : valueT A 0 ≠ 0 := by
    rw [valueT_zero A hm hu]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  refine eventually_all.mpr fun q => eventually_all.mpr fun r => ?_
  exact (((valueT_analytic A).inv h0).mul (colM_analytic a m z u q r)).eventually_analyticAt

theorem scaledM_fix : ∀ᶠ p in 𝓝 (0 : ℂ × Variables n), scaledM A p *ᵥ lineT A p = lineT A p := by
  have hc : Tendsto (shiftL a.model n) (𝓝 0) (𝓝 0) := by
    have h := (shiftL a.model n).continuous.tendsto 0
    rwa [map_zero] at h
  filter_upwards [hc.eventually A.simple] with p hp
  funext q
  have h1 := W_grid a.model z u p (A.w (shiftL a.model n p)) q
  have h2 := congrFun hp.eigen (index q)
  have h3 : valueT A p ≠ 0 := hp.nonzero
  rw [scaledM, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  change (valueT A p)⁻¹ * (colM a.model m z (par m a u) p *ᵥ fun r => A.w (shiftL a.model n p) (index r)) q = _
  rw [show (colM a.model m z (par m a u) p *ᵥ fun r => A.w (shiftL a.model n p) (index r)) q =
    valueT A p * lineT A p q from h1.symm.trans h2, inv_mul_cancel_left₀ h3]

theorem lineT_zero : lineT A 0 = refV m n a.η := by
  funext q
  rw [lineT, map_zero, A.init]
  exact tensor_index a.nonzero q

theorem lineT_continuous : ContinuousAt (lineT A) 0 := by
  have h : ContinuousAt A.w (shiftL a.model n 0) := by rw [map_zero]; exact A.analytic.continuousAt
  have h1 : ContinuousAt (fun p => A.w (shiftL a.model n p)) 0 :=
    ContinuousAt.comp (f := shiftL a.model n) (g := A.w) h (shiftL a.model n).continuous.continuousAt
  exact tendsto_pi_nhds.mpr fun q => (tendsto_pi_nhds.mp h1 (index q))

end line

/-- The closing matrix of the column fixes the scalar vector. -/
theorem colD_keeps (c : Resonance.Model) (hp : Interior m (weights c).η) (n : ℕ) :
    colD c hp n *ᵥ refV m n (weights c).η = refV m n (weights c).η := by
  funext q
  obtain ⟨i, x⟩ := q
  have h1 := congrFun (closing_keeps hp) i
  have h2 : ∑ y : Fin n → Distinct.ColumnTrace.Charge.Pair, Distinct.ColumnTrace.Charge.Grid.tensor
      (fun _ => Cut.cap (weights c)) x y * sings y = sings x := Highest.OpenEnd.amp c x
  rw [Matrix.mulVec, dotProduct] at h1 ⊢
  rw [Fintype.sum_prod_type]
  simp only [colD, kronecker_apply, refV]
  rw [← h1, ← h2, Finset.sum_mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun y _ => by ring

section limit
variable {a : Angle} {z : ℝ} {u : ℂ} (A : Extra.Line n m a z u) (hp : Interior m (weights a.model).η)

/-- The trace of the powers of the normalized column against the closing matrix. -/
def factorT (L : ℕ) (p : ℂ × Variables n) : ℂ := Matrix.trace (scaledM A p ^ L * colD a.model hp n)

theorem factorT_analytic (hm : m < a.s) (hu : u.re ≠ 0) :
    ∀ᶠ p in 𝓝 (0 : ℂ × Variables n), ∀ L, AnalyticAt ℂ (factorT A hp L) p := by
  filter_upwards [scaledM_analytic A hm hu] with p h
  have ha : ∀ (L : ℕ) (q r : Label m n), AnalyticAt ℂ (fun y => (scaledM A y ^ L) q r) p := by
    intro L
    induction L with
    | zero => intro q r; simp only [pow_zero]; exact analyticAt_const
    | succ L ih =>
      intro q r
      simp only [pow_succ, Matrix.mul_apply]
      exact Finset.analyticAt_fun_sum _ fun k _ => (ih q k).mul (h k r)
  intro L
  change AnalyticAt ℂ (fun y => Matrix.trace (scaledM A y ^ L * colD a.model hp n)) p
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun q _ => Finset.analyticAt_fun_sum _ fun k _ => (ha L q k).mul analyticAt_const

theorem scaledM_zero (hm : m < a.s) (hu : u.re ≠ 0) : scaledM A 0 = fullA a.model m n z (par m a u) := by
  rw [scaledM, fullA, valueT, map_zero, value_zero A hm hu]

open scoped Matrix.Norms.Operator in
theorem factorT_one (hm : m < a.s) (hu : u.re ≠ 0) (hd : Tendsto (fun k : ℕ =>
      Distinct.ColumnTrace.Reduction.rest (base m n) (refV m n a.η) (fullA a.model m n z (par m a u)) ^ k) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × (ℂ × Variables n) => factorT A hp p.1 p.2) (atTop ×ˢ 𝓝 0) (𝓝 1) := by
  have h1 : ContinuousAt (scaledM A) 0 :=
    tendsto_pi_nhds.mpr fun q => tendsto_pi_nhds.mpr fun r => ((scaledM_analytic A hm hu).self_of_nhds q r).continuousAt
  exact Projected.projected_trace h1 (lineT_continuous A) (scaledM_fix A) (x := base m n)
    (by rw [lineT_zero]; exact refV_base) (D := colD a.model hp n) (by rw [lineT_zero]; exact colD_keeps a.model hp n)
    (by rw [lineT_zero, scaledM_zero A hm hu]; exact hd)

theorem openedP_product (L : ℕ) :
    openedP a.model z hp (par m a u) L =ᶠ[𝓝 (0 : ℂ × Variables n)] fun p => valueT A p ^ L * factorT A hp L p := by
  have hc : Tendsto (shiftL a.model n) (𝓝 0) (𝓝 0) := by
    have h := (shiftL a.model n).continuous.tendsto 0
    rwa [map_zero] at h
  filter_upwards [hc.eventually A.simple] with p h
  have hn : valueT A p ≠ 0 := h.nonzero
  rw [openedP, factorT, scaledM, smul_pow, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
    inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero L hn), one_mul]

include A in
theorem log_openedP (hm : m < a.s) (hu : u.re ≠ 0) (hg : scalar m (weights a.model).η (par m a u) ≠ 0) {L : ℕ} (hL : n < L) :
    AnalyticAt ℂ (fun p => Complex.log (openedP a.model z hp (par m a u) L p)) (0 : ℂ × Variables n) := by
  have ha : AnalyticAt ℂ (openedP a.model z hp (par m a u) L (n := n)) 0 :=
    (((valueT_analytic A).pow L).mul ((factorT_analytic A hp hm hu).self_of_nhds L)).congr (openedP_product A hp L).symm
  refine ha.clog ?_
  change openedP a.model z hp (par m a u) L (0, (0 : Variables n)) ∈ Complex.slitPlane
  rw [openedP_start a.model z hp hg]
  exact Highest.OpenEnd.in_slit a.model z hL

/-- The mixed derivatives of L⁻¹ log of the closed trace converge to those of log Λ. -/
theorem mixed_openedP (hm : m < a.s) (hu : u.re ≠ 0) (hd : Tendsto (fun k : ℕ =>
      Distinct.ColumnTrace.Reduction.rest (base m n) (refV m n a.η) (fullA a.model m n z (par m a u)) ^ k) atTop (𝓝 0))
    {ι : Type} [LinearOrder ι] (e : ι → ℂ × Variables n) (S : Finset ι) :
    Tendsto (fun L : ℕ => Jets.mixed e S (fun p => Complex.log (openedP a.model z hp (par m a u) L p)) 0 / (L:ℂ)) atTop
      (𝓝 (Jets.mixed e S (fun p => Complex.log (valueT A p)) 0)) := by
  have h := Projected.mixed_limit (valueT_analytic A) (by positivity : 0 < 2 * Real.cosh (z/2)) (valueT_zero A hm hu)
    (factorT_analytic A hp hm hu) (factorT_one A hp hm hu hd) e S
  refine h.congr fun L => ?_
  have he : (fun p => Complex.log (openedP a.model z hp (par m a u) L p)) =ᶠ[𝓝 0]
      fun p => Complex.log (valueT A p ^ L * factorT A hp L p) :=
    (openedP_product A hp L).mono fun _ ht => congrArg Complex.log ht
  rw [(Distinct.ColumnTrace.Jets.congr e he S).self_of_nhds]

/-- The mixed derivative of log Λ in the directions of `ExtraResponse`. -/
theorem mixed_valueT (hm : m < a.s) (hu : u.re ≠ 0) :
    Jets.mixed (Projected.dirs direction) (Projected.indices Finset.univ) (fun p => Complex.log (valueT A p)) 0 =
      Jets.mixed (Extra.displacement a.η n) Finset.univ (fun l => Complex.log (A.value l)) 0 := by
  have h0 : A.value 0 ∈ Complex.slitPlane := by
    have h1 := valueT_zero A hm hu
    rw [valueT, map_zero] at h1
    rw [h1]
    exact Complex.ofReal_mem_slitPlane.mpr (by positivity)
  have h1 : AnalyticAt ℂ (fun l => Complex.log (A.value l)) (shiftL a.model n 0) := by
    rw [map_zero]; exact (value_analytic A).clog h0
  rw [indices_univ]
  refine (mixed_comp (shiftL a.model n) (Projected.dirs direction) h1 Finset.univ).trans ?_
  rw [map_zero, show (fun i => shiftL a.model n (Projected.dirs direction i)) = Extra.displacement a.η n from
    funext (shiftL_dirs a n)]

open Gibbs.Bond in
/-- The limit for a general extra pair with decaying passes. -/
theorem mean_limit (hm : m < a.s) (hu : u.re ≠ 0) (hg : scalar m (weights a.model).η (par m a u) ≠ 0)
    (hd : Tendsto (fun k : ℕ =>
      Distinct.ColumnTrace.Reduction.rest (base m n) (refV m n a.η) (fullA a.model m n z (par m a u)) ^ k) atTop (𝓝 0)) :
    Tendsto (fun L : ℕ => iteratedDeriv n (fun b : ℝ => Opp.finiteMean hp b z (Real.cos a.t) L (par m a u)) 0) atTop
      (𝓝 (Jets.mixed (Extra.displacement a.η n) Finset.univ (fun l => Complex.log (A.value l)) 0)) := by
  have h := mixed_openedP A hp hm hu hd (Projected.dirs direction) (Projected.indices Finset.univ)
  rw [mixed_valueT A hm hu] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop n] with L hL
  have h1 := Projected.coeff direction _ (x := (0 : Variables n)) (log_openedP A hp hm hu hg hL) Finset.univ
  have h2 := answerP_jet a.model z hp hg hL Finset.univ
  rw [answerP_eq, Finset.card_univ, Fintype.card_fin, h1] at h2
  simp only [Opp.finiteMean]
  rw [iteratedDeriv_div_const]
  exact congrArg (fun w : ℂ => w / (L:ℂ)) h2.symm

end limit

section strict
open Step61.Site.Fusion.Spin.MetricForm
open Product.PassNorm (Admissible)
variable {M : ℕ} {phaseBit : Bool} {u : ℂ}

theorem finiteMean_eta {η η' : ℂ} (h : η = η') (hp : Interior m η) (hp' : Interior m η') (b z Δ : ℝ) (L : ℕ) (v : ℂ) :
    Opp.finiteMean hp b z Δ L v = Opp.finiteMean hp' b z Δ L v := by
  subst h
  rfl

/-- **The second line of (3.19) on the finite chain** (05_column.tex:49-67): for every angle t = πp/s, every dimension M+2 with a
strict phase φ, all real z, every centre u = x + i(φ+y), x ≠ 0, in the strip of that phase, and every order n, the n-th
derivatives in b at b = 0 of the means of L⁻¹∂_λ of the pass of the extra pair in the open chain of L sites converge, as L → ∞, to
∂_{β_1}⋯∂_{β_n}∂_λ log Λ at zero displacements, for any analytic continuation Λ of the leading eigenvalue.  No premise on the
infinite chain is used. -/
theorem extra_trace (a : Angle) (z : ℝ) (hu : u.re ≠ 0) (ha : Admissible (M+1) phaseBit a.t (u.im - Line.phase phaseBit))
    (hi : Interior (M+1) (Line.anisotropy a.t)) (n : ℕ) (A : Extra.Line n (M+1) a z u) :
    Tendsto (fun L => iteratedDeriv n (fun b : ℝ =>
        Opp.finiteMean hi b z (Real.cos a.t) L (Inversion.Reorder.Fusion.Twisted.start M a.t u)) 0) atTop
      (𝓝 (Jets.mixed (Extra.displacement a.η n) Finset.univ (fun l => Complex.log (A.value l)) 0)) := by
  have hp : Interior (M+1) (weights a.model).η := interior_of (angle_eta a) ha
  have h := mean_limit A hp (size_lt a ha) hu (scalar_ne (angle_eta a) (par_point a M phaseBit u) hu)
    (strict_decay a n z hu ha)
  refine h.congr fun L => ?_
  rw [par_start]
  exact congrArg (fun f : ℝ → ℂ => iteratedDeriv n f 0) (funext fun b => finiteMean_eta (angle_eta a) hp hi b z _ L _)

end strict

#print axioms mixed_openedP
#print axioms mean_limit
#print axioms extra_trace
end XXZ.AnnalsGibbs.TBA.Bridge.PairCol
end
