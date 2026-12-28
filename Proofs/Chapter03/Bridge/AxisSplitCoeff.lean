import Bridge.AxisSplitEigen
import Bridge.AxisSplitRat
import AnnalsGibbs.Reorder

/-!
The displaced products of two fused transfer matrices as double rows, for a general weight φ (04_inversion.tex:170-192, 320-323).

* `Reg`: functions a(v, s) for which a(v, 0) and ∂_s a(v, 0) are continuous in v, such as f(v+s/4) and f(v-s/4) for an analytic
  function f, their products and finite sums.  They are bounded locally uniformly in v (`Reg.bounded`).
* `split_localF`: `split_of_ring` for the local matrices `localF` at v(ζ) and coefficients with the property `Reg`.
* `ring_per`: the product of two traces with a twist, at v + η + s/4 and v - s/4, is a double row.
* `ring_open`: the same for the transfer matrices of open chains, if the reflected exchange relation holds in the form of
  `Reorder.Sine.regroup`, `Reorder.Linear.regroup`; the exchange coefficients do not depend on s.
-/

set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion
open Step61.Site.Fusion.Spin.Pass (Bits words coefficient)
open Step61.Site.Fusion.Spin.MetricForm (DoubleIndex)
open Step61.Site.Fusion.Spin.Exchange (PairMatrix)
open Gibbs Gibbs.Centered Gibbs.Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (Aux chainK path)
open StringsIX.Resonance.Opp.General (mult scale scale_cast rn_ne)
open _root_.XXZ.AnnalsGibbs.Inversion.Reorder (Terms)

/-! ### Functions of v and of the displacement -/

section Regular
variable {V : Set ℂ} {a a' : ℂ → ℂ → ℂ}

/-- a(v, s) is differentiable in s at s = 0 for v in V, and a(v, 0) and ∂_s a(v, 0) are continuous in v. -/
structure Reg (V : Set ℂ) (a : ℂ → ℂ → ℂ) : Prop where
  diff : ∀ v ∈ V, DifferentiableAt ℂ (a v) 0
  val : ContinuousOn (fun v => a v 0) V
  der : ContinuousOn (fun v => deriv (a v) 0) V

theorem Reg.const {k : ℂ → ℂ} (h : ContinuousOn k V) : Reg V fun v _ => k v :=
  ⟨fun _ _ => differentiableAt_const _,h,by simpa only [deriv_const] using continuousOn_const⟩

theorem Reg.mul (h : Reg V a) (k : Reg V a') : Reg V fun v s => a v s * a' v s :=
  ⟨fun v hv => (h.diff v hv).mul (k.diff v hv),h.val.mul k.val,
    ((h.der.mul k.val).add (h.val.mul k.der)).congr fun v hv => ((h.diff v hv).hasDerivAt.mul (k.diff v hv).hasDerivAt).deriv⟩

theorem Reg.sum {J : Type} (S : Finset J) {a : J → ℂ → ℂ → ℂ} (h : ∀ j ∈ S, Reg V (a j)) :
    Reg V fun v s => ∑ j ∈ S, a j v s :=
  ⟨fun v hv => DifferentiableAt.fun_sum fun j hj => (h j hj).diff v hv,continuousOn_finsetSum _ fun j hj => (h j hj).val,
    (continuousOn_finsetSum S fun j hj => (h j hj).der).congr fun v hv =>
      (HasDerivAt.fun_sum fun j hj => ((h j hj).diff v hv).hasDerivAt).deriv⟩

private theorem shift_deriv {f : ℂ → ℂ} {v : ℂ} (hf : AnalyticAt ℂ f v) (k : ℂ) :
    HasDerivAt (fun s : ℂ => f (v+k*s)) (deriv f v * k) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => v+k*s) k 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul k).const_add v
  exact hf.differentiableAt.hasDerivAt.comp_of_eq (0:ℂ) h1 (by rw [mul_zero,add_zero])

private theorem Reg.shift {f : ℂ → ℂ} (hf : ∀ v ∈ V, AnalyticAt ℂ f v) (k : ℂ) : Reg V fun v s => f (v+k*s) := by
  refine ⟨fun v hv => (shift_deriv (hf v hv) k).differentiableAt,?_,?_⟩
  · simp only [mul_zero,add_zero]
    exact fun v hv => (hf v hv).continuousAt.continuousWithinAt
  · exact ((show ContinuousOn (deriv f) V from fun v hv => (hf v hv).deriv.continuousAt.continuousWithinAt).mul
      (continuousOn_const (c:=k))).congr fun v hv => (shift_deriv (hf v hv) k).deriv

theorem Reg.plus {f : ℂ → ℂ} (hf : ∀ v ∈ V, AnalyticAt ℂ f v) : Reg V fun v s => f (v+s/4) := by
  have h := Reg.shift hf (1/4)
  simpa only [show ∀ s : ℂ, 1/4*s = s/4 from fun s => by ring] using h

theorem Reg.minus {f : ℂ → ℂ} (hf : ∀ v ∈ V, AnalyticAt ℂ f v) : Reg V fun v s => f (v-s/4) := by
  have h := Reg.shift hf (-1/4)
  simpa only [show ∀ v s : ℂ, v+-1/4*s = v-s/4 from fun v s => by ring] using h

/-- Finitely many such functions are bounded together with their derivatives near every point. -/
theorem Reg.bounded {J : Type} [Fintype J] {a : J → ℂ → ℂ → ℂ} (h : ∀ j, Reg V (a j)) (hV : IsOpen V) {v : ℂ → ℂ} {ζ₀ : ℂ}
    (hv : ContinuousAt v ζ₀) (h0 : v ζ₀ ∈ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ζ in 𝓝 ζ₀, ∀ j, ‖a j (v ζ) 0‖ + ‖deriv (a j (v ζ)) 0‖ ≤ C := by
  let F (u : ℂ) : ℝ := ∑ j, (‖a j u 0‖ + ‖deriv (a j u) 0‖)
  have h1 : ContinuousOn F V := continuousOn_finsetSum _ fun j _ => (h j).val.norm.add (h j).der.norm
  have hF : ContinuousAt (fun ζ => F (v ζ)) ζ₀ := (h1.continuousAt (hV.mem_nhds h0)).comp hv
  have hp (u : ℂ) : 0 ≤ F u := sum_nonneg fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨F (v ζ₀) + 1,by linarith [hp (v ζ₀)],?_⟩
  filter_upwards [hF.eventually (gt_mem_nhds (lt_add_one _))] with ζ hζ j
  exact (single_le_sum (f:=fun j => ‖a j (v ζ) 0‖ + ‖deriv (a j (v ζ)) 0‖)
    (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (mem_univ j)).trans hζ.le

end Regular

/-! ### The local matrices -/

section Local
variable {V : Set ℂ} {φ : ℂ → ℂ} {M : ℕ} {η : ℂ}

theorem blockF_analytic (hφ : ∀ v, AnalyticAt ℂ φ v) (M : ℕ) (η : ℂ) (a b : Bool) (i j : Fin (M+1)) (v : ℂ) :
    AnalyticAt ℂ (fun v => blockF φ M η v a b i j) v := by
  simp only [blockF,locF,Matrix.of_apply]
  have h1 (k : ℂ) : AnalyticAt ℂ (fun v : ℂ => φ (v+k)) v := (hφ _).comp (f:=fun v : ℂ => v+k) (by fun_prop)
  exact ((h1 _).mul analyticAt_const).add analyticAt_const

theorem reg_localF (hφ : ∀ v, AnalyticAt ℂ φ v) (hg : ∀ u ∈ V, scalarF φ M η u ≠ 0) (a : Letter) (i j : Aux M) :
    Reg V fun u s => localF φ M η u a s i j := by
  have h1 : ContinuousOn (fun u => (scalarF φ M η u)⁻¹) V := by
    refine ContinuousOn.inv₀ (fun u _ => ContinuousAt.continuousWithinAt ?_) hg
    exact (((hφ _).comp (f:=fun u : ℂ => u + ((M+1:ℕ):ℂ)*η) (by fun_prop)).mul (hφ u)).continuousAt
  have h2 (c : Bool) : Reg V fun u s => blockF φ M η (u+η+s/4) a.1 c i.1 j.1 := by
    have h := Reg.plus (V:=V) (f:=fun u => blockF φ M η (u+η) a.1 c i.1 j.1) fun u _ =>
      (blockF_analytic hφ M η a.1 c i.1 j.1 (u+η)).comp (f:=fun u : ℂ => u+η) (by fun_prop)
    simpa only [add_right_comm _ _ η] using h
  have h3 (c : Bool) : Reg V fun u s => blockF φ M η (u-s/4) c a.2 i.2 j.2 :=
    Reg.minus fun u _ => blockF_analytic hφ M η c a.2 i.2 j.2 u
  have h := (Reg.const h1).mul (Reg.sum univ fun c _ => (h2 c).mul (h3 c))
  simpa only [localF,Matrix.smul_apply,Matrix.sum_apply,Spin.Pass.pair,Matrix.of_apply,smul_eq_mul] using h

/-- The derivative of one local matrix, as an operator on one site, is bounded locally uniformly in the spectral parameter. -/
theorem der_bounded (hφ : ∀ v, AnalyticAt ℂ φ v) (hg : ∀ u ∈ V, scalarF φ M η u ≠ 0) (hV : IsOpen V) {v : ℂ → ℂ} {ζ₀ : ℂ}
    (hv : ContinuousAt v ζ₀) (h0 : v ζ₀ ∈ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ζ in 𝓝 ζ₀, ∑ i, ∑ j, ‖derC (localF φ M η (v ζ)) 0 1 false i j‖ ≤ C := by
  let F (u : ℂ) : ℝ := ∑ i, ∑ j, ‖derC (localF φ M η u) 0 1 false i j‖
  have h1 (i j : Aux M) : ContinuousAt (fun u => derC (localF φ M η u) 0 1 false i j) (v ζ₀) := by
    refine continuousAt_pi.mpr fun x => continuousAt_pi.mpr fun y => ?_
    have h2 : (fun u => derC (localF φ M η u) 0 1 false i j x y) =
        fun u => deriv (fun s => localF φ M η u (x 0,y 0) s i j) 0 := by
      funext u
      have h3 : path false x y = [(x 0,y 0)] := by 
        simp [path,StringsIX.Resonance.Opp.line,words,Product.order]
      rw [derC_zero]
      change deriv (fun s => chainK (localF φ M η u) (path false x y) s i j) 0 = _
      simp only [h3,StringsIX.Resonance.Opp.chainK_singleton]
    rw [h2]
    exact (reg_localF hφ hg (x 0,y 0) i j).der.continuousAt (hV.mem_nhds h0)
  have h2 : ContinuousAt F (v ζ₀) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (h1 i j).norm
  have hF : ContinuousAt (fun ζ => F (v ζ)) ζ₀ := h2.comp hv
  have hp (u : ℂ) : 0 ≤ F u := sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _
  refine ⟨F (v ζ₀) + 1,by linarith [hp (v ζ₀)],?_⟩
  filter_upwards [hF.eventually (gt_mem_nhds (lt_add_one _))] with ζ hζ
  exact hζ.le

end Local

/-! ### (3.14) for the local matrices of a weight -/

section Split
open Q.Generic
variable {T : Type} [Fintype T] {φ : ℂ → ℂ} {M : ℕ} {η : ℂ}
  {e f : Aux M → ℂ} {b z Δ ν gL gR : ℝ} {θ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))] {E : ∀ L, Sector L (m L) → ℝ}
  {W : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}
  {U V : Set ℂ} {A₀ A₁ P : Sigma (fun L => Sector L (m L)) → ℂ → ℂ} {D : ℕ → ℂ → ℂ} {c : ℂ}

/-- **(3.14) for a double row of the local matrices `localF`** at v(ζ), with coefficients that are regular in v and in the
displacement. -/
theorem split_localF (per : Bool) (l r : T → Aux M × Aux M) (hU : IsOpen U) (hc : c ≠ 0) (hφ : ∀ v, AnalyticAt ℂ φ v)
    (hV : IsOpen V) {v : ℂ → ℂ} (hv : Continuous v) (hUV : ∀ ζ ∈ U, v ζ ∈ V) (hg : ∀ u ∈ V, scalarF φ M η u ≠ 0)
    {a : T → ℂ → ℂ → ℂ} (ha : ∀ t, Reg V (a t)) (hf : ∀ n, SplitIX.Factors U (A₀ n) (A₁ n) (D n.1) (P n))
    (hring : ∀ ζ ∈ U, ∀ L i, ∀ᶠ y in 𝓝 (0:ℂ), ringR per (localF φ M η (v ζ)) (fun t => a t (v ζ)) l r L (2*c*y) *ᵥ
      (liftVector (spinBasis (W L) i)).ofLp =
        (A₁ ⟨L,i⟩ (ζ+y) * A₀ ⟨L,i⟩ (ζ-y) / D L ζ) • (liftVector (spinBasis (W L) i)).ofLp)
    (hB : ∀ ζ ∈ U, ∃ B K δ : ℝ, Bulk (localF φ M η (v ζ)) e f b z Δ B K δ)
    (hp : ∀ ζ₀ ∈ U, ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ζ₀, ∀ n i j, ‖passR (localF φ M η (v ζ)) n false 0 i j‖ ≤ C)
    (hP : SplitIX.InMean (Boundary.thermal b E) U fun n ζ => P n ζ - 1)
    (hν : 0 < ν) (hν' : ν < 1) (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i, reduced Δ gL gR (θ L) periodic L *ᵥ (liftVector (spinBasis (W L) i)).ofLp =
        (E L i:ℂ) • (liftVector (spinBasis (W L) i)).ofLp) :
    DifferentiableOn ℂ (fun ζ => c * centreR (localF φ M η (v ζ)) e f b z Δ) U ∧
    SplitIX.InMean (Boundary.thermal b E) U fun n ζ => SplitIX.difference (scale per n.1) (A₀ n) (A₁ n) (D n.1) ζ -
      P n ζ * (c * centreR (localF φ M η (v ζ)) e f b z Δ) := by
  refine split_of_ring (H:=fun ζ => localF φ M η (v ζ)) (a:=fun ζ t => a t (v ζ)) per l r hU hc hf hring hB
    (fun ζ hζ t => (ha t).diff _ (hUV ζ hζ)) (fun ζ₀ h0 => ?_) hP hν hν' ht hz he
  obtain ⟨C₁,h1⟩ := hp ζ₀ h0
  obtain ⟨C₂,h2,h2'⟩ := der_bounded hφ hg hV hv.continuousAt (hUV ζ₀ h0)
  obtain ⟨C₃,h3,h3'⟩ := Reg.bounded ha hV hv.continuousAt (hUV ζ₀ h0)
  refine ⟨|C₁|+C₂+C₃,by positivity,?_⟩
  filter_upwards [h1,h2',h3'] with ζ k1 k2 k3
  have h4 := le_abs_self C₁
  have h5 := abs_nonneg C₁
  exact ⟨fun n i j => (k1 n i j).trans (by linarith),k2.trans (by linarith),fun t => (k3 t).trans (by linarith)⟩

end Split

/-! ### Periodic chains -/

section Periodic
open _root_.XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted (weight)
variable (φ : ℂ → ℂ) (M : ℕ) (η : ℂ)

/-- The trace over the auxiliary space of the product of the L-operators with the twist. -/
def traceF (θ : ℝ) (L : ℕ) (v : ℂ) : Physical L := ∑ i, weight θ M i • rowF φ M η v (1 : Equiv.Perm (Fin L)) i i

/-- The coefficient of the diagonal element t = (i, j) of the double pass. -/
def aPer (θ : ℝ) (t : Aux M) (_ _ : ℂ) : ℂ := (Q.twist θ ^ M)⁻¹ * (weight θ M t.1 * weight θ M t.2)

/-- Two traces at u + η + s/4 and u - s/4 as a double row. -/
theorem ring_per (θ : ℝ) (L : ℕ) (u s : ℂ) :
    ringR true (localF φ M η u) (fun t => aPer M θ t u) (fun t => (t,t)) (fun t => (t,t)) L s =
      ((Q.twist θ ^ M)⁻¹ * (scalarF φ M η u ^ L)⁻¹) • (traceF φ M η θ L (u+η+s/4) * traceF φ M η θ L (u-s/4)) := by
  have h (t : Aux M) : aPer M θ t u s • (backR true (localF φ M η u) L s (t,t) * passR (localF φ M η u) L false s t t) =
      ((Q.twist θ ^ M)⁻¹ * (scalarF φ M η u ^ L)⁻¹) • ((weight θ M t.1 • rowF φ M η (u+η+s/4) (1 : Equiv.Perm (Fin L)) t.1 t.1) *
        (weight θ M t.2 • rowF φ M η (u-s/4) (1 : Equiv.Perm (Fin L)) t.2 t.2)) := by
    change aPer M θ t u s • (1 * passR (localF φ M η u) L false s t t) = _
    rw [one_mul,passR_rows,show order false L = 1 from rfl,aPer,smul_smul,smul_mul_smul_comm,smul_smul]
    congr 1
    ring
  rw [ringR,sum_congr rfl fun t _ => h t,← Finset.smul_sum,Fintype.sum_prod_type,traceF,traceF,Finset.sum_mul_sum]

theorem reg_aPer {V : Set ℂ} (θ : ℝ) (t : Aux M) : Reg V (aPer M θ t) :=
  Reg.const (k:=fun _ => (Q.twist θ ^ M)⁻¹ * (weight θ M t.1 * weight θ M t.2)) continuousOn_const

end Periodic

/-! ### Open chains -/

section Open
variable (φ : ℂ → ℂ) (M : ℕ) (η : ℂ)

/-- The transfer matrix of an open chain with the boundary weight A. -/
def openF (L : ℕ) (v : ℂ) (A : Fin (M+1) → Fin (M+1) → ℂ) : Physical L :=
  ∑ i, ∑ j, A i j • (rowF φ M η v Fin.revPerm i j * rowF φ M η v 1 j i)

variable {M}

/-- The coefficient of the term t = (i, j, k, l, q, p) in the double row of an open chain. -/
def aOpen (K : ℂ → ℂ) (A₁ A₀ : ℂ → Fin (M+1) → Fin (M+1) → ℂ) (R : ℂ → PairMatrix M M) (t : Terms M M) (u s : ℂ) : ℂ :=
  K u * A₁ (u+s/4) t.1 t.2.1 * A₀ (u-s/4) t.2.2.1 t.2.2.2.1 *
    coefficient (R u) t.2.1 t.2.2.2.1 (t.1,t.2.2.1) t.2.2.2.2.1 t.2.2.2.2.2

/-- The entries of the pass in the reverse order. -/
def lOpen (t : Terms M M) : Aux M × Aux M := ((t.1,t.2.2.2.2.1.2),(t.2.1,t.2.2.2.2.2.2))

/-- The entries of the pass in the direct order. -/
def rOpen (t : Terms M M) : Aux M × Aux M := ((t.2.2.2.2.2.1,t.2.2.2.1),(t.2.2.2.2.1.1,t.2.2.1))

/-- **Two transfer matrices of an open chain at u + η + s/4 and u - s/4 as a double row**, if the reflected exchange relation
holds with the matrix R(u). -/
theorem ring_open (K : ℂ → ℂ) (A₁ A₀ : ℂ → Fin (M+1) → Fin (M+1) → ℂ) (R : ℂ → PairMatrix M M) (L : ℕ) (u s : ℂ)
    (hR : ∀ i j k l : Fin (M+1), (rowF φ M η (u+η+s/4) Fin.revPerm i j * rowF φ M η (u+η+s/4) 1 j i) *
      (rowF φ M η (u-s/4) Fin.revPerm k l * rowF φ M η (u-s/4) 1 l k) =
        ∑ q : DoubleIndex M M, ∑ p : DoubleIndex M M, coefficient (R u) j l (i,k) q p •
          ((rowF φ M η (u+η+s/4) Fin.revPerm i j * rowF φ M η (u-s/4) Fin.revPerm q.2 p.2) *
            (rowF φ M η (u+η+s/4) 1 p.1 q.1 * rowF φ M η (u-s/4) 1 l k) : Physical L)) :
    ringR false (localF φ M η u) (fun t => aOpen K A₁ A₀ R t u) lOpen rOpen L s =
      (K u * ((scalarF φ M η u ^ L)⁻¹)^2) •
        (openF φ M η L (u+η+s/4) (A₁ (u+s/4)) * openF φ M η L (u-s/4) (A₀ (u-s/4))) := by
  have h (t : Terms M M) : aOpen K A₁ A₀ R t u s • (backR false (localF φ M η u) L s (lOpen t) *
      passR (localF φ M η u) L false s (rOpen t).1 (rOpen t).2) =
      (K u * ((scalarF φ M η u ^ L)⁻¹)^2 * (A₁ (u+s/4) t.1 t.2.1 * A₀ (u-s/4) t.2.2.1 t.2.2.2.1) *
        coefficient (R u) t.2.1 t.2.2.2.1 (t.1,t.2.2.1) t.2.2.2.2.1 t.2.2.2.2.2) •
          ((rowF φ M η (u+η+s/4) Fin.revPerm t.1 t.2.1 * rowF φ M η (u-s/4) Fin.revPerm t.2.2.2.2.1.2 t.2.2.2.2.2.2) *
            (rowF φ M η (u+η+s/4) 1 t.2.2.2.2.2.1 t.2.2.2.2.1.1 * rowF φ M η (u-s/4) 1 t.2.2.2.1 t.2.2.1) : Physical L) := by
    change aOpen K A₁ A₀ R t u s • (passR (localF φ M η u) L true s (lOpen t).1 (lOpen t).2 *
      passR (localF φ M η u) L false s (rOpen t).1 (rOpen t).2) = _
    rw [passR_rows,passR_rows,show order true L = Fin.revPerm from rfl,show order false L = 1 from rfl,smul_mul_smul_comm,
      smul_smul,aOpen]
    simp only [lOpen,rOpen]
    congr 1
    ring
  rw [ringR,sum_congr rfl fun t _ => h t,openF,openF]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,hR,Finset.smul_sum,smul_smul,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ =>
    sum_congr rfl fun q _ => sum_congr rfl fun q' _ => sum_congr rfl fun p _ => sum_congr rfl fun p' _ => ?_
  congr 1
  ring

theorem reg_aOpen {V : Set ℂ} {K : ℂ → ℂ} {A₁ A₀ : ℂ → Fin (M+1) → Fin (M+1) → ℂ} {R : ℂ → PairMatrix M M}
    (hK : ContinuousOn K V) (h1 : ∀ i j, ∀ v ∈ V, AnalyticAt ℂ (fun v => A₁ v i j) v)
    (h0 : ∀ i j, ∀ v ∈ V, AnalyticAt ℂ (fun v => A₀ v i j) v)
    (hR : ∀ i l u q p, ContinuousOn (fun v => coefficient (R v) i l u q p) V) (t : Terms M M) : Reg V (aOpen K A₁ A₀ R t) :=
  (((Reg.const hK).mul (Reg.plus (h1 _ _))).mul (Reg.minus (h0 _ _))).mul (Reg.const (hR _ _ _ _ _))

end Open

/-! ### Eigenvalues -/

/-- The product of two operators on a common eigenvector. -/
theorem product_action {L : ℕ} {F₁ F₀ S : Physical L} {x : Inversion.Reorder.State L} {a₁ a₀ D : ℂ}
    (hS : S = D⁻¹ • (F₁ * F₀)) (h1 : Inversion.Reorder.op F₁ x = a₁ • x) (h0 : Inversion.Reorder.op F₀ x = a₀ • x) :
    S *ᵥ x.ofLp = (a₁ * a₀ / D) • x.ofLp := by
  have k1 : F₁ *ᵥ x.ofLp = a₁ • x.ofLp := congrArg WithLp.ofLp h1
  have k0 : F₀ *ᵥ x.ofLp = a₀ • x.ofLp := congrArg WithLp.ofLp h0
  rw [hS,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,k0,Matrix.mulVec_smul,k1,smul_smul,smul_smul]
  congr 1
  ring

#print axioms Reg.bounded
#print axioms der_bounded
#print axioms split_localF
#print axioms ring_per
#print axioms ring_open
#print axioms reg_aOpen
#print axioms product_action
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end
