import XXZ.PhaseThreeAxisComponent
import XXZ.FcLiftedPencil

/-! Exterior D.6 / continuation24 R1.5. Local analytic eigenvalue on a
component meeting the reference fibre once. The partial derivative step
is the one from lean/XXZ/RegularRootCover.lean, lines 274–281. -/
noncomputable section
open Polynomial Matrix Set Filter
open scoped Classical Topology
namespace XXZ.Arithmetic.Axis
open Step33 Step37 Step61.Fixed.Comparison Exterior

variable {n : ℕ} {Y : Set ℂ} {a : ℂ}

theorem pencil_mem (n : ℕ) (ha : ‖Complex.exp (-a)‖ < 1) (t : ℂ) :
    pencil n a t ∈ fcAlgebra n (2*Complex.cosh a) :=
  Subalgebra.sum_mem _ fun _ _ => Subalgebra.smul_mem _ (value_mem _ ha _) _

theorem analytic_pencil (n : ℕ) (ha : ‖Complex.exp (-a)‖ < 1) (t : ℂ)
    (s u : Word n) : AnalyticAt ℂ (fun y => pencil n y t s u) a := by
  have he : AnalyticAt ℂ (fun y => Complex.exp (-y)) a := analyticAt_id.neg.cexp'
  have c (p : ℤ[X]) : AnalyticAt ℂ (fun y => numericC (Complex.exp (-y)) p) a := by
    change AnalyticAt ℂ (fun y => Polynomial.eval₂ (Int.castRingHom ℂ)
      (Complex.exp (-y)) p) a
    simp_rw [←eval_map,←coe_aeval_eq_eval]
    exact he.aeval_polynomial _
  have cn (k : ℕ) : AnalyticAt ℂ
      (fun y => normalizedBaxter n (Complex.exp (-y)) k s u) a :=
    ((c (denominator n k)).inv (denominator_ne_complex _ _
      (Complex.exp_ne_zero _) ha)).mul (c (cleared n k s u))
  have cs (i : Fin (2*n+1)) : AnalyticAt ℂ (fun y => samples n y i s u) a := by
    let B (y : ℂ) := ∑ j : Fin (2*n+1), (i.val:ℂ)^j.val •
      normalizedBaxter n (Complex.exp (-y)) (min j.val (2*n-j.val))
    have h : AnalyticAt ℂ (fun y => B y s u) a := by
      simp only [B, Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul]
      exact Finset.analyticAt_fun_sum _ fun j _ =>
        analyticAt_const.mul (cn (min j.val (2*n-j.val)))
    apply h.congr
    filter_upwards [he.continuousAt.norm.eventually (gt_mem_nhds ha)] with y hy
    exact congrArg (fun M : Sq n ℂ => M s u) (value_sum n hy i.val).symm
  simp only [pencil, Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul]
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (cs i)

theorem analytic_char {A : ℂ → Sq n ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) a) (b : ℂ) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => (A v.1).charpoly.eval v.2) (a,b) := by
  have he (M : Sq n ℂ) (e : ℂ) :
      M.charpoly.eval e = (e • (1 : Sq n ℂ) - M).det := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, mul_ite]
  simp only [he,Matrix.det_apply',Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have ca (i j : Word n) : AnalyticAt ℂ (fun v : ℂ × ℂ => A v.1 i j) (a,b) :=
    (hA i j).comp (f:=fun v : ℂ × ℂ => v.1) (x:=(a,b)) analyticAt_fst
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ =>
      (analyticAt_snd.mul analyticAt_const).sub
        (ca (σ i) i))

theorem simple_deriv {P : ℂ[X]} {b : ℂ} (hm : P.rootMultiplicity b = 1) :
    P.IsRoot b ∧ P.derivative.eval b ≠ 0 := by
  obtain ⟨ne,h⟩ := rootMultiplicity_pos'.mp (show 0 < P.rootMultiplicity b by simp [hm])
  exact ⟨h,fun e => (lt_irrefl (1:ℕ)) (((one_lt_rootMultiplicity_iff_isRoot ne).mpr
    ⟨h,e⟩).trans_eq hm)⟩

theorem isRoot_weight (p : graph n Y) (sm : ‖Complex.exp (-(proj p).val)‖ < 1)
    (t : ℂ) : (pencil n (proj p).val t).charpoly.IsRoot (weight t p) :=
  (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp
    ((Bethe.spectral_root_iff _ _).mpr ((spectrum_iff sm p.val.2).mp p.property t))

theorem Single.branch {p : graph n Y} (h : Single p) {r : ℝ}
    (hr : 0 < r) (he : (proj p).val = r) (hc : IsCompact Y) (hp : IsPreconnected Y)
    (sm : ∀ z ∈ Y, ‖Complex.exp (-z)‖ < 1) (y : Y) :
    ∃ (t : ℂ) (f : ℂ → ℂ), AnalyticAt ℂ f y.val ∧
      (pencil n y.val t).charpoly.rootMultiplicity (f y.val) = 1 ∧
      (∀ᶠ z in 𝓝 y.val, (pencil n z t).charpoly.IsRoot (f z)) ∧
      (∀ᶠ z in 𝓝 y, ∀ u : graph n Y, proj u = z →
        (u ∈ connectedComponent p ↔ f z.val = weight t u)) := by
  obtain ⟨q,hq,cq,sq,t,hm,sep⟩ := h.simple hr he hc hp sm y
  let H (v : ℂ × ℂ) := (pencil n v.1 t).charpoly.eval v.2
  let e := weight t q
  have hh : AnalyticAt ℂ H (y.val,e) :=
    analytic_char (A:=fun z => pencil n z t) (analytic_pencil n (sm _ y.property) t) e
  have hd : fderiv ℂ H (y.val,e) (0,1) =
      (pencil n y.val t).charpoly.derivative.eval e := by
    have c : HasDerivAt (fun z : ℂ => (y.val,z)) (0,1) e :=
      HasDerivAt.prodMk (hasDerivAt_const e y.val) (hasDerivAt_id e)
    exact (hh.differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f:=fun z : ℂ => (y.val,z)) _ c).unique ((pencil n y.val t).charpoly.hasDerivAt e)
  obtain ⟨f,hf,h0,root,uniq⟩ := exists_analytic_implicit_simple_root hh
    (simple_deriv hm).1 (hd.trans_ne (simple_deriv hm).2)
  refine ⟨t,f,hf,by rw [h0];exact hm,root,?_⟩
  let _ : CompactSpace (graph n Y) := isCompact_iff_compactSpace.mp (graph_compact n hc sm)
  have cp : Continuous (proj (n:=n) (Y:=Y)) := continuous_fst.comp continuous_subtype_val
  have cv : Continuous (fun u : graph n Y => (proj u).val) := continuous_subtype_val.comp cp
  have cw : Continuous (weight (n:=n) (Y:=Y) t) := by unfold weight; fun_prop
  have cl := component_open hc hp sm p
  have ev : ∀ᶠ z in 𝓝 y, ∀ u ∈ proj (n:=n) ⁻¹' ({z} : Set Y),
      u ∈ connectedComponent p ↔ f (proj u).val = weight t u := by
    apply cp.isClosedMap.eventually_nhds_fiber
    intro u hu
    change proj u = y at hu
    by_cases e' : u ∈ connectedComponent p
    · have eq := sq u hu e'
      subst u
      have c : Tendsto (fun v : graph n Y => ((proj v).val,weight t v))
          (𝓝 q) (𝓝 (y.val,e)) := by
        rw [←hq]
        exact (cv.prodMk cw).continuousAt
      filter_upwards [c.eventually uniq, cl.isOpen.mem_nhds cq] with v hv hmem
      exact iff_of_true hmem (hv (isRoot_weight v (sm _ (proj v).property) t))
    · have cf : ContinuousAt (fun v : graph n Y => f (proj v).val) u :=
        (show ContinuousAt f (proj u).val by rw [hu];exact hf.continuousAt).comp (f:=fun v : graph n Y => (proj v).val) cv.continuousAt
      have ne : f (proj u).val ≠ weight t u := by
        rw [hu,h0]
        exact fun eq => e' ((sep u hu eq.symm).symm ▸ cq)
      filter_upwards [(cf.ne_iff_eventually_ne cw.continuousAt).mp ne,
        cl.isClosed.isOpen_compl.mem_nhds e'] with v hv hmem
      exact iff_of_false hmem hv
  filter_upwards [ev] with z hz u hu
  simpa only [hu] using hz u hu

end XXZ.Arithmetic.Axis
end
