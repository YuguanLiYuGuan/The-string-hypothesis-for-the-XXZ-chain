import XXZ.PhaseThreeRadiusGram
import XXZ.PhaseThreePrimitiveSplit
import XXZ.Step36Pencil

/-! Step 31, trace and exterior check T1. The projection in
    Step61.Fixed.Comparison.exists_coordinates is defined over ℚ[X].
    Its specialization therefore gives analytic coordinates at the centre,
    even if the interpolating family becomes dependent there.
    Compare ../lean/XXZ/Step25Incident.across and Step31Trace.full_order. -/

noncomputable section
open Polynomial Matrix Filter
open scoped Topology Classical
namespace XXZ.Arithmetic.Axis
open Step22 Step33 Step37 Step61.Fixed Step61.Fixed.Comparison

variable {n : ℕ}

def atX (a : OrderBasis n) (x : ℂ) (i : Word n) :=
  (matrices a i).map (eval₂RingHom (algebraMap ℚ ℂ) x)

def coord (x : ℂ) (p : Form n) (M : Sq n ℂ) : ℂ :=
  ∑ i, ∑ j, M i j * eval₂RingHom (algebraMap ℚ ℂ) x (p (Matrix.single i j 1))

theorem coord_basis (x : ℂ) (p : Form n) (a : OrderBasis n) (k : Word n) :
    coord x p (atX a x k) = eval₂RingHom (algebraMap ℚ ℂ) x (p (matrices a k)) := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single (matrices a k)]
  simp only [map_sum, coord, atX, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_mul, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem coord_span (x : ℂ) {p : Word n → Form n} {a : OrderBasis n}
    (hp : ∀ i j, p i (matrices a j) = if j = i then 1 else 0)
    {M : Sq n ℂ} (hM : M ∈ fcAlgebra n x) :
    ∑ i, coord x (p i) M • atX a x i = M := by
  have sp : M ∈ Submodule.span ℂ (Set.range (atX a x)) :=
    Exterior.specialized_span a x hM
  obtain ⟨c, h⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp sp
  rw [←h]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun b : ℂ => b • atX a x i)
  calc
    _ = ∑ j, c j * coord x (p i) (atX a x j) := by
      simp only [coord, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = c i := by simp [coord_basis, hp, apply_ite]

theorem coord_analytic {x : ℂ → ℂ} {a : ℂ} (hx : AnalyticAt ℂ x a) (p : Form n)
    {M : ℂ → Sq n ℂ} (h : ∀ i j, AnalyticAt ℂ (fun t => M t i j) a) :
    AnalyticAt ℂ (fun t => coord (x t) p (M t)) a := by
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (h i j).mul ?_
  change AnalyticAt ℂ (fun t => Polynomial.eval₂ (algebraMap ℚ ℂ) (x t)
    (p (Matrix.single i j 1))) a
  simp_rw [← eval_map]
  exact Pencil.analyticAt_eval_comp _ hx

theorem basis_gram (a : OrderBasis n) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ x : ℂ, traceGram (atX a x) = r * (polyC (xxzPoly n)).eval x := by
  obtain ⟨r,hr,he⟩ := orderGram_multiple a
  refine ⟨r,by exact_mod_cast hr,fun x => ?_⟩
  unfold atX matrices
  rw [grm_traceGram_map]
  change eval₂RingHom (algebraMap ℚ ℂ) x (orderGram a) = _
  rw [he,map_mul]
  change Polynomial.eval₂ (algebraMap ℚ ℂ) x (C r) * Polynomial.eval₂
    (algebraMap ℚ ℂ) x ((xxzPoly n).map (Int.castRingHom ℚ)) = _
  rw [Polynomial.eval₂_C,← eval_map,Polynomial.map_map,
    show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
      Subsingleton.elim _ _]
  simp [polyC]

/-- Local observations are holomorphic at the point of collision.
    The algebra membership and the evaluation identity are required
    only off the point. No local trivialization of eigenvectors is used. -/
structure Observations (n : ℕ) (x f : ℂ → ℂ) (a : ℂ) where
  B : ℂ → Word n → Sq n ℂ
  scalar : ℂ → ℂ
  analytic : ∀ k i j, AnalyticAt ℂ (fun t => B t k i j) a
  hol : AnalyticAt ℂ scalar a
  member : ∀ᶠ t in 𝓝[≠] a, ∀ k, B t k ∈ fcAlgebra n (x t)
  value : ∀ᶠ t in 𝓝[≠] a, f t = traceGram (B t) * scalar t

variable {x f : ℂ → ℂ} {a : ℂ}

theorem across {u v : ℂ → ℂ} (hu : ContinuousAt u a)
    (hv : ContinuousAt v a) (h : u =ᶠ[𝓝[≠] a] v) : u =ᶠ[𝓝 a] v := by
  have eq := tendsto_nhds_unique_of_eventuallyEq
    (hu.continuousWithinAt (s := {a}ᶜ)) (hv.continuousWithinAt (s := {a}ᶜ)) h
  filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz
  by_cases e : z = a
  · simpa [e] using eq
  · exact hz e

theorem Observations.factor (o : Observations n x f a)
    (hx : AnalyticAt ℂ x a) (hf : AnalyticAt ℂ f a) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u a ∧
      ∀ᶠ t in 𝓝 a, f t = (polyC (xxzPoly n)).eval (x t) * u t := by
  let b := rb_basis n (fullRank_all n)
  obtain ⟨p,hp⟩ := exists_coordinates b
  obtain ⟨r,_,hr⟩ := basis_gram b
  let T (t : ℂ) := Matrix.of (fun i j => coord (x t) (p i) (o.B t j))
  have hT : AnalyticAt ℂ (fun t => (T t).det) a :=
    analytic_det fun i j => coord_analytic hx (p i) (o.analytic j)
  let u := fun t => (T t).det^2 * r * o.scalar t
  have hu : AnalyticAt ℂ u a := ((hT.pow 2).mul analyticAt_const).mul o.hol
  refine ⟨u,hu,?_⟩
  apply across hf.continuousAt ((Pencil.analyticAt_eval_comp _ hx).mul hu).continuousAt
  filter_upwards [o.member,o.value] with t hm he
  have eq : ∀ j, o.B t j = ∑ i, T t i j • atX b (x t) i :=
    fun j => (coord_span (x t) hp (hm j)).symm
  change f t = _ * u t
  rw [he,grm_traceGram_transition _ _ (T t) eq,hr]
  unfold u
  ring

theorem Observations.order_le (o : Observations n x f a)
    (hx : AnalyticAt ℂ x a) (hf : AnalyticAt ℂ f a) :
    ((polyC (xxzPoly n)).rootMultiplicity (x a) : ℕ∞) ≤ analyticOrderAt f a := by
  obtain ⟨u,hu,he⟩ := o.factor hx hf
  let P := polyC (xxzPoly n)
  let m := P.rootMultiplicity (x a)
  obtain ⟨Q,hQ⟩ : (X - C (x a))^m ∣ P := pow_rootMultiplicity_dvd _ _
  obtain ⟨g,hg,hg'⟩ := analytic_sub_factor hx
  apply (natCast_le_analyticOrderAt hf).mpr
  refine ⟨fun t => (g t)^m * Q.eval (x t) * u t,
    ((hg.pow m).mul (Pencil.analyticAt_eval_comp Q hx)).mul hu,?_⟩
  filter_upwards [he,hg'] with t ht hgt
  rw [ht]
  change P.eval (x t) * u t = (t-a)^m • _
  rw [hQ,eval_mul,eval_pow,eval_sub,eval_X,eval_C,hgt,add_sub_cancel_right,
    mul_pow,smul_eq_mul]
  ring

end XXZ.Arithmetic.Axis
end
