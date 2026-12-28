import XXZ.PhaseThreeAxisPolynomial

/-! Step 31 check T3 and the actual readings of Step 60. Realized rows
give Laurent-polynomial operator matrices with the same real leading
values: retain the polynomial numerator, divide by the initial monomial
of the denominator. This only proves a finite pole order at fixed n. -/
noncomputable section
open Polynomial Matrix Set Filter
open scoped Classical Topology Matrix.Norms.Operator
namespace XXZ.Arithmetic.Axis
open Step33 Step37 Step61.Fixed Step61.Fixed.Comparison Exterior
variable {n : ℕ} {a : ℂ} {q x : ℂ → ℂ} {d : Chart q x a}

/-- A single test available on every local lift. -/
def Available (f : ℂ → Coords n → ℂ) : Prop :=
  (∀ {a : ℂ} {q x : ℂ → ℂ} (d : Chart q x a), Tested d (fun z => f (q z))) ∧
    ∃ k : ℕ, ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ u, ‖z‖^k * ‖f z u‖ ≤ 1

theorem Chart.q_analytic (d : Chart q x a) : AnalyticAt ℂ q a := by
  apply d.analytic.neg.cexp'.congr
  exact d.coords.mono fun _ h => h.1.symm

theorem Chart.q_ne (d : Chart q x a) : q a ≠ 0 := by
  rw [d.coords.self_of_nhds.1]
  exact Complex.exp_ne_zero _

theorem Tested.add {f g : ℂ → Coords n → ℂ} (h : Tested d f) (k : Tested d g) :
    Tested d (fun z u => f z u + g z u) := by
  obtain ⟨M,hm,ev⟩ := h
  obtain ⟨N,hn,ew⟩ := k
  refine ⟨fun z => M z + N z,fun i j => (hm i j).add (hn i j),?_⟩
  filter_upwards [ev,ew] with z hv hw e
  refine ⟨add_mem (hv e).1 (hw e).1,fun u v nv a => ?_⟩
  rw [add_mulVec,(hv e).2 u v nv a,(hw e).2 u v nv a,add_smul]

theorem Tested.smul {f : ℂ → Coords n → ℂ} (h : Tested d f) {c : ℂ → ℂ}
    (hc : AnalyticAt ℂ c a) : Tested d (fun z u => c z * f z u) := by
  obtain ⟨M,hm,ev⟩ := h
  refine ⟨fun z => c z • M z,fun i j => hc.mul (hm i j),?_⟩
  filter_upwards [ev] with z hv e
  refine ⟨Subalgebra.smul_mem _ (hv e).1 _,fun u v nv a => ?_⟩
  rw [smul_mulVec,(hv e).2 u v nv a,mul_smul]

theorem tiny {K : ℝ} : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖ * K ≤ 1 := by
  have h := ((show Tendsto id (𝓝 (0:ℂ)) (𝓝 0) from tendsto_id).norm.mul_const K)
  apply eventually_nhdsWithin_of_eventually_nhds
  exact (h.eventually (gt_mem_nhds (show ‖(0:ℂ)‖*K < 1 by simp))).mono fun _ e => e.le

namespace Available
variable {f g : ℂ → Coords n → ℂ}

theorem add (h : Available f) (g' : Available g) :
    Available (fun z u => f z u + g z u) := by
  obtain ⟨k,hk⟩ := h.2
  obtain ⟨l,hl⟩ := g'.2
  refine ⟨fun d => (h.1 d).add (g'.1 d),max k l + 1,?_⟩
  filter_upwards [hk,hl,tiny (K:=2),tiny (K:=1)] with z hz hw he ht u
  have h1 : ‖z‖ ≤ 1 := by simpa using ht
  have small (m : ℕ) (hm : m ≤ max k l) (v : ℂ) (hv : ‖z‖^m*‖v‖ ≤ 1) :
      ‖z‖^(max k l)*‖v‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) h1 hm)
      (norm_nonneg _)).trans hv
  rw [pow_succ',mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) he
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  linarith only [small k (le_max_left _ _) _ (hz u),small l (le_max_right _ _) _ (hw u)]

theorem smul (h : Available f) (c : ℂ) : Available (fun z u => c * f z u) := by
  obtain ⟨k,hk⟩ := h.2
  refine ⟨fun d => (h.1 d).smul (c:=fun _ => c) analyticAt_const,k+1,?_⟩
  filter_upwards [hk,tiny (K:=‖c‖)] with z hz he u
  rw [norm_mul,pow_succ',mul_assoc,mul_left_comm (‖z‖^k),←mul_assoc]
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (by rw [one_mul];exact hz u)

end Available

def row (M : Sq n ℤ[X]) (k : ℕ) (z : ℂ) (u : Coords n) : ℂ :=
  (z^k)⁻¹ * eigen (specializeC z M) z u

theorem available_row {M : Sq n ℤ[X]} (hm : M ∈ integralTests n) (k : ℕ) :
    Available (row M k) := by
  constructor
  · intro a q x d
    have h : Tested d (fun z u => eigen (specializeC (q z) M) (q z) u) := by
      refine ⟨fun z => specializeC (q z) M,?_,?_⟩
      · intro i j
        change AnalyticAt ℂ (fun z => Polynomial.eval₂ (Int.castRingHom ℂ)
          (q z) (M i j)) a
        simp_rw [←eval_map,←coe_aeval_eq_eval]
        exact d.q_analytic.aeval_polynomial _
      · filter_upwards [d.coords] with z hz hreg
        obtain ⟨c,hc⟩ := hreg
        rw [hz.1,hz.2]
        exact hc.action (d.sm _ (d.η z).property) _ (tests_samples hm (d.sm _ (d.η z).property))
    exact h.smul (c:=fun z => (q z ^ k)⁻¹) ((d.q_analytic.pow k).inv (pow_ne_zero k d.q_ne))
  · let b (z : ℂ) := ‖specializeC z M‖ * ‖(1 : Sq n ℂ)‖
    have hc : Continuous b := by
      have c : Continuous (fun z => specializeC z M) := by
        apply continuous_matrix
        intro i j
        exact (M i j).continuous_eval₂ (Int.castRingHom ℂ)
      exact c.norm.mul continuous_const
    have h := hc.continuousAt (x:=0)
    refine ⟨k+1,?_⟩
    filter_upwards [tiny (K:=b 0+1),self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds
        (h.eventually (gt_mem_nhds (show b 0 < b 0 + 1 by linarith)))]
      with z hz nz hb u
    have h0 : z ≠ 0 := nz
    have hne := pow_ne_zero k (norm_ne_zero_iff.mpr h0)
    rw [row,norm_mul,norm_inv,norm_pow,pow_succ',mul_assoc,←mul_assoc (‖z‖^k),
      mul_inv_cancel₀ hne,one_mul]
    exact (mul_le_mul_of_nonneg_left ((eigen_norm _ _ _).trans hb.le) (norm_nonneg _)).trans hz

theorem row_read {f : Line n → ℂ} {M : Sq n ℤ[X]} {B : ℤ[X]}
    (hm : M ∈ integralTests n)
    (he : ∀ p : Line n, specializeC p.q M *ᵥ p.v = (numericC p.q B * f p) • p.v)
    (p : Frame n) (j : Word n) : row M B.natTrailingDegree p.q (frameCoord p j) =
      numericC p.q B / p.q^B.natTrailingDegree * f (p.line j) := by
  have hp := norm_exp_small (frame_pos p)
  have hv := ((frame_joint p).action hp _ (tests_samples hm hp)).2
    (frameCoord p j) (p.basis j) (p.basis.ne_zero j) (frame_action p j)
  have h := he (p.line j)
  rw [p.q_eq,p.v_eq] at h
  have e : eigen (specializeC p.q M) p.q (frameCoord p j) = numericC p.q B * f (p.line j) :=
    smul_left_injective ℂ (p.basis.ne_zero j) (hv.symm.trans h)
  rw [row,e,div_eq_mul_inv]
  ring

theorem available_of_test {p : ℕ → Frame n} {w : Word n → ℤ} {v : Word n → ℂ}
    (h : Anchor.Test p w v) (hp : Tendsto (fun i => (p i).q) atTop (𝓝 0)) :
    ∃ f : ℂ → Coords n → ℂ, Available f ∧
      ∀ j, Tendsto (fun i => (p i).q ^ (-w j) * f (p i).q (frameCoord (p i) j))
        atTop (𝓝 (v j)) := by
  induction h with
  | basic h =>
    obtain ⟨f,⟨M,B,hm,hb,he⟩,hf⟩ := h
    refine ⟨row M B.natTrailingDegree,available_row hm _,fun j => ?_⟩
    have hB := limit_trailing B hp (fun i => (p i).q_ne)
    rw [hb,Int.cast_one] at hB
    have ht := hB.mul (hf j)
    rw [one_mul] at ht
    apply ht.congr'
    filter_upwards with i
    rw [(p i).q_eq,row_read hm he]
    ring
  | add _ _ ih ik =>
    obtain ⟨f,hf,ef⟩ := ih
    obtain ⟨g,hg,eg⟩ := ik
    refine ⟨_,hf.add hg,fun j => ?_⟩
    simpa only [mul_add,Pi.add_apply] using (ef j).add (eg j)
  | @mul u c _ _ ih =>
    obtain ⟨f,hf,ef⟩ := ih
    refine ⟨_,hf.smul c,fun j => ?_⟩
    apply ((ef j).const_mul c).congr'
    filter_upwards with i
    ring

/-- A choice of rows on the actual joint spectrum, diagonal at the
real anchor after the column weighting. -/
theorem diagonal_rows (A : Anchor.Readings n) :
    ∃ F : Word n → ℂ → Coords n → ℂ, (∀ i, Available (F i)) ∧
      ∀ i j, Tendsto (fun k => (A.p k).q ^ (-A.base j) *
        F i (A.p k).q (frameCoord (A.p k) j)) atTop (𝓝 (if i=j then 1 else 0)) := by
  choose f hf ef using fun i => available_of_test (A.diagonal_test i) A.small
  refine ⟨fun i z u => (A.bound i:ℂ)⁻¹ * f i z u,
    fun i => (hf i).smul _,fun i j => ?_⟩
  have hn : (A.bound i:ℂ) ≠ 0 := by exact_mod_cast (A.bound_pos i).ne'
  have ht := (ef i j).const_mul (A.bound i:ℂ)⁻¹
  rw [mul_ite,inv_mul_cancel₀ hn,mul_zero] at ht
  apply ht.congr'
  filter_upwards with k
  ring

end XXZ.Arithmetic.Axis
end
