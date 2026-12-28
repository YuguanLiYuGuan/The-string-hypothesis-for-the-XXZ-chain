import XXZ.PhaseThreeAxisReadings

/-! Step 67 §1, Step 31 T3. For every set of exceptional labels, use the
actual diagonal rows of the real anchor just on that set. The other
rows are indicators of isolated joint components. Multiplying the
columns by the anchor weights and cancelling the weights on indicator
rows gives the identity matrix on the limiting real sequence. -/
noncomputable section
open Polynomial Matrix Set Filter Metric
open scoped Classical Topology Matrix.Norms.Operator
namespace XXZ.Arithmetic.Axis
open Step33 Step37 Step61.Fixed Step61.Fixed.Comparison Exterior

variable {n : ℕ} {x : ℂ → ℂ} {R : ℝ}

/-- Continuation data for the single highest column condition.
There is no analytic or determinant requirement on the indicators. -/
structure Isolation (n : ℕ) (x : ℂ → ℂ) (R : ℝ) where
  A : Anchor.Readings n
  q : ℂ → ℂ
  bad : Finset (Word n)
  mark : ℂ → Word n → Coords n → ℂ
  charts : ∀ a ∈ closedBall (0:ℂ) R, a ≠ 0 → ∃ d : Chart q x a,
    ∀ i ∉ bad, Good d (fun z => mark z i)
  u : ℕ → ℂ
  small : Tendsto u atTop (𝓝[≠] 0)
  coord : ∀ᶠ k in atTop, q (u k) = (A.p k).q
  labels : ∀ᶠ k in atTop, ∀ i ∉ bad, ∀ j, mark (u k) i (frameCoord (A.p k) j) =
    if i = j then 1 else 0
  zero : Tendsto q (𝓝[≠] 0) (𝓝[≠] 0)
  simple : ∃ b : ℂ, Tendsto (fun z => z / q z) (𝓝[≠] 0) (𝓝 b)

namespace Isolation

variable (d : Isolation n x R)

def E (i : Word n) := (-d.A.base i).toNat

theorem E_eq (i) : (d.E i:ℤ) = -d.A.base i := by
  apply Int.toNat_of_nonneg
  rw [Anchor.Readings.base,neg_neg]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

def fac (z : ℂ) := (∏ i ∈ d.bad, d.q z ^ d.E i)^2

def rows (F : Word n → ℂ → Coords n → ℂ) (z : ℂ) (i : Word n) (u : Coords n) : ℂ :=
  if i ∈ d.bad then F i (d.q z) u else d.mark z i u

def Diagonal (F : Word n → ℂ → Coords n → ℂ) : Prop :=
  (∀ i, Available (F i)) ∧ ∀ i j, Tendsto (fun k => (d.A.p k).q ^ (-d.A.base j) *
    F i (d.A.p k).q (frameCoord (d.A.p k) j)) atTop (𝓝 (if i=j then 1 else 0))

theorem diagonal : ∃ F, d.Diagonal F := diagonal_rows d.A

variable {d} {F : Word n → ℂ → Coords n → ℂ}

theorem Diagonal.initial (h : d.Diagonal F) :
    Tendsto (fun k => scaled d.q d.fac (d.rows F) (d.u k)) atTop (𝓝 1) := by
  let V (k) := evaluation (d.rows F (d.u k)) (frameCoord (d.A.p k))
  let c (k : ℕ) (i) := (d.A.p k).q ^ d.E i
  let b (k : ℕ) (i) := if i ∈ d.bad then (1:ℂ) else (c k i)⁻¹
  let B (k : ℕ) := Matrix.of fun i j => c k j * V k i j
  let T (k : ℕ) := Matrix.of fun i j => b k i * B k i j
  have ne (k i) : c k i ≠ 0 := pow_ne_zero _ (d.A.p k).q_ne
  have ht : Tendsto T atTop (𝓝 (1 : Sq n ℂ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    rw [Matrix.one_apply]
    by_cases hi : i ∈ d.bad
    · apply (h.2 i j).congr'
      filter_upwards [d.coord] with k hk
      simp only [T,b,B,c,V,evaluation,Matrix.of_apply,rows,ite_eq_left hi,hk,one_mul]
      rw [←d.E_eq,zpow_natCast]
    · apply tendsto_const_nhds.congr'
      filter_upwards [d.labels] with k hk
      simp only [T,b,B,V,evaluation,Matrix.of_apply,rows,ite_eq_right hi,hk i hi j]
      split
      · rename_i he
        subst j
        rw [mul_one,inv_mul_cancel₀ (ne _ _)]
      · rw [mul_zero,mul_zero]
  have hd := ((continuous_id.matrix_det : Continuous (Matrix.det : Sq n ℂ → ℂ)).continuousAt.tendsto.comp
    ht).pow 2
  simp only [id_eq,det_one,one_pow] at hd
  apply hd.congr'
  filter_upwards [d.coord] with k hk
  have ep : (∏ i, b k i) * (∏ i, c k i) = ∏ i ∈ d.bad, c k i := by
    rw [←Finset.prod_mul_distrib,←Fintype.prod_ite_mem d.bad (c k)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [b]
    split <;> simp [ne]
  have es : d.fac (d.u k) = (∏ i ∈ d.bad, c k i)^2 := by simp only [fac,hk,c]
  change (T k).det^2 = _
  rw [scaled,result,hk,es]
  have e0 : raw (d.A.p k).q (d.rows F (d.u k)) = (V k).det^2 :=
    (frame_joint _).raw_eq (norm_exp_small (frame_pos _)) _
  rw [e0]
  have e : (T k).det = (∏ i ∈ d.bad, c k i) * (V k).det := by
    rw [show T k = Matrix.of (fun i j => b k i * B k i j) from rfl,Matrix.det_mul_column,
      show B k = Matrix.of (fun i j => c k j * V k i j) from rfl,Matrix.det_mul_row,←mul_assoc,ep]
  change (T k).det^2 = (V k).det^2 * _
  rw [e,mul_pow,mul_comm]

theorem fac_le (d : Isolation n x R) {z : ℂ} (hq : ‖d.q z‖ ≤ 1) :
    ‖d.fac z‖ ≤ 1 := by
  rw [fac,norm_pow,norm_prod]
  apply pow_le_one₀ (by positivity)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hq

theorem bound (d : Isolation n x R) {z : ℂ} (hz : z ∈ closedBall (0:ℂ) R)
    (hn : z ≠ 0) (k : ℕ) (h : ∀ i, ∀ u, ‖d.q z‖ ^ k * ‖F i (d.q z) u‖ ≤ 1) :
    ‖d.q z ^ (k * D n * 2) * scaled d.q d.fac (d.rows F) z‖ ≤
      ((D n).factorial:ℝ)^2 := by
  obtain ⟨c,hc⟩ := d.charts z hz hn
  have eq := c.coords.self_of_nhds.1
  have sm : ‖d.q z‖ ≤ 1 := by rw [eq];exact (c.sm _ (c.η z).property).le
  rw [scaled,result,raw]
  split
  · rename_i hreg
    obtain ⟨y,ey,hy⟩ := hreg.choose_spec
    have jnt := hy.change (by rw [ey,eq];exact c.sm _ (c.η z).property) (ey.trans eq)
    let V := evaluation (d.rows F z) hreg.choose
    have hd : ‖(d.q z ^ k • V).det‖ ≤ ((D n).factorial:ℝ) := by
      have hV (i j) : ‖(d.q z ^ k • V) i j‖ ≤ 1 := by
        rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_pow]
        change ‖d.q z‖ ^ k * ‖d.rows F z i (hreg.choose j)‖ ≤ 1
        rw [rows]
        split
        · exact h _ _
        · rename_i hi
          obtain ⟨p,_,_,e⟩ := hc i hi
          let u : graph n c.Y := ⟨(c.η z,hreg.choose j),jnt.2 j⟩
          have em : d.mark z i (hreg.choose j) =
              if u ∈ connectedComponent p then 1 else 0 := e.self_of_nhds u rfl
          rw [em]
          split
          · rw [norm_one,mul_one]
            exact pow_le_one₀ (norm_nonneg _) sm
          · simp
      have hb := Matrix.det_le (A:=d.q z ^ k • V) (abv:=NormedField.toAbsoluteValue ℂ)
        (x:=1) hV
      rw [one_pow,nsmul_eq_mul,mul_one] at hb
      exact hb
    change ‖d.q z ^ (k*D n*2) * (V.det^2 * d.fac z)‖ ≤ _
    rw [pow_mul,pow_mul,←mul_assoc,←mul_pow,D,←Matrix.det_smul,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (d.fac_le sm)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hd 2)
  · simp

theorem Diagonal.pole (h : d.Diagonal F) (hR : 0 < R) :
    ∃ k : ℕ, 0 < k ∧ Tendsto (fun z => z^k * scaled d.q d.fac (d.rows F) z)
      (𝓝[≠] 0) (𝓝 0) := by
  choose k hk using fun i => (h.1 i).2
  let K := ∑ i, k i
  let m := K * D n * 2
  let b := ((D n).factorial:ℝ)^2
  obtain ⟨l,hl⟩ := d.simple
  have ht : Tendsto (fun z => ‖z‖ * ‖z / d.q z‖ ^ m * b) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (h0.norm.mul (hl.norm.pow m)).mul_const b
  refine ⟨m+1,Nat.succ_pos _,squeeze_zero_norm' ?_ ht⟩
  filter_upwards [d.zero.eventually (eventually_all.mpr hk),self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_mem_set.mpr (closedBall_mem_nhds _ hR))]
    with z hv hn hz
  obtain ⟨c,_⟩ := d.charts z hz hn
  have sm : ‖d.q z‖ ≤ 1 := by rw [c.coords.self_of_nhds.1];exact (c.sm _ (c.η z).property).le
  have hb := d.bound (F:=F) hz hn K (fun i u =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) sm
      (Finset.single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
      (norm_nonneg _)).trans (hv i u))
  have he : z^(m+1) = z * (z / d.q z)^m * (d.q z)^m := by
    rw [pow_succ',mul_assoc,←mul_pow,div_mul_cancel₀ _ c.q_ne]
  rw [he,mul_assoc,norm_mul,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

def scheme (d : Isolation n x R) (hR : 0 < R) (h : d.Diagonal F) : Scheme n x R where
  q := d.q
  s := d.fac
  φ := d.rows F
  bad := d.bad
  charts := by
    intro a ha hn
    obtain ⟨c,hc⟩ := d.charts a ha hn
    refine ⟨?_,c,fun i hi => ?_,fun i hi => ?_⟩
    · exact (Finset.analyticAt_fun_prod _ fun i _ => c.q_analytic.pow (d.E i)).pow 2
    · rw [show (fun z => d.rows F z i) = (fun z => F i (d.q z)) from
        funext fun z => funext fun u => ite_eq_left hi]
      exact (h.1 i).1 c
    · rw [show (fun z => d.rows F z i) = (fun z => d.mark z i) from
        funext fun z => funext fun u => ite_eq_right hi]
      exact hc i hi
  finitePole := h.pole hR
  initial := ⟨d.u,d.small,h.initial⟩

/-- No quantitative estimate on the cleared operator numerators has
been used in this existence result. -/
theorem exists_scheme (d : Isolation n x R) (hR : 0 < R) :
    ∃ e : Scheme n x R, e.bad = d.bad ∧ e.s = d.fac ∧
      ∀ a ∈ closedBall (0:ℂ) R, a ≠ 0 → ‖e.s a‖ ≤ 1 := by
  obtain ⟨G,hG⟩ := d.diagonal
  refine ⟨d.scheme hR hG,rfl,rfl,fun a ha hn => ?_⟩
  obtain ⟨c,_⟩ := d.charts a ha hn
  exact d.fac_le (by rw [c.coords.self_of_nhds.1];exact (c.sm _ (c.η a).property).le)

def Estimate (d : Isolation n x R) (C : ℝ) : Prop :=
  ∃ F, d.Diagonal F ∧ ∀ a ∈ sphere (0:ℂ) R, ∀ᶠ z in 𝓝[≠] a,
    ∀ i ∈ d.bad, ∀ η : ℂ, Complex.exp (-η) = d.q z →
      ∀ c : Coords n, PhysicalLine n η (recover n c) →
        ‖F i (d.q z) c‖ ≤ Real.exp (C*n^2)

theorem Estimate.boundary {C : ℝ} (h : d.Estimate C) (hC : 0 ≤ C) (hR : 0 < R) :
    ∃ e : Scheme n x R, e.bad = d.bad ∧ e.Boundary C := by
  obtain ⟨G,hG,he⟩ := h
  refine ⟨d.scheme hR hG,rfl,fun a ha => ?_⟩
  have hn : a ≠ 0 := by
    intro ha0
    exact hR.ne ((dist_self _).symm.trans (ha0 ▸ mem_sphere.mp ha))
  obtain ⟨c,_⟩ := d.charts a (sphere_subset_closedBall ha) hn
  have hq : ‖d.q a‖ < 1 := by rw [c.coords.self_of_nhds.1]; exact c.sm _ (c.η a).property
  filter_upwards [he a ha,eventually_nhdsWithin_of_eventually_nhds
      (c.q_analytic.continuousAt.norm.eventually (gt_mem_nhds hq))] with z hz h1
  refine ⟨(d.fac_le h1.le).trans (Real.one_le_exp (by positivity)),fun i hi => ?_⟩
  change ∀ η : ℂ, Complex.exp (-η) = d.q z →
    ∀ b : Coords n, PhysicalLine n η (recover n b) → ‖d.rows G z i b‖ ≤ Real.exp (C*n^2)
  simpa only [rows,ite_eq_left (show i ∈ d.bad from hi)] using hz i hi

end Isolation

open Near

theorem axis_of_isolation (h : ∀ z : ℂ, z.im = 0 → 1 < ‖z‖ → ‖z‖ ≤ coarseRadius →
    ∃ (G : Set ℂ) (x : ℂ → ℂ) (r R C : ℝ) (m : ℕ → ℕ),
      IsOpen G ∧ z ∈ G ∧ 0 < r ∧ r < R ∧ 0 ≤ C ∧ Covers x r G ∧
      Tendsto (fun n => (m n:ℝ)/dimR n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ d : Isolation n x R, d.bad.card ≤ m n ∧ d.Estimate C) :
    AxisExclusion := by
  apply axis_of_singletons
  intro z hz hs hr
  obtain ⟨G,x,r,R,C,m,ho,hm,hr,hR,hC,hx,ht,ev⟩ := h z hz hs hr
  refine ⟨G,ho,hm,x,r,R,C,m,hr,hR,hC,hx,ht,?_⟩
  filter_upwards [ev] with n hn
  obtain ⟨d,hd,hb⟩ := hn
  obtain ⟨e,eq,he⟩ := hb.boundary hC (hr.trans hR)
  exact ⟨e,by rw [eq];exact hd,he⟩

end XXZ.Arithmetic.Axis
end
