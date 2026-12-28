import XXZ.PhaseFourMirrorPhysical
import XXZ.PhaseFourMovingJ

/-! Equality of the two endpoint orders, without a second
construction of the isotropic limit. Matrix representatives are
meromorphic and need not be correct at a removable singularity. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Mirror
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison Det
variable {n : ℕ}

open Ray
variable {N : ℂ → FcMat n}

def scalar (n : ℕ) := (slope n).det ^ Fintype.card (Word n)

theorem det_move (h : RealAction jdet N) {x : ℝ} (hx : 0 < x)
    (hn : AtCenter (move x) jdet N) :
    (N (move x)).det * scalar n = (N x).det := by
  obtain ⟨p,he,b,hb⟩ := lines_exist n hx
  let M := signs n * W b
  let f (i) := (J (cosh (move x)) (transform (p i).w)).det
  have hv (i) : (N x) *ᵥ b i = jdet (p i) • b i := by
    simpa only [hb i,he i] using h.2 (p i)
  have hw (i) : (N (move x)) *ᵥ (signs n *ᵥ b i) = f i • (signs n *ᵥ b i) := by
    obtain ⟨A,ha,hv'⟩ := reflected_J (p i)
    rw [he i] at ha
    rw [he i,hb i,ha.eq hn] at hv'
    exact hv'
  have hm : M.det ≠ 0 := by
    rw [show M=signs n*W b from rfl,det_mul]
    exact mul_ne_zero (signs_det n) (W_ne b)
  rw [by_columns (a:=f) hm (M:=N (move x)) (fun i => by
        simp only [M,Matrix.mul_apply,W_apply]; exact hw i),
      by_columns (M:=N x) (a:=fun i => jdet (p i)) (W_ne b) (fun i => by simpa only [W_apply] using hv i)]
  rw [scalar,←card_univ,←prod_const,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have ht := flip_det (Pivots.positive_re n (α:=(x:ℂ)) hx).sinh_ne (p i).w
  rw [jdet,he i]
  exact ht

theorem shift_order (h : RealAction jdet N) :
    meromorphicOrderAt (fun z => (N z).det) (Real.pi*I) =
    meromorphicOrderAt (fun z => (N z).det) 0 := by
  let f (z : ℂ) := (N z).det
  have hf : Meromorphic f := meromorphic_det h.1
  have hg : MeromorphicAt (f ∘ move) 0 :=
    (hf _).comp_analyticAt (g:=move) (by unfold move;fun_prop)
  have ha : ∀ᶠ z in 𝓝[≠] (move 0), AtCenter z jdet N :=
    (eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (h.1 i j (move 0)).eventually_analyticAt).mono fun _ he => ⟨h,he⟩
  have ht : Tendsto (fun t : ℝ => move t) (𝓝[>] 0) (𝓝[≠] (move 0)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using ((show Continuous (fun t : ℝ => move t) by unfold move;fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))),
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioi 0 from self_mem_nhdsWithin).mono fun x hx => fun e =>
        (show x≠0 from ne_of_gt hx) (ofReal_eq_zero.mp (add_right_cancel e))⟩
  let g := fun _ : ℂ => scalar n
  have he : (f ∘ move) * g =ᶠ[𝓝[≠] 0] f := by
    rw [eventuallyEq_iff_sub]
    apply ((hg.mul (MeromorphicAt.const _ _)).sub (hf 0)).frequently_zero_iff_eventuallyEq_zero.mp
    have ht' : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))),
        (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioi 0 from self_mem_nhdsWithin).mono fun x hx => ofReal_ne_zero.mpr (ne_of_gt hx)⟩
    apply ht'.frequently
    apply Eventually.frequently
    filter_upwards [ht.eventually ha,self_mem_nhdsWithin] with x hx hx'
    exact sub_eq_zero.mpr (det_move h hx' hx)
  have ho := meromorphicOrderAt_congr he
  rw [meromorphicOrderAt_mul hg (MeromorphicAt.const _ _),meromorphicOrderAt_const,show move = (· + (Real.pi:ℂ)*I) from rfl,
    meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt,zero_add] at ho
  split at ho
  · simp only [add_top] at ho
    exact False.elim (finite_J h 0 ho.symm)
  simpa using ho

theorem negative (h : RealAction jdet N) (hp : AtPositive n) :
    meromorphicOrderAt (fun z => (N z).det) (Real.pi*I) = eOrder n :=
  (shift_order h).trans (positive h hp)

theorem comparison (hp : AtPositive n) : calibrated n :=
  norm_log hp (fun _ h => negative h hp)

theorem determinant (hp : AtPositive n) :
    ∃ c : ℂ, c ≠ 0 ∧ Det.poly n = C c * Angle.corrected n := by
  refine factorization_of_nodes n ?_ hp
  intro m hm d hd
  have hm' := (mem_Icc.mp hm).1
  exact Step61.Specialize.all_interior n hm' (Angle.valid hm' hd).2.2.symm

end XXZ.Step65.Mirror
end
