import XXZ.PhaseFourSiteNodeBounds
import XXZ.PhaseFourStationNodes

/-! Step 65 orbit §1. Fill the removable point by the actual analytic
matrix. Estimate its derivative by maximum modulus on each half-disc. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Node
open Step33 Step34 Step37 Step37.FcWronskian Step60.Fusion Orbit Chart Fixed.Comparison Arithmetic.Axis

variable {n m d : ℕ} {P : Formula n} {α : ℂ} {M : ℂ → FcMat n}

def branch (P : Formula n) (m : ℕ) (j : Index n) (z : ℂ) : FcMat n :=
  scaleMatrix n (δ m z) (recovered P (z,0)) j

def value (m : ℕ) (j : Index n) (p : Line n) : ℂ :=
  Sum.elim (fun _ => 1) (fun _ => δ m p.η) j * p.w j

theorem real (hr : UnscaledRead P) (m : ℕ) (j : Index n) :
    RealAction (value m j) (branch P m j) := by
  have hδ : Meromorphic (δ m) := fun z =>
    (show AnalyticAt ℂ (fun t => sinh (m*t)) z by fun_prop).meromorphicAt.div
      (analyticAt_sinh.meromorphicAt)
  refine ⟨fun i k => ?_,fun p => ?_⟩
  · rcases j with j|j
    · simp only [branch,scaleMatrix,Sum.elim_inl,one_smul]
      exact (hr.real (.inl j)).1 i k
    simp only [branch,scaleMatrix,Sum.elim_inr,Matrix.smul_apply,smul_eq_mul]
    exact hδ.mul ((hr.real (.inr j)).1 i k)
  rw [branch,scaleMatrix,smul_mulVec]
  change _ • (applied (P j) p.η 0 *ᵥ p.v) = _
  rw [(hr.real j).2 p,smul_smul]
  rfl

theorem analytic (he : Eligible P α 0) (m : ℕ) (j : Index n) (s t : Word n) :
    AnalyticAt ℂ (fun z => branch P m j z s t) α := by
  refine Step65.Station.analytic_entry (A:=fun z => branch P m j z) ?_ s t
  rcases j with j|j
  · simp only [branch,scaleMatrix,Sum.elim_inl,one_smul]
    exact he.2 _
  simp only [branch,scaleMatrix,Sum.elim_inr]
  exact (Family.delta (η:=id) analyticAt_id he.1 m).smul (he.2 _)

theorem estimate (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    (h0 : 0 < d) (h1 : d < m) (j : Index n)
    (ha : Entry M (angle d m))
    (he : ∃ N, RealAction (value m j) N ∧ N =ᶠ[𝓝[≠] angle d m] M)
    (s t : Word n) :
    ‖M (angle d m) s t‖ ≤ Real.exp (320*n) ∧
      ‖deriv (fun z => M z s t) (angle d m)‖ ≤ Real.exp (320*n) := by
  let α := angle d m
  have hn' : 0 < n := by omega
  have hp := radius_pos hn'
  obtain ⟨P,hr,hel⟩ := regular_read n
  obtain ⟨N,hN,hM⟩ := he
  have hh : branch P m j =ᶠ[𝓝[≠] α] M := ((real hr m j).unique hN α).trans hM
  have hv (z : ℂ) (hz : ‖z-α‖ ≤ radius n) (hne : z ≠ α) : ∀ θ, Eligible P z θ := by
    have hu := pivots hm hn hd hz hne
    exact hel z hu.sinh_ne (pivot_all hu)
  let f (z : ℂ) := if z=α then M α s t else branch P m j z s t
  have heq : f =ᶠ[𝓝 α] fun z => M z s t := by
    apply eventually_nhdsWithin_iff.mp at hh
    filter_upwards [hh] with z hz
    by_cases he : z=α
    · simp [f,he]
    rw [show f z=branch P m j z s t by simp [f,he],hz he]
  have hf : AnalyticAt ℂ f α := (ha s t).congr heq.symm
  have hD (z : ℂ) (hz : ‖z-α‖ ≤ radius n) : DifferentiableAt ℂ f z := by
    by_cases hne : z=α
    · subst z;exact hf.differentiableAt
    apply (analytic (hv z hz hne 0) m j s t).differentiableAt.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hne] with y hy using ite_eq_right hy
  have hA (z : ℂ) (hz : ‖z-α‖ ≤ radius n) (hi : z.re=0) (hne : z ≠ α) :
      ‖f z‖ ≤ Real.exp (210*n) := by
    rw [show f z=branch P m j z s t by simp [f,hne]]
    exact ordered hm hn hd h0 h1 hz hne hr (hv z hz hne) hi 0 (fun _ => by norm_num) j s t
  have h₀ : ‖f α‖ ≤ Real.exp (210*n) := by
    by_contra! h
    have h₁ := (hf.continuousAt.norm.tendsto.eventually (lt_mem_nhds h)).filter_mono
      (nhdsWithin_le_nhds (s:={α}ᶜ))
    have h₂ : ∀ᶠ z in 𝓝[≠] α, ‖z-α‖ < radius n := by
      have h := Metric.ball_mem_nhds α hp
      exact (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds h)).mono fun _ h =>
        by simpa only [Metric.mem_ball,dist_eq_norm] using h
    obtain ⟨z,hi,hz,hz',hne⟩ := ((Step65.Station.axis_limit (angle_re d m)).and_eventually
      (h₁.and (h₂.and self_mem_nhdsWithin))).exists
    exact (not_lt.mpr (hA _ hz'.le hi hne)) hz
  have hI (z : ℂ) (hz : ‖z-α‖ ≤ radius n) (hi : z.re=0) : ‖f z‖ ≤ Real.exp (210*n) := by
    by_cases he : z=α
    · rwa [he]
    exact hA z hz hi he
  have hC (z : ℂ) (hz : ‖z-α‖=radius n) :
      ‖f z‖ ≤ Real.exp (210*n+Real.exp (100*n)*radius n^2) := by
    have hne := sub_ne_zero.mp (norm_pos_iff.mp (hz.symm ▸ hp : 0 < ‖z-α‖))
    rw [show f z=branch P m j z s t by simp [f,hne]]
    exact outer hm hn hd h0 h1 hz hr (hv z hz.le hne 0) j s t
  have hdv := derivative (angle_re d m) hp (by linarith [radius_small hn'])
    (loss hn').1 hD hI hC
  have hg : 4 ≤ Real.exp 2 := by
    have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
    rw [←Real.exp_nat_mul] at h
    norm_num at h
    exact h
  rw [←heq.deriv_eq,←heq.eq_of_nhds]
  refine ⟨h₀.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])),hdv.trans ?_⟩
  calc
    _ ≤ Real.exp 2 * Real.exp (100*n) * Real.exp (210*n+1) := by gcongr
    _ ≤ _ := by
      rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
      linarith [show (1:ℝ) ≤ n by exact_mod_cast hn']

end XXZ.Step61.Site.Node
end

/-! Read both center coefficients and their first η derivatives in the
same orthogonal frame. All constants are independent of the branch. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Node
open Step33 Step34 Step37 Step37.FcWronskian Step60.Fusion Step60.Free Orbit Chart
  Fixed.Comparison Arithmetic.Axis Step65.Orbits
variable {n m d : ℕ} {O : Mat n} {H : ℂ → FcMat n} {a : Word n → ℂ → ℂ}

theorem entry_bound (ho : Oᵀ*O=1) (k i : Word n) : ‖toComplex O k i‖ ≤ 1 := by
  have he : ∑ j, (O j i)^2 = 1 := by
    simpa only [Matrix.mul_apply,transpose_apply,pow_two,one_apply_eq] using
      congrArg (fun W : Mat n => W i i) ho
  have hh : (O k i)^2 ≤ 1 := (single_le_sum (f:=fun j => (O j i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ k)).trans_eq he
  change ‖(O k i:ℂ)‖ ≤ 1
  rw [norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

theorem evaluate_bound (ho : Oᵀ*O=1) {M : FcMat n}
    (hb : ∀ s t, ‖M s t‖ ≤ Real.exp (320*n)) (i : Word n) :
    ‖((toComplex O)ᵀ*M*toComplex O) i i‖ ≤ Real.exp (328*n) := by
  let D := Fintype.card (Word n)
  let K := Real.exp (320*n)
  have hk (j : Word n) : ‖((toComplex O)ᵀ*M) i j‖ ≤ D*K := by
    rw [Matrix.mul_apply]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k : Word n, K := Finset.sum_le_sum fun k _ => by
        rw [norm_mul,transpose_apply]
        exact (mul_le_of_le_one_left (norm_nonneg _) (entry_bound ho k i)).trans (hb k j)
      _ = _ := by simp [D]
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : Word n, D*K := Finset.sum_le_sum fun j _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (entry_bound ho j i)).trans (hk j)
    _ = D^2*K := by simp [D,pow_two,mul_assoc]
    _ ≤ Real.exp (8*n)*K :=
      mul_le_mul_of_nonneg_right (Step65.Station.dim_exp n) (Real.exp_pos _).le
    _ = _ := by unfold K;rw [←Real.exp_add];congr 1;ring

theorem scalar (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    (h : PhysicalFrame (center d m) O H) (j : Index n)
    (hr : Recovered H (angle d m) (value m j) a)
    (i : Word n) :
    ‖a i (angle d m)‖ ≤ Real.exp (328*n) ∧
    ‖deriv (a i) (angle d m)‖ ≤ Real.exp (328*n) := by
  let α := angle d m
  let W := along H
  let U := toComplex O
  let M := localMatrix H a
  let J : FcMat n := Matrix.of fun s t => deriv (fun z => M z s t) α
  have hs : RealPoint.Slope M α J := fun s t => (hr.regular s t).differentiableAt.hasDerivAt
  have hb := estimate hm hn hd h0 h1 j hr.regular hr.continuation
  have hw : W α=U := by unfold W U α along;rw [←center_eq,h.at_center]
  have hu : Uᵀ*U=1 := orthog_complex h.ortho
  have he : M α*U=U*diagonal (fun i => a i α) := by rw [←hw];exact hr.action.self_of_nhds
  have he' : Uᵀ*M α*U=diagonal (fun i => a i α) := by
    rw [Matrix.mul_assoc,he,←Matrix.mul_assoc,hu,one_mul]
  have hu' := mul_eq_one_comm.mp hu
  have h₀ : (M α)ᵀ=M α := by
    have ht : M α = U * diagonal (fun i => a i α) * Uᵀ := by
      rw [←he,Matrix.mul_assoc,hu',Matrix.mul_one]
    rw [ht,transpose_mul,transpose_mul,diagonal_transpose,transpose_transpose,Matrix.mul_assoc]
  have hE : a i =ᶠ[𝓝 α] fun z => RealPoint.eigen U W M z i := by
    have ht : Entry (fun z => Uᵀ * W z) α := Entry.mul (fun _ _ => analyticAt_const) h.regular
    have hv : (Uᵀ * W α) i i ≠ 0 := by rw [hw,hu,one_apply_eq];exact one_ne_zero
    filter_upwards [hr.action,(ht i i).continuousAt.eventually_ne hv] with z hz hv'
    change M z * W z = W z * diagonal (fun k => a k z) at hz
    rw [RealPoint.eigen,Matrix.mul_assoc,hz,←Matrix.mul_assoc,mul_diagonal,
      mul_div_cancel_left₀ _ hv']
  have hv := (RealPoint.slope_eigen hs h.regular hw hu h₀ he i).2.congr_of_eventuallyEq hE
  have hM := evaluate_bound h.ortho (M:=M α) (fun s t => (hb s t).1) i
  change ‖(Uᵀ*M α*U) i i‖ ≤ _ at hM
  rw [he',diagonal_apply_eq] at hM
  refine ⟨hM,?_⟩
  rw [hv.deriv]
  exact evaluate_bound h.ortho (M:=J) (fun s t => (hb s t).2) i

theorem values (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    {A B : Word n → ℂ → Polynomial ℂ} {τ : Word n → ℂ → ℂ → ℂ}
    (h : Homogeneous n m d O H A B τ) (i : Word n) :
    NodeValues n m d (Real.exp (328*n*cost (Arithmetic.Near.node m d))) (A i) (B i) := by
  have ht : Real.exp (328*n) ≤ Real.exp (328*n*cost (Arithmetic.Near.node m d)) :=
    Real.exp_le_exp.mpr (le_mul_of_one_le_right (by positivity) (key_node hd h0 h1).2)
  have hA (j : Fin n) : Recovered H (angle d m) (value m (.inl j))
      (fun i z => (A i z).coeff j.val) := by
    rw [show value (n:=n) m (.inl j) = fun p => p.w (.inl j) from by
      funext p;rw [value,Sum.elim_inl,one_mul]]
    exact h.first j
  have ha (j : Fin n) := scalar hm hn hd h0 h1 h.frame (.inl j) (hA j) i
  have hb (j : Fin n) := scalar hm hn hd h0 h1 h.frame (.inr j) (h.second j) i
  exact ⟨fun j => (ha j).1.trans ht,fun j => (hb j).1.trans ht,
    fun j => (ha j).2.trans ht,fun j => (hb j).2.trans ht⟩

end XXZ.Step61.Site.Node
end

noncomputable section
open Filter
namespace XXZ.Step65.Station
open Step61.Site

theorem value_input : ValueInput := by
  refine ⟨328,by norm_num,Eventually.of_forall fun n m d hm hn hd h0 h1 => ?_⟩
  intro O H A B τ h i
  exact Node.values hm hn hd h0 h1 h i

theorem node_bounds : Orbits.NodeBounds := nodes_of_axis value_input axis_input

end XXZ.Step65.Station
end

