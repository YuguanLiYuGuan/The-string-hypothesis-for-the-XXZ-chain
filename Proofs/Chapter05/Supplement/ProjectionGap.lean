import StringsIX.ProjIXTrace

/-! A uniform exponential remainder for the spectral projection.
Allow the exponential weight to vary near zero before choosing its rate. -/
noncomputable section
namespace XXZ.StringsIX.Projected
open Filter Matrix
open scoped Topology Matrix.Norms.Operator
set_option maxHeartbeats 1300000
variable {E J : Type} [TopologicalSpace E] [Zero E] [Fintype J] [DecidableEq J]
local notation "MatJ" => Matrix J J ℂ

def pole (a b : MatJ) := (a-b) * Ring.inverse (1-b)

theorem power_sub {a b : MatJ} (he : a*(a-b)=a-b) (hu : IsUnit (1-b)) (L : ℕ) :
    a^L - pole a b = ((1-a)*b^L)*Ring.inverse (1-b) := by
  have h := congrArg (· * Ring.inverse (1-b)) (split_identity he L)
  rw [Matrix.mul_assoc,Ring.mul_inverse_cancel _ hu,Matrix.mul_one,add_mul] at h
  rw [pole,h]
  abel

theorem weighted_decay {A B : E → MatJ} (ha : ContinuousAt A 0) (hb : ContinuousAt B 0)
    (he : ∀ᶠ p in 𝓝 0, A p * (A p - B p) = A p - B p)
    (h0 : Tendsto (fun n : ℕ => B 0 ^ n) atTop (𝓝 0)) (D : MatJ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ᶠ p in 𝓝 0, ∀ L : ℕ, N ≤ L →
      ‖A p ^ L - pole (A p) (B p)‖ ≤ Real.exp (-(γ*L)) ∧
      ‖Matrix.trace ((A p ^ L - pole (A p) (B p)) * D)‖ ≤ Real.exp (-(γ*L)) := by
  let f := ((atTop (α:=ℕ)) ×ˢ 𝓝 (0:E)) ×ˢ 𝓝[>] (0:ℝ)
  let i := fun t : (ℕ × E) × ℝ => t.1.2
  let l := fun t : (ℕ × E) × ℝ => t.1.1
  have ht : Tendsto i f (𝓝 0) := tendsto_snd.comp tendsto_fst
  have hn : Tendsto l f atTop := tendsto_fst.comp tendsto_fst
  have hg : Tendsto Prod.snd f (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hA := ha.tendsto.comp ht
  have hB := hb.tendsto.comp ht
  have hW := ((Complex.continuous_ofReal.tendsto _).comp
    ((Real.continuous_exp.tendsto 0).comp hg)).smul hB
  rw [Real.exp_zero,Complex.ofReal_one,one_smul] at hW
  have hI : ContinuousAt Ring.inverse (1-B 0) := by
    obtain ⟨u,hu⟩ := invert_one h0
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  have hU := tendsto_const_nhds (x:=(1:MatJ)) |>.sub hB
  have ho := hU.eventually (Units.isOpen.eventually_mem (invert_one h0))
  have hpow := joint_power hW h0 hn
  have hlim := (((tendsto_const_nhds (x:=(1:MatJ)) |>.sub hA).mul hpow).mul
    (hI.tendsto.comp hU))
  rw [mul_zero,zero_mul] at hlim
  have hs : Tendsto (fun t : (ℕ × E) × ℝ => (Real.exp (t.2 * l t) : ℂ) •
      (A (i t) ^ l t - pole (A (i t)) (B (i t)))) f (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [ho, ht.eventually he] with t hu h
    change ((1-A (i t))*(((Real.exp t.2:ℂ) • B (i t)) ^ l t)) *
      Ring.inverse (1-B (i t)) = _
    rw [power_sub h hu,smul_pow,mul_smul_comm,smul_mul_assoc,
      mul_comm t.2,Real.exp_nat_mul,Complex.ofReal_pow]
  have hct : Continuous fun M : MatJ => Matrix.trace (M * D) :=
    (continuous_id.matrix_mul continuous_const).matrix_trace
  have ht' := hct.continuousAt.tendsto.comp hs
  rw [zero_mul,Matrix.trace_zero] at ht'
  have helper {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
      (x : X) (r : ℝ) (h : ‖(Real.exp r:ℂ) • x‖ < 1) :
      ‖x‖ ≤ Real.exp (-r) := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos r).le] at h
    rw [Real.exp_neg,← one_div]
    exact (le_div_iff₀' (Real.exp_pos r)).mpr h.le
  have h1 := hs.norm
  have h2 := ht'.norm
  rw [norm_zero] at h1 h2
  have h3 := (h1.eventually (gt_mem_nhds (zero_lt_one' ℝ))).and
    (h2.eventually (gt_mem_nhds (zero_lt_one' ℝ)))
  obtain ⟨T,hT,V,hV,hTV⟩ := mem_prod_iff.mp h3
  obtain ⟨γ,hγ,hγ'⟩ := (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x ∈ V from
    (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and hV).exists
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_prod_iff.mp hT
  obtain ⟨N,hN⟩ := mem_atTop_sets.mp hU
  refine ⟨γ,hγ,N,?_⟩
  filter_upwards [hW] with p hp
  intro L hL
  obtain ⟨hx,hy⟩ := hTV (a:=((L,p),γ)) ⟨hUW ⟨hN L hL,hp⟩,hγ'⟩
  refine ⟨helper _ _ hx,helper _ _ ?_⟩
  rw [← Matrix.trace_smul,← smul_mul_assoc]
  exact hy

#print axioms weighted_decay
end XXZ.StringsIX.Projected
end
