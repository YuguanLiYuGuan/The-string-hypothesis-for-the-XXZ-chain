import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! A finite-order version of descent, for one coefficient direction.
No cocycle is assumed. At orders below d the scalar 1 - ζ^k is a unit. -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.Step37.Cyclic
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  {d : ℕ} {ζ : ℂ} {U : ℂ → R}

private theorem factor_one {A : ℂ → R} (h : AnalyticAt ℂ A 0) (hz : A 0 = 0) :
    ∃ B : ℂ → R, AnalyticAt ℂ B 0 ∧ ∀ t : ℂ, A t = t • B t := by
  refine ⟨dslope A 0, ?_, fun t => ?_⟩
  · obtain ⟨p,hp⟩ := h
    exact hp.dslope_fslope.analyticAt
  simpa only [sub_zero,hz] using (sub_smul_dslope A 0 t).symm

theorem frame (hζ : IsPrimitiveRoot ζ d) (ha : AnalyticAt ℂ U 0) (hu : U 0 = 1)
    (k : ℕ) (hk : 0 < k) (hd : k ≤ d) :
    ∃ G H : ℂ → R, AnalyticAt ℂ G 0 ∧ G 0 = 1 ∧ AnalyticAt ℂ H 0 ∧
      ∀ t : ℂ, G (ζ*t) - U t * G t = (t^k) • H t := by
  induction k with
  | zero => exact False.elim (by omega)
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      obtain ⟨B,hB,hb⟩ := factor_one ((analyticAt_const (v := (1:R))).sub ha)
        (by simp [hu])
      refine ⟨fun _ => 1,B,analyticAt_const,rfl,hB,fun t => ?_⟩
      simpa [Pi.sub_apply] using hb t
    obtain ⟨G,H,hG,hg,hH,he⟩ := ih (Nat.pos_of_ne_zero h) (by omega)
    have hz : 1 - ζ^k ≠ 0 := sub_ne_zero.mpr
      (hζ.pow_ne_one_of_pos_of_lt h hd).symm
    let C : R := (1 - ζ^k)⁻¹ • H 0
    let F := fun t => H t + (ζ^k) • C - U t * C
    have hF : AnalyticAt ℂ F 0 :=
      (hH.add analyticAt_const).sub (ha.mul analyticAt_const)
    have hf : F 0 = 0 := by
      have heq : C - (ζ^k) • C = H 0 := by
        simpa only [sub_smul, one_smul] using (smul_inv_smul₀ hz (H 0))
      exact sub_eq_zero.mpr (by rw [hu,one_mul,← heq,sub_add_cancel])
    obtain ⟨B,hB,hb⟩ := factor_one hF hf
    refine ⟨fun t => G t + t^k • C,B,hG.add ((analyticAt_id.pow k).smul analyticAt_const),
      by simp [hg,zero_pow h],hB,fun t => ?_⟩
    dsimp only
    rw [mul_pow,mul_comm (ζ^k),mul_smul, mul_add, mul_smul_comm, pow_succ, mul_smul,
      ← hb]
    dsimp only [F]
    rw [smul_sub,smul_add,← he]
    abel


private theorem vanish {A H : ℂ → R} (hζ : IsPrimitiveRoot ζ d) (ha : AnalyticAt ℂ U 0)
    (hu : U 0 = 1) (hA : AnalyticAt ℂ A 0) (hz : A 0 = 0) (hh : ContinuousAt H 0)
    (he : ∀ᶠ t : ℂ in 𝓝 0, A (ζ*t) - U t * A t = t^d • H t)
    (k : ℕ) (hk : 0 < k) (hd : k ≤ d) :
    ∃ B : ℂ → R, AnalyticAt ℂ B 0 ∧ ∀ t : ℂ, A t = t^k • B t := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      simpa using factor_one hA hz
    obtain ⟨B,hB,hb⟩ := ih (Nat.pos_of_ne_zero h) (by omega)
    have ht : Tendsto (fun t : ℂ => ζ*t) (𝓝 0) (𝓝 0) := by
      simpa [Pi.mul_def] using! (continuous_const.mul continuous_id : Continuous (fun t : ℂ => ζ*t)).tendsto 0
    have hl : ContinuousAt (fun t : ℂ => (ζ^k) • B (ζ*t) - U t * B t) 0 := by
      have h' : ContinuousAt (fun t : ℂ => B (ζ*t)) 0 := by
        unfold ContinuousAt
        simp only [mul_zero]
        exact hB.continuousAt.tendsto.comp ht
      exact (continuousAt_const.smul h').sub (ha.continuousAt.mul hB.continuousAt)
    have hr : ContinuousAt (fun t : ℂ => t^(d-k) • H t) 0 :=
      (continuousAt_id.pow _).smul hh
    have heq : (ζ^k) • B (ζ*0) - U 0 * B 0 = (0:ℂ)^(d-k) • H 0 := by
      apply tendsto_nhds_unique_of_eventuallyEq
        (hl.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
        (hr.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t he' ht'
      change t ≠ 0 at ht'
      apply smul_right_injective R (pow_ne_zero k ht')
      dsimp only
      rw [smul_sub,← mul_smul, mul_comm (t^k),← mul_pow, ← mul_smul_comm,
          ← hb, ← hb, he', ← mul_smul,← pow_add,Nat.add_sub_of_le (by omega : k ≤ d)]
    rw [hu,one_mul,mul_zero,zero_pow (by omega : d-k ≠ 0),zero_smul] at heq
    have hz' : (ζ^k-1) • B 0 = 0 := by rw [sub_smul,one_smul,heq]
    have hb0 := (smul_eq_zero.mp hz').resolve_left
      (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt h hd))
    obtain ⟨C,hC,hc⟩ := factor_one hB hb0
    exact ⟨C,hC,fun t => by rw [hb,hc,pow_succ,mul_smul]⟩

theorem descend {G H A : ℂ → R} (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d)
    (ha : AnalyticAt ℂ U 0) (hu : U 0 = 1) (hg : AnalyticAt ℂ G 0) (hg0 : G 0 = 1)
    (hh : AnalyticAt ℂ H 0) (hf : ∀ t : ℂ, G (ζ*t) - U t * G t = (t^d) • H t)
    (hA : AnalyticAt ℂ A 0)
    (he : ∀ᶠ t : ℂ in 𝓝 0, A (ζ*t) * U t = U t * A t) :
    ∃ B : ℂ → R, AnalyticAt ℂ B 0 ∧ ∀ t : ℂ, A t * G t - G t * A 0 = t^d • B t := by
  have ht : ContinuousAt (fun t : ℂ => A (ζ*t)) 0 := by
    have ha : ContinuousAt A (ζ*0) := by rw [mul_zero]; exact hA.continuousAt
    exact ha.comp (f := fun t : ℂ => ζ*t) (by fun_prop)
  apply vanish (A := fun t => A t * G t - G t * A 0)
    (H := fun t => A (ζ*t) * H t - H t * A 0) hζ ha hu
    ((hA.mul hg).sub (hg.mul analyticAt_const)) (by simp [hg0])
    ((ht.mul hh.continuousAt).sub (hh.continuousAt.mul continuousAt_const)) _ d hd le_rfl
  filter_upwards [he] with t ht'
  rw [sub_eq_iff_eq_add.mp (hf t),mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    smul_sub,← mul_assoc,ht',mul_assoc,mul_assoc,mul_sub]
  abel

end XXZ.Step37.Cyclic
