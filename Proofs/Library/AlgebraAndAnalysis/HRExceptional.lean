import XXZ.Paper93BHExceptional
import XXZ.PhaseFourSiteDirections
import XXZ.PhaseFourStationNodes

/-! The scaled joint characters at a removable point and the analytic
homogeneous frame, for Appendix A.3. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology
namespace XXZ.Paper93B.HR
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site
  Step65.Station
set_option maxHeartbeats 1000000
variable {n m d : ℕ} {P : Formula n} {U : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

/-- At the centre the top coefficient of the second polynomial vanishes.
Consequently the low coefficients still determine the pair. -/
theorem node_injective (h : Homogeneous n m d U H A B τ)
    (hm : 2 ≤ m) (hd : d.Coprime m) :
    Function.Injective (fun i => data n (A i) (B i) (angle d m)) := by
  intro i l hil
  have a := (h.solution i).center
  have b := (h.solution l).center
  have e := (coord_injective (le_refl n) a.monic b.monic a.degree b.degree
    (by simpa using a.upper) (by simpa using b.upper) a.repr b.repr
    (a.repr.trans b.repr.symm) (fun _ => rfl) (fun _ => rfl) hil).2
  exact (h.injective hm hd (h.variations hm hd)) (Prod.ext e.1 e.2)

theorem exceptional_near (h : Homogeneous n m d U H A B τ)
    (hr : UnscaledRead P) (hel : XXZ.Paper93B.H.Defined P) (hm : 2 ≤ m) (hn : m ≤ n)
    (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m) :
    ∀ᶠ z in 𝓝 (angle d m), IsUnit (along H z).det ∧
      ∀ j, XXZ.Paper93B.H.extended P m 0 j z * along H z =
        along H z * diagonal (fun i => data n (A i) (B i) z j) := by
  let α := angle d m
  have he (i : Word n) : ∀ᶠ z in 𝓝[≠] α, ∀ j,
      XXZ.Paper93B.H.extended P m 0 j z *ᵥ Step61.Site.column H i z = data n (A i) (B i) z j • Step61.Site.column H i z := by
    filter_upwards [recover_point h hr hm hd i,near_regular n α,Jac.delta_event hm hd]
      with z hz hp hc j
    rw [XXZ.Paper93B.H.on_regular (hel z hp 0),XXZ.Paper93B.H.scaled,scaleMatrix,smul_mulVec,hz.2,smul_smul]
    have hj := congrFun (restored hc.2 (data n (A i) (B i) z)) j
    rw [unscaled_apply] at hj
    rw [hj]
  have hh (i k : Word n) (j : Index n) :
      ∀ᶠ z in 𝓝 α, (XXZ.Paper93B.H.extended P m 0 j z * along H z) k i =
        along H z k i * data n (A i) (B i) z j := by
    have hp : ∀ᶠ z in 𝓝[≠] α, (XXZ.Paper93B.H.extended P m 0 j z * along H z) k i =
        along H z k i * data n (A i) (B i) z j :=
      (he i).mono fun z hz => (congrFun (hz j) k).trans (mul_comm _ _)
    have hL : ContinuousAt (fun z => (XXZ.Paper93B.H.extended P m 0 j z * along H z) k i) α := by
      simp only [ContinuousAt, Matrix.mul_apply]
      apply tendsto_finsetSum
      intro l _
      exact (XXZ.Paper93B.H.at_node hr hel hm hn hd h0 h1 (θ:=0) (by simp) j k l).1.continuousAt.tendsto.mul
        (h.frame.regular l i).continuousAt.tendsto
    have hR : ContinuousAt (fun z => along H z k i * data n (A i) (B i) z j) α :=
      (h.frame.regular k i).continuousAt.mul
        ((continuous_apply j).continuousAt.comp (h.solution i).analytic_data.continuousAt)
    filter_upwards [eventually_nhdsWithin_iff.mp hp] with z hz
    by_cases hz' : z = α
    · subst z
      exact tendsto_nhds_unique_of_eventuallyEq
        (hL.tendsto.mono_left nhdsWithin_le_nhds)
        (hR.tendsto.mono_left nhdsWithin_le_nhds) hp
    exact hz hz'
  have hs := eventually_all.mpr fun i => eventually_all.mpr fun k => eventually_all.mpr (hh i k)
  filter_upwards [h.frame.unit,hs] with z hu hz
  refine ⟨hu,fun j => ?_⟩
  ext k i
  rw [mul_diagonal]
  exact hz i k j

theorem exceptional_frame (h : Homogeneous n m d U H A B τ)
    (hr : UnscaledRead P) (hel : XXZ.Paper93B.H.Defined P) (hm : 2 ≤ m) (hn : m ≤ n)
    (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m) :
    IsUnit (along H (angle d m)).det ∧
    Function.Injective (fun i => data n (A i) (B i) (angle d m)) ∧
    ∀ j, XXZ.Paper93B.H.extended P m 0 j (angle d m) * along H (angle d m) =
      along H (angle d m) * diagonal (fun i => data n (A i) (B i) (angle d m) j) := by
  have he := (exceptional_near h hr hel hm hn hd h0 h1).self_of_nhds
  exact ⟨he.1,node_injective h hm hd,he.2⟩

/-- In an invertible joint eigenbasis, any joint eigenvalue tuple agrees
with a diagonal tuple. Only one nonzero coordinate of the vector is needed. -/
theorem diagonal_member {W : FcMat n} {F : Index n → FcMat n}
    {x : Word n → Index n → ℂ} {χ : Index n → ℂ} (hu : IsUnit W.det)
    (he : ∀ j, F j * W = W * diagonal (fun i => x i j))
    {v : Word n → ℂ} (hv : v ≠ 0) (ha : ∀ j, F j *ᵥ v = χ j • v) :
    ∃ i, χ = x i := by
  have hw := (Matrix.isUnit_iff_isUnit_det W).mpr hu
  obtain ⟨u,hu'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hw v
  have hne : u ≠ 0 := fun hz => hv (by rw [←hu',hz,mulVec_zero])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  refine ⟨i,?_⟩
  funext j
  have hj := ha j
  rw [←hu',mulVec_mulVec,he,←mulVec_mulVec,←mulVec_smul] at hj
  have hi' := congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hw hj) i
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at hi'
  exact mul_right_cancel₀ hi hi'.symm

theorem exceptional_identify (h : Homogeneous n m d U H A B τ)
    (hr : UnscaledRead P) (hel : XXZ.Paper93B.H.Defined P) (hm : 2 ≤ m) (hn : m ≤ n)
    (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    (i : Word n) {χ : ℂ → Index n → ℂ} (hc : ContinuousAt χ (angle d m))
    (hx : χ (angle d m) = data n (A i) (B i) (angle d m))
    (hv : ∀ᶠ z in 𝓝 (angle d m), ∃ v : Word n → ℂ, v ≠ 0 ∧
      ∀ j, XXZ.Paper93B.H.extended P m 0 j z *ᵥ v = χ z j • v) :
    ∀ᶠ z in 𝓝 (angle d m), χ z = data n (A i) (B i) z := by
  have hs (l : Word n) : ∀ᶠ z in 𝓝 (angle d m), χ z = data n (A l) (B l) z → i = l := by
    by_cases hil : i = l
    · exact Eventually.of_forall fun _ _ => hil
    have hne := hx.trans_ne ((node_injective h hm hd).ne hil)
    exact ((hc.ne_iff_eventually_ne (h.solution l).analytic_data.continuousAt).mp hne).mono
      fun _ hn he => (hn he).elim
  filter_upwards [eventually_all.mpr hs,hv,exceptional_near h hr hel hm hn hd h0 h1]
    with z hz he hp
  obtain ⟨v,hv',ha⟩ := he
  obtain ⟨l,hl⟩ := diagonal_member (F:=fun j => XXZ.Paper93B.H.extended P m 0 j z)
    (x:=fun k => data n (A k) (B k) z) hp.1 hp.2 hv' ha
  exact (hz l hl).symm ▸ hl

end XXZ.Paper93B.HR
