import XXZ.PhaseThreeJetEquation

/-! Step 61 resolve §5. Telescope the ratios on a full shift orbit.
For the closing term the coefficients move at both ends in the same way,
so the divided difference is the ordinary polynomial Wronskian. -/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step61.Chart.FirstOrder
open Step37 FcWronskian Step60.Fusion Orbit
variable {n m d : ℕ} {α : ℂ} {P Q : ℂ → ℂ[X]} {T U : ℂ → ℂ → ℂ}

variable {v : ℂ}

def spot (v : ℂ) (j : ℕ) (z : ℂ) := s (v+j*z)
def quotVal (P Q : ℂ → ℂ[X]) (v : ℂ) (j : ℕ) (z : ℂ) :=
  (P z).eval (spot v j z) / (Q z).eval (spot v j z)

theorem spots (v : ℂ) (j : ℕ) (α : ℂ) : AnalyticAt ℂ (spot v j) α := by
  unfold spot s
  fun_prop

theorem difference (hn : 0 < n) (hs : sinh α ≠ 0) (he : α.re = 0)
    (hp : Branch n α P T) (hq : Branch n α Q U) (h : EqualJet α T U)
    (hv : 0 < v.re) (ha : ∀ i ≤ m, (Q α).eval (spot v i α) ≠ 0) :
    Tendsto (fun z => (quotVal P Q v m z - quotVal P Q v 0 z)/(z-α))
      (𝓝[≠] α) (𝓝 0) := by
  have hj (j : ℕ) (hj : j ∈ range m) :
      Tendsto (fun z => (quotVal P Q v (j+1) z - quotVal P Q v j z)/(z-α))
        (𝓝[≠] α) (𝓝 0) := by
    let x (z : ℂ) := v+j*z+z/2
    have hx : ContinuousAt x α := by unfold x; fun_prop
    have hr : 0 < (x α).re := by simp [x,he,hv]
    have hh (i : ℕ) : ContinuousAt (fun z => (Q z).eval (spot v i z)) α :=
      (hq.poly.value (spots v i α)).continuousAt
    have hb := ha (j+1) (mem_range.mp hj)
    have hc := ha j (mem_range.mp hj).le
    have ht := (det_limit hn hs hp hq h hx hr).div
      (((hh (j+1)).mul (hh j)).tendsto.mono_left nhdsWithin_le_nhds) (mul_ne_zero hb hc)
    rw [zero_div] at ht
    refine ht.congr' ?_
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [(hh (j+1)).eventually_ne hb,(hh j).eventually_ne hc] with z h₁ h₂
    have hx₁ : s (x z + z/2) = spot v (j+1) z := by
      unfold spot x; congr 1; push_cast;ring
    have hx₂ : s (x z - z/2) = spot v j z := by
      unfold spot x; congr 1; ring
    dsimp only [detShift,quotVal,Pi.div_apply,Pi.mul_apply]
    rw [hx₁,hx₂,div_right_comm,div_sub_div _ _ h₁ h₂]
    ring
  have ht := tendsto_finsetSum (range m) hj
  have he' (b : ℂ) : (∑ i ∈ range m, (quotVal P Q v (i + 1) b - quotVal P Q v i b)) =
      quotVal P Q v m b - quotVal P Q v 0 b := sum_range_sub (fun j => quotVal P Q v j b) _
  simpa only [← sum_div,he',sum_const_zero] using ht

theorem zero_at (hn : 0 < n) (hm : 0 < m) (hs : sinh α ≠ 0) (he : α.re = 0)
    (hd : (m:ℂ)*α = d*Real.pi*I)
    (hp : Branch n α P T) (hq : Branch n α Q U) (h : EqualJet α T U)
    (hv : 0 < v.re) (ha : ∀ i ≤ m, (Q α).eval (spot v i α) ≠ 0) :
    (wronskian (Q α) (P α)).eval (s v) = 0 := by
  have he₀ : spot v 0 α = s v := by simp [spot]
  have he₁ : spot v m α = s v := by
    have hh := period (s:=m) α (v-α/2) ⟨d,hd⟩ 0
    rw [zero_add, show v-α/2+(m:ℂ)*α+α/2 = v+m*α by ring,
      show v-α/2+((0:ℕ):ℂ)*α+α/2 = v by push_cast;ring] at hh
    exact hh
  have hz : 0 < (v+m*α).re := by simp [he,hv]
  have hk : sinh (2*(v+m*α)) * (m:ℂ) ≠ 0 :=
    mul_ne_zero (sinh_right (v:=2*(v+m*α)) (by simp [he];linarith)) (by exact_mod_cast hm.ne')
  have hdv : HasDerivAt (fun z => spot v m z - spot v 0 z)
      (sinh (2*(v+m*α)) * (m:ℂ)) α := by
    simp only [spot, Nat.cast_zero,zero_mul,add_zero,s]
    convert (((((hasDerivAt_id' α).const_mul (m:ℂ)).const_add v).csinh.pow 2).sub_const
      (sinh v ^ 2)) using 1
    rw [sinh_two_mul]
    norm_num; ring
  have ht := slope_zero hdv (by rw [he₀,he₁,sub_self])
  have hsec := (hq.poly.secant hp.poly (spots v m α) (spots v 0 α) (n+1)).continuousAt
  have hh (i : ℕ) : ContinuousAt (fun z => (Q z).eval (spot v i z)) α :=
    (hq.poly.value (spots v i α)).continuousAt
  have hb := ha m le_rfl
  have hc := ha 0 (Nat.zero_le _)
  have h1 := (ht.mul (hsec.tendsto.mono_left nhdsWithin_le_nhds)).div
    (((hh m).mul (hh 0)).tendsto.mono_left nhdsWithin_le_nhds) (mul_ne_zero hb hc)
  have h2 := difference hn hs he hp hq h hv ha
  have hh' := tendsto_nhds_unique_of_eventuallyEq h1 h2 (by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hp.monic,hq.monic,(hh m).eventually_ne hb,(hh 0).eventually_ne hc]
      with z hpz hqz h₁ h₂
    dsimp only [quotVal,Pi.div_apply,Pi.mul_apply]
    have dp : (P z).natDegree < n+1 := hpz.natDegree_eq ▸ Nat.lt_succ_self n
    have dq : (Q z).natDegree < n+1 := hqz.natDegree_eq ▸ Nat.lt_succ_self n
    rw [div_mul_eq_mul_div,sec_mul dq dp,div_right_comm,div_sub_div _ _ h₁ h₂]
    ring)
  have ht' := (mul_eq_zero.mp ((div_eq_zero_iff.mp hh').resolve_right
    (mul_ne_zero hb hc))).resolve_left hk
  rw [he₀,he₁,sec_diagonal (by rw [hq.monic.self_of_nhds.natDegree_eq];omega)
    (by rw [hp.monic.self_of_nhds.natDegree_eq];omega)] at ht'
  exact ht'

end XXZ.Step61.Chart.FirstOrder

