import AFZCount
import AFZPair
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Metric Raw
open scoped Topology Real ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

open scoped ComplexConjugate
namespace EndChart
variable {s c : ℂ → ℂ} {E : Set ℝ} {Y : EndChart s c E}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {N : ℕ → ℕ} {a : ℂ} {g : ∀ n, Ω n → ℂ → ℂ}

variable {d : ℕ} {D : Set ℝ} {test : ℝ → Prop} {S : ∀ n, Ω n → Set ℝ}
private theorem cross_of_real (A B : ℂ → ℂ) (y : ℝ) (h : (A y / B y).im = 0) :
    crossPhase A B y = 0 := by
  unfold crossPhase
  rw [Complex.conj_ofReal]
  by_cases hb : B y = 0
  · simp [hb]
  have H := Complex.re_add_im (A y / B y)
  rw [h, Complex.ofReal_zero, zero_mul, add_zero] at H
  set t : ℝ := (A y / B y).re
  rw [(div_eq_iff hb).mp H.symm, map_mul, Complex.conj_ofReal]
  ring

theorem small_of_data (hN : Tendsto N atTop atTop) (hY : Y.Window D test)
    {C H R : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) (hR : 0 < R)
    (h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ p : Sigma Ω in likely P,
      ∃ A B : ℂ → ℂ, DiscBound (N p.1) C R A ∧ DiscBound (N p.1) C R B ∧
      (∀ x ∈ S p.1 p.2, Y.valid δ x → (A (Y.y x) / B (Y.y x)).im = 0) ∧
      ∃ x : ℝ, |Y.y x| ≤ δ ∧ (A (Y.y x) / B (Y.y x)).re = 0 ∧
        Real.exp (-(H * N p.1)) ≤ ‖A (Y.y x)*B (Y.y x)‖) :
    Small P N (fun n i => S n i ∩ D) Y.y := by
  intro ε hε
  have hn := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (tendN P hN)
  let y := Y.y
  have hi := hY.inj
  obtain ⟨r,hr,hj⟩ := endpoint_count (show 0 ≤ 2*C+1 by positivity) hH hR (half_pos hε)
  filter_upwards [h, hY.safe, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr)]
    with δ he safe hδ hδr
  filter_upwards [he, hn.eventually (eventually_gt_atTop (0:ℝ)),
    hn.eventually (eventually_ge_atTop (2/ε))] with i hdata hpos hlarge
  change 0 < (N i.1 : ℝ) at hpos
  change 2/ε ≤ (N i.1 : ℝ) at hlarge
  have hn' : 0 < N i.1 := by exact_mod_cast hpos
  obtain ⟨A,B,hA,hB,hz,a,hay,he,hl⟩ := hdata
  have hl' : Real.exp (-(H * N i.1)) ≤ ‖crossPhase A B (y a)‖ := by
    rw [cross_peak A B _ he]
    exact hl.trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
  let U := {x ∈ S i.1 i.2 ∩ D | |y x| ≤ δ ∧ 0 < |y x|}
  have inj : InjOn (fun x => (y x : ℂ)) U :=
    fun _ _ _ _ hxy => hi (Complex.ofReal_injective hxy)
  have zero : ∀ x ∈ U, ‖(y x : ℂ)‖ ≤ δ ∧ crossPhase A B (y x) = 0 := by
    rintro x ⟨⟨hx,hx'⟩,h₁,h₂⟩
    exact ⟨by simpa using h₁, cross_of_real _ _ _ (hz _ hx ⟨safe x hx' h₂ h₁,h₂,h₁⟩)⟩
  obtain ⟨hfin,hbound⟩ := hj δ hδ (le_of_lt hδr) (N i.1) hn' (crossPhase A B) (y a)
    (by simpa using (hay.trans (show δ ≤ 2*δ by linarith [show 0 < δ from hδ])))
    (cross_analytic hA.1 hB.1) (cross_upper hn' hA.2 hB.2) hl' U _ inj zero
  let Z := {x | y x = 0}
  have hsub : Z.Subsingleton := fun _ hx _ hy => hi (Eq.trans hx (Eq.symm hy))
  have hun := hfin.union hsub.finite
  have hs : {x ∈ S i.1 i.2 ∩ D | |y x| ≤ δ} ⊆ U ∪ Z := by
    rintro x ⟨hx,hx'⟩
    rcases eq_or_ne (y x) 0 with e|e
    · exact Or.inr e
    · exact Or.inl ⟨hx,hx',abs_pos.mpr e⟩
  have hsub1 : Z.ncard ≤ 1 := (Set.ncard_le_one hsub.finite).mpr fun _ ha _ hb => hsub ha hb
  have hb := (ncard_le_ncard hs hun).trans ((ncard_union_le U Z).trans
    (Nat.add_le_add_left hsub1 _))
  refine ⟨hun.subset hs, ?_⟩
  have hx : 1 / (N i.1 : ℝ) ≤ ε / 2 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith [(div_le_iff₀ hε).mp hlarge]
  apply le_trans (b := ((U.ncard:ℝ)+1) / N i.1)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hb) hpos.le
  rw [add_div]
  linarith

#print axioms small_of_data
end EndChart

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
