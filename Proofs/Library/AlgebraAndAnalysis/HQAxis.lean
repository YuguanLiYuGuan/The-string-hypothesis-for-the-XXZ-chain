import XXZ.Paper93BHQCircle
import XXZ.PhaseFourStationNodes

/-! At an arbitrary imaginary angle take the analytic representatives
of the Q coefficients, and allow the companion to be meromorphic.
Continue the circle inequality on each column before taking roots. -/
noncomputable section
open Filter Polynomial Complex Matrix
open scoped Topology
namespace XXZ.Paper93B.HQ
open Step33 Step37 Step37.FcWronskian Step61.Fixed.Comparison Step61.Site
  Step61.Site.Fusion Step65.Det
variable {n : ℕ} {α : ℂ} {v : ℂ → Word n → ℂ} {w : ℂ → Index n → ℂ}
    {P : Formula n} {F : Fin n → ℂ → FcMat n}

theorem near_line (hp : UnscaledRead P) (hw : Coordinates α v w) :
    ∀ᶠ z in 𝓝[≠] α, ∀ j, recovered P (z,0) j *ᵥ v z = w z j • v z := by
  apply eventually_all.mpr
  intro j
  obtain ⟨_,M,hm,hf,he⟩ := hw j
  have hM : RealAction (fun p : Line n => p.w j) M := ⟨hm,hf⟩
  filter_upwards [(hp.real j).unique hM α,he] with z hz hy
  change applied (P j) z 0 *ᵥ v z = _
  rw [hz,hy]

theorem column_circle (hn : 1 ≤ n) (hi : α.re = 0)
    (hv : Eigenline n α v)
    (hF : ∀ j, AtCenter α (fun p : Line n => p.w (.inl j)) (F j)) :
    ∃ a : Fin n → ℂ, (∀ j, F j α *ᵥ v α = a j • v α) ∧
      ∀ z : ℂ, ‖z‖=(4*(n:ℝ))^2 →
        ‖(input n 1 a).eval (Step65.Orbits.Annulus.x z)‖ ≤ bound n := by
  obtain ⟨w,hw⟩ := hv.coefficients
  choose a ha hrel hval using fun j =>
    Step65.Physical.read_analytic hv (hw (.inl j)) (hF j)
  let b := fun z j => a j z
  let t := fun z => Sum.elim (b z) (w z ∘ Sum.inr)
  have hc : Coordinates α v t := by
    rintro (j|j)
    · exact hrel j
    exact hw (.inr j)
  refine ⟨b α,?_,?_⟩
  · intro j
    obtain ⟨N,hN,he⟩ := hval j
    rw [(hF j).eq hN]
    exact he
  intro z hz
  have he := Step60.Free.Lifting.analytic_input n 1 (d:=b)
    (v:=fun _ => Step65.Orbits.Annulus.x z) ha analyticAt_const
  apply le_of_tendsto_of_frequently
    (he.continuousAt.norm.tendsto.mono_left (nhdsWithin_le_nhds (s:={α}ᶜ)))
  obtain ⟨P,hP⟩ := unscaled_read n
  have hf := (Step65.Station.axis_limit hi).and_eventually
    ((near_line hP hc).and ((eligible_event P 0 α).and
      (hv.nonzero.filter_mono nhdsWithin_le_nhds)))
  exact hf.mono fun y h => regular_circle hn hP h.2.2.1 h.1 h.2.2.2 h.2.1 hz

theorem real_parameter (hi : α.re = 0) :
    ((2*Real.cos α.im:ℝ):ℂ) = 2*cosh α := by
  have hh : ((α.im:ℝ):ℂ) * I = α := by
    simpa only [hi,ofReal_zero,zero_add] using α.re_add_im
  rw [ofReal_mul,ofReal_ofNat,ofReal_cos,←cosh_mul_I,hh]

theorem frame_circle (hn : 1 ≤ n) (hi : α.re = 0)
    (hF : ∀ j, AtCenter α (fun p : Line n => p.w (.inl j)) (F j)) :
    ∃ (U : FcMat n) (a : Word n → Fin n → ℂ), U.det ≠ 0 ∧
      (∀ i j, F j α *ᵥ (fun k => U k i) = a i j • (fun k => U k i)) ∧
      ∀ i (z : ℂ), ‖z‖=(4*(n:ℝ))^2 →
        ‖(input n 1 (a i)).eval (Step65.Orbits.Annulus.x z)‖ ≤ bound n := by
  obtain ⟨_,H,hH⟩ := frame_exists n (2*Real.cos α.im)
  obtain ⟨hu,hv⟩ := real_frame hH (real_parameter hi)
  choose a ha hb using fun i => column_circle hn hi (hv i) hF
  exact ⟨Step61.Site.along H α,a,hu.self_of_nhds.ne_zero,ha,hb⟩

theorem det_root (hn : 1 ≤ n) (hi : α.re = 0)
    (hF : ∀ j, AtCenter α (fun p : Line n => p.w (.inl j)) (F j))
    {r : ℂ} (hr : (evaluate n n 1 (fun j => F j α) r).det = 0) :
    ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2 := by
  obtain ⟨U,a,hU,ha,hb⟩ := frame_circle hn hi hF
  have he : (evaluate n n 1 (fun j => F j α) r).det =
      ∏ i, (input n 1 (a i)).eval r :=
    by_columns hU fun i => evaluate_action n 1 r _ (a i) (ha i)
  rw [he] at hr
  obtain ⟨i,_,hi'⟩ := Finset.prod_eq_zero_iff.mp hr
  let w : Index n → ℂ := Sum.elim (a i) (fun _ => 0)
  have hm : (input n 1 (a i)).Monic ∧ (input n 1 (a i)).natDegree = n := Q_leading n w
  exact GB.quadratic_root hm.1 hn hm.2 (by positivity) (hb i) hi'

theorem scalar_root (hn : 1 ≤ n) (hi : α.re = 0)
    (hF : ∀ j, AtCenter α (fun p : Line n => p.w (.inl j)) (F j))
    {x : Word n → ℂ} (hx : x ≠ 0) {a : Fin n → ℂ}
    (ha : ∀ j, F j α *ᵥ x = a j • x)
    {r : ℂ} (hr : (input n 1 a).IsRoot r) :
    ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2 := by
  apply det_root hn hi hF
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x,hx,?_⟩
  rw [evaluate_action n 1 r _ a ha,show (input n 1 a).eval r=0 from hr,zero_smul]

end XXZ.Paper93B.HQ
