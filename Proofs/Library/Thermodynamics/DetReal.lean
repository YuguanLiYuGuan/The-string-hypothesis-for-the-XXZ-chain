import XXZ.PhaseFourDetPositive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Step 65 (4) along the entire closed real interval.
Use the actual saturated frame of PhaseFourSiteFrame and recover
coordinates on its eigenlines also at X = 2. The branch parameter
is η, so that X-2 has order two at the endpoint. -/
noncomputable section
open Polynomial Complex Filter Finset Matrix
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site
variable {n : ℕ} {α : ℂ} {x : ℝ} {U : Step34.Mat n} {H : ℂ → FcMat n}
    {w : Word n → ℂ → Index n → ℂ}

theorem real_frame (h : PhysicalFrame x U H) (he : (x:ℂ) = 2*cosh α) :
    (∀ᶠ z in 𝓝 α, IsUnit (Step61.Site.along H z).det) ∧
    ∀ i, Eigenline n α (Step61.Site.column H i) := by
  have ha := h.analytic
  have hb := h.action
  rw [he] at ha hb
  have hc : AnalyticAt ℂ (fun z => 2*cosh z) α := by fun_prop
  have hd := hc.continuousAt.eventually hb
  have hu : ∀ᶠ z in 𝓝 α, IsUnit (Step61.Site.along H z).det := hd.mono fun _ hz => hz.1
  refine ⟨hu,fun i => ⟨fun j => (ha j i).comp (f:=fun z => 2*cosh z) hc,?_,?_⟩⟩
  · exact (linearIndependent_cols_of_det_ne_zero hu.self_of_nhds.ne_zero).ne_zero i
  filter_upwards [hd] with z hz
  exact frame_action (W:=Step61.Site.along H z) (fun P hp => ⟨_,hz.2 P hp⟩) i

structure AtReal (n : ℕ) (x : ℝ) (α : ℂ) (U : Step34.Mat n) (H : ℂ → FcMat n)
    (w : Word n → ℂ → Index n → ℂ) : Prop where
  parameter : (x:ℂ) = 2*cosh α
  physical : PhysicalFrame x U H
  coordinates : ∀ i, Coordinates α (Step61.Site.column H i) (w i)
  homogeneous : ∀ᶠ z in 𝓝[≠] α, ∀ i, site n (cosh z) (w i z) = X^(2*n)
  product : ∀ᶠ z in 𝓝[≠] α,
    value n z * (∏ i, (B (w i z)).det) = factor n z * (∏ i, (J (cosh z) (w i z)).det)

theorem at_real (n : ℕ) (h : (x:ℂ) = 2*cosh α) : ∃ U H w, AtReal n x α U H w := by
  obtain ⟨U,H,hf⟩ := frame_exists n x
  obtain ⟨hu,hl⟩ := real_frame hf h
  choose w hw using fun i => (hl i).coefficients
  exact ⟨U,H,w,h,hf,hw,eventually_all.mpr (fun i => (hw i).site_eq (hl i)),punctured hu hw⟩

theorem all_interior (n : ℕ) (hl : -2 < x) (hr : x < 2) :
    ∃ α U H w, ∃ b j : Word n → ℤ, AtReal n x α U H w ∧
      (∀ i, meromorphicOrderAt (fun z => (B (w i z)).det) α = b i) ∧
      (∀ i, meromorphicOrderAt (fun z => (J (cosh z) (w i z)).det) α = j i) ∧
      ((poly n).rootMultiplicity (x : ℂ) : ℤ) = ∑ i, (j i - b i) := by
  let a := Real.arccos (x/2)
  let α := (a:ℂ)*I
  have he : (x:ℂ) = 2*cosh α := by
    rw [show cosh α = (Real.cos a:ℂ) by rw [ofReal_cos,←cosh_mul_I],
      show Real.cos a = x/2 from Real.cos_arccos (by linarith) (by linarith)]
    push_cast
    ring
  have hs : sinh α ≠ 0 := by
    intro hz
    have h := cosh_sq_sub_sinh_sq α
    rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at h
    have e : (x:ℂ)^2 = 4 := by rw [he,mul_pow,h];norm_num
    have e' : x^2 = 4 := by exact_mod_cast e
    nlinarith
  obtain ⟨U,H,w,h⟩ := at_real n he
  obtain ⟨b,j,hb,hj,hm⟩ := finite_orders hs (real_frame h.physical he).1 h.coordinates
  rw [←he] at hm
  exact ⟨α,U,H,w,b,j,h,hb,hj,hm⟩

theorem positive_data (n : ℕ) :
    ∃ U H w, ∃ b j : Word n → ℤ, AtReal n 2 0 U H w ∧
      (∀ i, meromorphicOrderAt (fun z => (B (w i z)).det) 0 = b i) ∧
      (∀ i, meromorphicOrderAt (fun z => (J (cosh z) (w i z)).det) 0 = j i) ∧
      2*((poly n).rootMultiplicity 2 : ℤ) =
        2*(2*n*Fintype.card (Word n):ℤ) + ∑ i, (j i - b i) := by
  obtain ⟨U,H,w,h⟩ := at_real n (x:=2) (α:=0) (by simp)
  have hw := h.coordinates
  have hm := nonzero_near (real_frame h.physical h.parameter).1 hw
  have hb (i) : ∃ b : ℤ, meromorphicOrderAt (fun z => (B (w i z)).det) 0 = b := by
    have hc := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (related_B (hw i)).1).mpr
      (hm.mono fun _ hz => (hz i).1)
    exact ⟨_,(WithTop.coe_untop₀_of_ne_top hc).symm⟩
  have hj (i) : ∃ j : ℤ, meromorphicOrderAt (fun z => (J (cosh z) (w i z)).det) 0 = j := by
    have hc := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (related_J (hw i)).1).mpr
      (hm.mono fun _ hz => (hz i).2)
    exact ⟨_,(WithTop.coe_untop₀_of_ne_top hc).symm⟩
  choose b eb using hb
  choose j ej using hj
  refine ⟨U,H,w,b,j,h,eb,ej,?_⟩
  let f (z : ℂ) := ∏ i, (B (w i z)).det
  let g (z : ℂ) := ∏ i, (J (cosh z) (w i z)).det
  have mf : MeromorphicAt f 0 := .fun_prod (fun i _ => (related_B (hw i)).1)
  have mg : MeromorphicAt g 0 := .fun_prod (fun i _ => (related_J (hw i)).1)
  have e := meromorphicOrderAt_congr
    (show value n * f =ᶠ[𝓝[≠] 0] factor n * g from h.product)
  rw [meromorphicOrderAt_mul (value_analytic _ _).meromorphicAt mf,
      meromorphicOrderAt_mul (factor_analytic _ _).meromorphicAt mg,
      Isotropic.value_order_zero,Isotropic.factor_order_zero] at e
  unfold f g at e
  rw [meromorphicOrderAt_fun_prod (fun i _ => (related_B (hw i)).1),
      meromorphicOrderAt_fun_prod (fun i _ => (related_J (hw i)).1)] at e
  simp_rw [eb,ej] at e
  have cs (a : Word n → ℤ) : (∑ i, (a i : WithTop ℤ)) = ((∑ i, a i : ℤ) : WithTop ℤ) :=
    (map_sum (WithTop.addHom : ℤ →+ WithTop ℤ) a univ).symm
  rw [cs,cs,←WithTop.coe_add,←WithTop.coe_add,WithTop.coe_inj] at e
  push_cast at e
  rw [sum_sub_distrib]
  linarith

end XXZ.Step65.Det
