import XXZ.PhaseFourSiteCurve

/-! Resolve §4 in ordered shift variables. For each target
coefficient use the curve in FcDirections. A single common
matrix frame along the curve makes the first d−1 terms vanish.
Taking its d-th coefficient supplies the required site direction. -/
noncomputable section
open Polynomial Complex Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison

variable {n m d : ℕ} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    {M : ShiftOps n}

def SourceDirection (n m d : ℕ) (A B : ℂ → ℂ[X]) (v : Values n 0) :=
  ∃ e : ℂ → Values n 0, DifferentiableAt ℂ e (angle d m) ∧
    ∀ᶠ z in 𝓝[≠] angle d m, Jac.partialMap
      (fun p : ℂ × Values n 0 => original n p.1 p.2)
      (z,unscaled n (δ m z)⁻¹ (data n A B z))
      (unscaled n (δ m z)⁻¹ (e z)) = v

theorem SourceDirection.all {a b : ℂ → ℂ[X]}
    (h : ∀ i : Var n 0, SourceDirection n m d a b (Pi.single i (-1))) :
    SiteVariation n m d a b := by
  intro y
  choose e he hd using h
  refine ⟨fun z => ∑ i, (-y i) • e i z,?_ ,?_⟩
  · exact DifferentiableAt.fun_sum (fun i _ => (he i).const_smul (-y i))
  filter_upwards [eventually_all.mpr hd] with z hz
  simp only [map_sum,map_smul,hz]
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

structure Ordered (m d : ℕ) (H : ℂ → Sq n ℂ)
    (A B : Word n → ℂ → ℂ[X]) (M : ShiftOps n) : Prop where
  poles : ShiftPoles (angle d m) M
  read : Reads M (angle d m)
  generic : ∃ p : Shifts (2*n) → ℂ, AnalyticAt ℂ p 0 ∧ (∃ᶠ θ in 𝓝 0, p θ ≠ 0) ∧
    ∀ᶠ θ in 𝓝 0, Imaginary θ → p θ ≠ 0 → Nonempty (Test m d θ M)
  homogeneous : ∀ᶠ z in 𝓝[≠] angle d m, M (z,0) = siteMatrix H A B z
  equation : ∀ᶠ z in 𝓝[≠] angle d m, ∃ P : Var n 0 → FcExpr (Var n 0),
    mapCoeff n (cosh z) = fcValues P ∧ ∀ᶠ θ in 𝓝 0, ∀ j,
    (P j).matrix (scaleMatrix n (δ m z)⁻¹ (M (z,θ))) =
      fcSiteCoordinates n θ j • (1 : Sq n ℂ)

theorem Ordered.direction (h : Ordered m d H A B M)
    (hp : PhysicalFrame (center d m) U H) (hm : 2 ≤ m) (hd : d.Coprime m)
    (i : Word n) (b : Var n 0) :
    SourceDirection n m d (A i) (B i) (Pi.single b (-1)) := by
  have hs : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  obtain ⟨k,ζ,θ,R,hk,hζ,hθ,h₀,hc,ha,hr,he⟩ := h.read.curve hs b
  obtain ⟨G,hG,hg⟩ := moving_frame hζ ha hr k hk le_rfl
  obtain ⟨p,hp',hn,hs'⟩ := h.generic
  let N := fun q : ℂ × ℂ => M (q.1,θ q.2)
  have hN (j : Var n 0) : Cleared (angle d m) (fun q => N q j) :=
    h.poles.curve hm hd hp' hn hs' hθ h₀ j
  choose D hD heD using fun j => ((hN j).difference hG).term k
  let e := fun z j => frameEntry (along H z) (D j z) i
  refine ⟨e,differentiableAt_pi.mpr
    (fun j => frame_differentiable hp (hD j).differentiableAt i),?_⟩
  have ht : Tendsto θ (𝓝 0) (𝓝 0) := by simpa only [h₀] using hθ.continuousAt.tendsto
  have hz : ∀ᶠ z in 𝓝 (angle d m), IsUnit (along H z).det ∧
      (AnalyticAt ℂ (fun t => R (z,t)) 0 ∧ R (z,0) = 1) ∧
      AnalyticAt ℂ (fun t => G (z,t)) 0 :=
    hp.unit.and (((slices ha).and hr).and (slices hG))
  filter_upwards [hz.filter_mono nhdsWithin_le_nhds,hg.filter_mono nhdsWithin_le_nhds,
    eventually_all.mpr heD,eventually_all.mpr (fun j => (hN j).slices),
    he,h.homogeneous,h.equation,Jac.delta_event hm hd] with z hz' hg' he' hN' hc' hm' hf hδ
  obtain ⟨hu,⟨ha',hr'⟩,hG'⟩ := hz'
  obtain ⟨hg₀,L,hL,hf'⟩ := hg'
  have h0 (j) : N (z,0) j * along H z =
      along H z * diagonal (fun k => data n (A k) (B k) z j) := by
    simp only [N,h₀,hm',siteMatrix,localMatrix,Matrix.mul_assoc _ (along H z)⁻¹,
      nonsing_inv_mul _ hu,mul_one]
  have he'' : e z = fun j => frameEntry (along H z)
      (term k (difference (fun q => N q j) G) z) i :=
    funext fun j => congrArg (fun X => frameEntry (along H z) X i) (he' j).symm
  rw [he'']
  obtain ⟨P,hP,hEq⟩ := hf
  refine jet_direction (n:=n) (c:=(δ m z)⁻¹) (U:=R) (G:=G) hu hδ.1 N
    (fun k => data n (A k) (B k) z) h0 b hk hζ ha' hr' hG' hg₀ hL hf' hN' hc' P hP ?_ i
  filter_upwards [ht.eventually hEq] with t h'
  intro j
  exact (h' j).trans (by rw [hc])

theorem Ordered.variation (h : Ordered m d H A B M)
    (hp : PhysicalFrame (center d m) U H) (hm : 2 ≤ m) (hd : d.Coprime m)
    (i : Word n) : SiteVariation n m d (A i) (B i) :=
  SourceDirection.all (h.direction hp hm hd i)

theorem Homogeneous.first_order_of_ordered (h : Homogeneous n m d U H A B τ)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m) (hv : Ordered m d H A B M) :
    Function.Injective (fun i => (values U (center d m) i,slopeValues U (center d m) i)) :=
  h.first_order hn hm hd (hv.variation h.frame hm hd)

end XXZ.Step61.Site

end
