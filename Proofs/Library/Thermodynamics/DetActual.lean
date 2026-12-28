import XXZ.PhaseFourDetNonzero
import XXZ.PhaseFourSiteCoordinates
import XXZ.PhaseThreeAngleOrders

/-! At every reduced interior node, the multiplicity of the actual
polynomial det G is a sum of finite differences of orders. This step
does not assign a level to a branch by generic specialization. -/
noncomputable section
open Complex Filter Polynomial Finset
open scoped Topology Real
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step60.Fusion Step61.Orbit Step61.Site
variable {n m d : ℕ} {α : ℂ} {H : ℂ → FcMat n} {w : Word n → ℂ → Index n → ℂ}

theorem finite_orders (hα : sinh α ≠ 0)
    (hh : ∀ᶠ z in 𝓝 α, IsUnit (H z).det)
    (hw : ∀ i, Coordinates α (fun z j => H z j i) (w i)) :
    ∃ b j : Word n → ℤ,
      (∀ i, meromorphicOrderAt (fun z => (B (w i z)).det) α = b i) ∧
      (∀ i, meromorphicOrderAt (fun z => (J (cosh z) (w i z)).det) α = j i) ∧
      ((poly n).rootMultiplicity (2*cosh α) : ℤ) = ∑ i, (j i - b i) := by
  have h := nonzero_near hh hw
  have hb (i) : ∃ b : ℤ, meromorphicOrderAt (fun z => (B (w i z)).det) α = b := by
    have hc := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (related_B (hw i)).1).mpr
      (h.mono fun _ hz => (hz i).1)
    exact ⟨_,(WithTop.coe_untop₀_of_ne_top hc).symm⟩
  have hj (i) : ∃ j : ℤ, meromorphicOrderAt (fun z => (J (cosh z) (w i z)).det) α = j := by
    have hc := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (related_J (hw i)).1).mpr
      (h.mono fun _ hz => (hz i).2)
    exact ⟨_,(WithTop.coe_untop₀_of_ne_top hc).symm⟩
  choose b eb using hb
  choose j ej using hj
  refine ⟨b,j,eb,ej,?_⟩
  have e := order_sum hα hh hw
  simp_rw [eb,ej] at e
  have cs (a : Word n → ℤ) : (∑ i, (a i : WithTop ℤ)) = ((∑ i, a i : ℤ) : WithTop ℤ) :=
    (map_sum (WithTop.addHom : ℤ →+ WithTop ℤ) a univ).symm
  rw [cs,cs,←WithTop.coe_add,WithTop.coe_inj] at e
  rw [sum_sub_distrib,eq_sub_iff_add_eq]
  exact e

theorem node_eq (m d : ℕ) : (Angle.node m d:ℂ) = 2*cosh (angle d m) := by
  rw [Angle.node,ofReal_mul,ofReal_ofNat,ofReal_cos,←cosh_mul_I,angle]
  push_cast
  congr 2
  ring

structure AtNode (n m d : ℕ) (H : ℂ → FcMat n) (A T₁ : Word n → ℂ → ℂ[X])
    (w : Word n → ℂ → Index n → ℂ) (b j : Word n → ℤ) : Prop where
  coordinates : ∀ i, Coordinates (angle d m) (Step61.Site.column H i) (w i)
  polynomials : ∀ᶠ z in 𝓝[≠] angle d m, ∀ i,
    A i z = Q n (w i z) ∧ T₁ i z = C (δ m z) * FcWronskian.T n (w i z)
  product : ∀ᶠ z in 𝓝[≠] angle d m,
    value n z * (∏ i, (B (w i z)).det) = factor n z * (∏ i, (J (cosh z) (w i z)).det)
  sylvester : ∀ i, meromorphicOrderAt (fun z => (B (w i z)).det) (angle d m) = b i
  jacobian : ∀ i, meromorphicOrderAt (fun z => (J (cosh z) (w i z)).det) (angle d m) = j i
  multiplicity : ((poly n).rootMultiplicity (Angle.node m d:ℂ) : ℤ) = ∑ i, (j i - b i)

theorem at_node {U : Step34.Mat n} {A T₁ : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    (h : Step61.Site.Homogeneous n m d U H A T₁ τ) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ w b j, AtNode n m d H A T₁ w b j := by
  have hs : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (show 0 < m by omega) hd 1 (by omega) hm
  choose w hw he using h.coordinates hm hd
  obtain ⟨b,j,hb,hj,hmul⟩ := finite_orders hs h.frame.unit hw
  rw [←node_eq] at hmul
  exact ⟨w,b,j,hw,eventually_all.mpr he,punctured h.frame.unit hw,hb,hj,hmul⟩

theorem all_nodes (n : ℕ) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ U H A T₁ τ w b j,
      Step61.Site.Homogeneous n m d U H A T₁ τ ∧ AtNode n m d H A T₁ w b j := by
  obtain ⟨U,H,A,T₁,τ,h⟩ := homogeneous_all n hm hd
  obtain ⟨w,b,j,he⟩ := at_node h hm hd
  exact ⟨U,H,A,T₁,τ,w,b,j,h,he⟩

end XXZ.Step65.Det
