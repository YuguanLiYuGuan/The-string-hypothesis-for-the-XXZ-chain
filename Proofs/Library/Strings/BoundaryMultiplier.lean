import StringsIX.BoundaryVariation
import StringsIX.BoundaryPeriod

/-! Open-chain multiplier as a meromorphic function of one boundary
coefficient. No analyticity of the basis as the boundary varies is used. -/
noncomputable section
namespace XXZ.StringsIX.Boundary
open Complex Filter Terminal
open scoped Topology
variable {s p : ℕ} {η t v w : ℂ}
set_option maxHeartbeats 1100000

def multiplier (s : ℕ) (η w v t : ℂ) :=
  prodB s η w t * prodB s η w v / (prodB s η w (-t) * prodB s η w (-v))

theorem transv {F G : ℂ → ℂ} {a d c : ℂ} (hc : c ≠ 0)
    (hf : HasDerivAt F d a) (hd : d ≠ 0) (hg : DifferentiableAt ℂ G a)
    (ha : F a = 0) (hn : G a ≠ 0) : ∃ v, HasDerivAt (fun t => 1 + c*F t/G t) v a ∧ v ≠ 0 := by
  refine ⟨_,((hf.const_mul c).div hg.hasDerivAt hn).const_add 1,?_⟩
  rw [ha,mul_zero,zero_mul,sub_zero]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hc hd) hn) (pow_ne_zero _ hn)

theorem multiplier_ne (hs : 0 < s) (hp : p.Coprime s)
    (hw : exp ((s:ℂ)*w) ≠ exp (-(s:ℂ)*w)) (hc : coeff t v ≠ 0)
    (hd : prodB s (angle p s) w (-t) * prodB s (angle p s) w (-v) ≠ 0)
    (hm : multiplier s (angle p s) w v t = 1) :
    ∃ z, HasDerivAt (multiplier s (angle p s) w v) z t ∧ z ≠ 0 := by
  let η := angle p s
  let G := fun x => prodB s η w (-x) * prodB s η w (-v)
  let F := fun x => prodB s η w x * prodB s η w v
  let c₁ := (-1:ℂ)^(p*(s-1)) * (exp (s*w) - exp (-(s:ℂ)*w))
  have hh : c₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (sub_ne_zero.mpr hw)
  have eq (x : ℂ) : F x - G x = c₁ * defect s v x := by
    unfold F G η c₁ defect
    rw [diff hs (primitive hs hp),mul_right_comm,phase hs p w]
  have h₁ : defect s v t = 0 :=
    (mul_eq_zero.mp ((eq t).symm.trans (sub_eq_zero.mpr ((div_eq_one_iff_eq hd).mp hm)))).resolve_left hh
  have h₂ : DifferentiableAt ℂ G t := by
    unfold G η
    simp only [factor hs (primitive hs hp),c]
    fun_prop
  obtain ⟨u,hu,hne⟩ := defect_ne hs h₁ hc
  obtain ⟨z,hz,hz'⟩ := transv hh hu hne h₂ h₁ hd
  refine ⟨z,hz.congr_of_eventuallyEq ?_,hz'⟩
  filter_upwards [h₂.continuousAt.eventually_ne hd] with x hx
  change F x / G x = 1 + c₁*defect s v x/G x
  rw [← eq,sub_div,div_self hx]
  ring

#print axioms multiplier_ne
end XXZ.StringsIX.Boundary
end
