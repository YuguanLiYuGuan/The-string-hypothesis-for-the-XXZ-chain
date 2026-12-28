import XXZ.PhaseThreeChartSlots
import XXZ.PhaseThreeChartSurject
import Mathlib.Algebra.Module.Projective

/-! A fixed complement of the kernel can be chosen in the coefficient
space. Its coordinates are the unomitted coefficients of H. -/
noncomputable section
open Polynomial Module
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d n k a e : ℕ} {R B S : ℂ[X]}

theorem lift_range {A C G : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup G] [Module ℂ G]
    (f : A →ₗ[ℂ] G) (g : C →ₗ[ℂ] G) (h : LinearMap.range g ≤ LinearMap.range f) :
    ∃ l : C →ₗ[ℂ] A, f.comp l = g := by
  let u := g.codRestrict (LinearMap.range f) fun t => h ⟨t,rfl⟩
  obtain ⟨l,hl⟩ := Module.projective_lifting_property f.rangeRestrict u f.surjective_rangeRestrict
  exact ⟨l,LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun hl x)⟩

theorem lift_complement {A C G : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup G] [Module ℂ G]
    (f : A →ₗ[ℂ] G) (g : C →ₗ[ℂ] G) (h : LinearMap.range g = LinearMap.range f)
    (hi : Function.Injective g) :
    ∃ l : C →ₗ[ℂ] A, f.comp l = g ∧ Function.Injective l ∧
       IsCompl (LinearMap.ker f) (LinearMap.range l) := by
  obtain ⟨l,hl⟩ := lift_range f g h.le
  have hi' : Function.Injective (f.comp l) := hl.symm ▸ hi
  refine ⟨l,hl,fun x y hxy => hi' (by rw [LinearMap.comp_apply,LinearMap.comp_apply,hxy]),?_⟩
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ hh ⟨x,rfl⟩
    have hx : x = 0 := hi' (by rw [map_zero];exact LinearMap.mem_ker.mp hh)
    rw [hx,map_zero]
  · rw [codisjoint_iff,eq_top_iff]
    intro x _
    obtain ⟨y,hy⟩ := h.ge (show f x ∈ LinearMap.range f from ⟨x,rfl⟩)
    refine Submodule.mem_sup.mpr ⟨x-l y,LinearMap.mem_ker.mpr ?_,l y,⟨y,rfl⟩,sub_add_cancel _ _⟩
    rw [map_sub,←LinearMap.comp_apply,hl,hy,sub_self]

set_option maxHeartbeats 1800000 in
theorem normal_coordinates (hm : 0 < m) (hd : d.Coprime m)
    (h : Size R (B.comp (orbitLambda m d)) S a e (high n m k))
    (hc : IsCoprime (B.comp (orbitLambda m d)) S)
    (ho : NoOrbit (orbitLambda m d) R)
    (hk : k*m ≤ n) (hdeg : R.natDegree = n-k*m) :
    ∃ l : Coordinates n m k →ₗ[ℂ] Input a e,
      ((bracket (angle d m) R _).comp (differential h)).comp l =
        (bracket (angle d m) R _).comp (representative n m k) ∧
      Function.Injective l ∧
      IsCompl (LinearMap.ker ((bracket (angle d m) R _).comp (differential h)))
        (LinearMap.range l) := by
  have h1 := (representatives hm hd h.rmonic.ne_zero ho hk hdeg).trans (image_eq hm h hc).symm
  have h2 := transverse hm hd h.rmonic.ne_zero ho hk hdeg
  apply lift_complement (A:=Input a e) (C:=Coordinates n m k) (G:=ℂ → ℂ)
  · exact h1
  · exact h2

end XXZ.Step61.Chart
