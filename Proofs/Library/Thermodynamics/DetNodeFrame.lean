import XXZ.PhaseFourDetNodeNormal
import XXZ.PhaseFourDetNodeVariation

/-! Realize the data for the coefficient estimates at every
homogeneous branch, including the top coefficients omitted from
the input arrays. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
  Step65.Det Annulus
variable {n m d k : ℕ} {s : ℝ} {A B : ℂ → ℂ[X]}

structure Frame where
  n : ℕ
  m : ℕ
  d : ℕ
  k : ℕ
  scale : ℝ
  hm : 2 ≤ m
  hn : m ≤ n
  hd : d.Coprime m
  pos : 0 < d
  lt : d < m
  le : (n:ℝ) ≤ scale
  A : ℂ → ℂ[X]
  B : ℂ → ℂ[X]
  v : ℂ → FcWronskian.Index n → ℂ
  w : Normal n m k 0
  x : Param n m k 0
  a : ℂ → Param n m k 0
  regular : RegularPair n m d A B
  base : Base d (A (angle d m)) (B (angle d m)) w x
  project : Projected d (A (angle d m)) (B (angle d m)) w
  lift : Lift d A B w x a
  values : NodeValues n m d (Real.exp scale) A B
  variation : NodeVariation n m d (Real.exp scale) A B
  polynomials : ∀ᶠ z in 𝓝[≠] angle d m, A z=Q n (v z) ∧ B z=C (δ m z)*FcWronskian.T n (v z)

namespace Frame

variable (f : Frame)

def α := angle f.d f.m
def R := Step61.Chart.monic f.x.1
def P := Step61.Auxiliary.first f.x.2.1
def T := Step61.Chart.companion f.d f.x
def U := (has_slope f.regular.first).choose
def V := (has_slope f.regular.second).choose
def u := f.a f.α

theorem positive : 0 < f.m := lt_of_lt_of_le (by decide : 0 < 2) f.hm
theorem du : PolySlope f.A f.α f.U := (has_slope f.regular.first).choose_spec
theorem dv : PolySlope f.B f.α f.V := (has_slope f.regular.second).choose_spec

theorem second_coeff : ∀ᶠ z in 𝓝 f.α, (f.B z).natDegree ≤ f.n ∧ (f.B z).coeff f.n=0 := by
  filter_upwards [eventually_nhdsWithin_iff.mp
    (f.regular.equation.and (Jac.delta_event f.hm f.hd))] with z hz
  by_cases h₀ : z=angle f.d f.m
  · subst z
    exact ⟨by simpa using f.regular.center.upper,f.regular.center.repr⟩
  obtain ⟨he,_,hn⟩ := hz h₀
  have hu := he.upper
  have hr := he.repr
  rw [natDegree_C_mul (inv_ne_zero hn)] at hu
  rw [coeff_C_mul] at hr
  exact ⟨by simpa using hu,(mul_eq_zero.mp hr).resolve_left (inv_ne_zero hn)⟩

theorem first_coeff : ∀ᶠ z in 𝓝 f.α, (f.A z).natDegree ≤ f.n ∧ (f.A z).coeff f.n=1 := by
  filter_upwards [f.regular.monic] with z hz
  exact ⟨hz.1.le,by rw [←hz.1,hz.2.coeff_natDegree]⟩

theorem top_bounds {A : ℂ → ℂ[X]} {U : ℂ[X]} {t : ℂ} (hd : PolySlope A f.α U)
    (h : ∀ᶠ z in 𝓝 f.α, (A z).natDegree ≤ f.n ∧ (A z).coeff f.n=t)
    (ht : ‖t‖ ≤ 1)
    (h₀ : ∀ j : Fin f.n, ‖(A f.α).coeff j.val‖ ≤ Real.exp f.scale)
    (h₁ : ∀ j : Fin f.n, ‖deriv (fun z => (A z).coeff j.val) f.α‖ ≤ Real.exp f.scale)
    (j : ℕ) : ‖(A f.α).coeff j‖ ≤ Real.exp f.scale ∧ ‖U.coeff j‖ ≤ Real.exp f.scale := by
  rcases lt_trichotomy j f.n with hj|rfl|hj
  · rw [←(hd.coeff j).deriv]
    exact ⟨h₀ ⟨j,hj⟩,h₁ ⟨j,hj⟩⟩
  · have he : U.coeff f.n=0 := (hd.coeff _).unique
      ((hasDerivAt_const _ t).congr_of_eventuallyEq (h.mono fun _ hz => hz.2))
    rw [h.self_of_nhds.2,he,norm_zero]
    exact ⟨ht.trans (Real.one_le_exp_iff.mpr ((Nat.cast_nonneg _).trans f.le)),(Real.exp_pos _).le⟩
  rw [coeff_eq_zero_of_natDegree_lt (h.self_of_nhds.1.trans_lt hj),
    coeff_eq_zero_of_natDegree_lt ((hd.bound (h.mono fun _ hz => hz.1)).trans_lt hj),norm_zero]
  exact ⟨(Real.exp_pos _).le,(Real.exp_pos _).le⟩

def centre : Centre where
  n := f.n
  m := f.m
  d := f.d
  scale := f.scale
  hm := f.hm
  hn := f.hn
  hd := f.hd
  pos := f.pos
  lt := f.lt
  le := f.le
  A := f.A
  B := f.B
  R := f.R
  P := f.P
  T := f.T
  U := f.U
  V := f.V
  regular := f.regular
  monic := (monic_degree _).1
  first := f.base.first_eq
  second := f.base.second_eq
  du := f.du
  dv := f.dv
  ha j := (f.top_bounds f.du f.first_coeff (by simp) f.values.a f.values.du j).1
  hb j := (f.top_bounds f.dv f.second_coeff (by simp) f.values.b f.values.dv j).1
  hu j := (f.top_bounds f.du f.first_coeff (by simp) f.values.a f.values.du j).2
  hv j := (f.top_bounds f.dv f.second_coeff (by simp) f.values.b f.values.dv j).2

end Frame
end XXZ.Step65.Orbits.Nodes

end

/-! Combine the bounded preimage with the chosen complement.
The normal derivative is already in coefficient coordinates. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step65.Orbits.Nodes.Frame
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
  Step65.Det Annulus
variable (f : Frame)

theorem scale_one : Scale scale := fun x => Centre.scale_one x.centre
theorem n_size : LinearSize scale n := ⟨1,by norm_num,fun x => by simpa using x.le⟩
theorem m_size : LinearSize scale m := n_size.of_le hn
theorem one : Controlled scale (fun _ => 1) := scale_one.const 1 (by norm_num)
theorem two : Controlled scale (fun _ => 2) := scale_one.const 2 (by norm_num)
theorem count : Controlled scale (fun x => 2*(x.n:ℝ)) := two.mul n_size.cast
theorem exp_scale : Controlled scale (fun x => Real.exp x.scale) :=
  ⟨1,by norm_num,fun _ => ⟨(Real.exp_pos _).le,by simp⟩⟩

def gain := Real.exp (Centre.uniform_preimage.choose*f.scale)
def tangent := Real.exp (Centre.uniform_tangent.choose*f.scale)
def normalPrice := ((2*f.n:ℝ)*f.gain)*(2*f.n+1:ℝ)

theorem gain_control : Controlled scale gain :=
  ⟨_,Centre.uniform_preimage.choose_spec.1,fun _ => ⟨(Real.exp_pos _).le,le_rfl⟩⟩
theorem tangent_control : Controlled scale tangent :=
  ⟨_,Centre.uniform_tangent.choose_spec.1,fun _ => ⟨(Real.exp_pos _).le,le_rfl⟩⟩
theorem normal_control : Controlled scale normalPrice :=
  (count.mul gain_control).mul (count.add one scale_one)

def CMap := Jac.partialMap (atChart f.w f.d) (f.α,f.u)
def DMap := Jac.partialMap (baseRaw f.w f.d) (f.α,f.x)

theorem normal_lower (v : Param f.n f.m f.k 0) :
    ‖v.2.2‖ ≤ f.normalPrice * ‖f.CMap (multiply 0 v)‖ := by
  have hi := normal_size f.base f.lift f.hm f.hn f.hd v
  obtain ⟨U,V,hU,hV,he,h₁,h₂⟩ := Centre.uniform_preimage.choose_spec.2
    f.centre _ _ (left_degree f.w v.2.2) (right_degree f.w v.2.2)
  have hg : 0 ≤ f.gain := gain_control.nonneg f
  have ht := f.project.2 _ U V hU hV he
  apply ht.trans
  have h₀ := low_norm (n:=f.n) (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    (fun j => h₁ j.val) (fun j => h₂ j.val)
  apply (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (2*f.n:ℝ))).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hg)
    (by positivity : 0 ≤ (2*f.n:ℝ))).trans
  exact le_of_eq (by rw [normalPrice,←mul_assoc (2*f.n:ℝ),←mul_assoc];rfl)

end XXZ.Step65.Orbits.Nodes.Frame
