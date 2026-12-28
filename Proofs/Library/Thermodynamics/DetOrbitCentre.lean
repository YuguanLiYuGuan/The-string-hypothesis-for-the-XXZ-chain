import XXZ.PhaseFourDetOrbitCosts
import XXZ.PhaseFourDetOrbitMignotte

/-! The data required from an actual centre. No coefficient bound
on any of the factors or on the Bézout solutions is imposed here. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step65.Det

structure Centre where
  n : ℕ
  m : ℕ
  d : ℕ
  scale : ℝ
  hm : 2 ≤ m
  hn : m ≤ n
  hd : d.Coprime m
  pos : 0 < d
  lt : d < m
  le : (n:ℝ) ≤ scale
  A : ℂ → ℂ[X]
  B : ℂ → ℂ[X]
  R : ℂ[X]
  P : ℂ[X]
  T : ℂ[X]
  U : ℂ[X]
  V : ℂ[X]
  regular : RegularPair n m d A B
  monic : R.Monic
  first : A (angle d m) = R*P.comp (orbitLambda m d)
  second : B (angle d m) = R*T.comp (orbitLambda m d)
  du : PolySlope A (angle d m) U
  dv : PolySlope B (angle d m) V
  ha : ∀ j, ‖(A (angle d m)).coeff j‖ ≤ Real.exp scale
  hb : ∀ j, ‖(B (angle d m)).coeff j‖ ≤ Real.exp scale
  hu : ∀ j, ‖U.coeff j‖ ≤ Real.exp scale
  hv : ∀ j, ‖V.coeff j‖ ≤ Real.exp scale

namespace Centre

variable (x : Centre)

def α := angle x.d x.m
def a := x.A x.α
def b₀ := x.B x.α
def p := x.P.comp (orbitLambda x.m x.d)
def q := x.T.comp (orbitLambda x.m x.d)
def M := x.R.natDegree
def c := x.p.natDegree
def N := extent x.n x.R
def D := source x.m x.d x.P x.T x.U x.V
def H := Classical.choose (applied x.hm x.hd x.hn x.regular x.monic x.first x.second x.du x.dv)
def delta := deriv (δ x.m) x.α
def price := estimateCost x.n x.m x.d x.R x.P x.H x.D

theorem positive : 0 < x.n := lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0<2) x.hm) x.hn
theorem regular_angle : sinh x.α ≠ 0 := by
  have hm := x.hm
  simpa [α] using angle_regular (by omega : 0 < x.m) x.hd 1 (by omega) hm

theorem reduced : Reduced x.n x.R x.p x.q :=
  reduced_center x.regular x.hm x.hd x.first x.second

theorem monic_p : x.p.Monic := by
  have h := x.regular.center.monic.leadingCoeff
  rw [x.first,leadingCoeff_mul,x.monic.leadingCoeff,one_mul] at h
  exact h

theorem size : x.M+x.c = x.n := (Nat.add_comm _ _).trans x.reduced.size
theorem size_N : x.N = x.n+x.c := by
  have := x.size
  unfold N extent
  change x.n+(x.n-x.M)=_
  omega

theorem total : x.M+x.N = 2*x.n := by have := x.size;rw [x.size_N];omega
theorem c_le : x.c ≤ x.n := by have := x.size;omega
theorem M_le : x.M ≤ x.n := by have := x.size;omega
theorem M_le_N : x.M ≤ x.N := x.M_le.trans (by rw [x.size_N];omega)
theorem quota : x.c = x.P.natDegree*x.m := by
  have := x.hm
  rw [c,p,natDegree_comp,(disc (by omega : 0 < x.m) x.d).degree]

theorem du_degree : x.U.natDegree ≤ x.n :=
  x.du.bound (x.regular.monic.mono fun _ hz => hz.1.le)

theorem dv_degree : x.V.natDegree ≤ x.n := by
  apply x.dv.bound
  filter_upwards [eventually_nhdsWithin_iff.mp
    (x.regular.equation.and (Jac.delta_event x.hm x.hd))] with z hz
  by_cases h₀ : z = angle x.d x.m
  · rw [h₀]; simpa using x.regular.center.upper
  obtain ⟨he,_,hn⟩ := hz h₀
  have hh := he.upper
  rw [natDegree_C_mul (inv_ne_zero hn)] at hh
  simpa using hh

theorem source_degree : x.D.natDegree ≤ x.N :=
  center_degrees x.hm x.hd x.regular x.first x.second x.du x.dv rfl x.total

theorem eq : C x.delta * X^(x.M+x.N) =
    Step61.Limit.prodForm (cosh x.α) x.M x.R*x.H + W x.α x.D x.R := by
  rw [x.total]
  exact (Classical.choose_spec (applied x.hm x.hd x.hn x.regular x.monic x.first x.second
    x.du x.dv)).1

theorem H_degree : x.H.natDegree ≤ x.N-x.M :=
  quotient_degree x.hm x.hd x.monic rfl x.source_degree x.eq

theorem estimate (G : ℂ[X]) (hg : G.degree < x.N) :
    ∃ F : ℂ[X], F.degree < ↑(2*x.P.natDegree) ∧
      euclidean (G-F.comp (orbitLambda x.m x.d)*x.R) ≤ x.price * euclidean (W x.α G x.R) :=
  (Classical.choose_spec (applied x.hm x.hd x.hn x.regular x.monic x.first x.second
    x.du x.dv)).2 G hg

theorem scale_one : Scale scale := by
  intro y
  exact le_trans (by exact_mod_cast (show 1 ≤ y.n from y.positive) : (1:ℝ) ≤ y.n) y.le

theorem n_size : LinearSize scale n := ⟨1,by norm_num,fun y => by simpa using y.le⟩
theorem m_size : LinearSize scale m := n_size.of_le hn
theorem M_size : LinearSize scale M := n_size.of_le M_le
theorem c_size : LinearSize scale c := n_size.of_le c_le
theorem N_size : LinearSize scale N := (n_size.add c_size).of_le fun y => y.size_N.le
theorem P_size : LinearSize scale (fun y => 2*y.P.natDegree) := by
  apply (c_size.add c_size).of_le
  intro y
  have h := y.hm
  have ht := Nat.le_mul_of_pos_right y.P.natDegree (show 0 < y.m by omega)
  rw [y.quota]
  omega

end Centre
end XXZ.Step65.Orbits.Annulus

end

/-! Step 65 orbit §2 and Step 63 resonance §2. Sum the given
coefficient bounds and estimate the factors by Mignotte. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus.Centre
open Step60.Fusion Step61.Orbit Step61.Chart Step61.Site
variable {F : Centre → ℂ[X]}

theorem one : Controlled scale (fun _ => 1) := scale_one.const 1 (by norm_num)

theorem input (hd : ∀ x, (F x).natDegree ≤ x.n)
    (h : ∀ x j, ‖(F x).coeff j‖ ≤ Real.exp x.scale) :
    Controlled scale (fun x => coeffSum (F x)) := by
  have he : Controlled scale (fun x => Real.exp x.scale) :=
    ⟨1,by norm_num,fun x => ⟨(Real.exp_pos _).le,by simp⟩⟩
  apply ((n_size.cast.add one scale_one).mul he).of_bound (fun x => coeffSum_nonneg _)
  intro x
  change (F x).sum (fun _ z => ‖z‖) ≤ _
  rw [sum_over_range' _ (by simp) (x.n+1) (Nat.lt_succ_of_le (hd x))]
  apply le_trans (b:=∑ _ ∈ range (x.n+1), Real.exp x.scale)
  · exact sum_le_sum fun j _ => h x j
  simp

theorem a_control : Controlled scale (fun x => coeffSum x.a) :=
  input (F:=a) (fun x => x.regular.center.degree.le) (fun x => x.ha)
theorem b_control : Controlled scale (fun x => coeffSum x.b₀) :=
  input (F:=b₀) (fun x => by simpa [b₀,α] using x.regular.center.upper) (fun x => x.hb)
theorem u_control : Controlled scale (fun x => coeffSum x.U) :=
  input du_degree hu
theorem v_control : Controlled scale (fun x => coeffSum x.V) :=
  input dv_degree hv

theorem R_control : Controlled scale (fun x => coeffSum x.R) :=
  ((M_size.power 2 (by norm_num)).mul a_control).of_bound
    (fun _ => coeffSum_nonneg _) (fun x => monic_part x.regular.center.monic x.monic x.first)

theorem p_control : Controlled scale (fun x => coeffSum x.p) := by
  apply ((c_size.power 2 (by norm_num)).mul a_control).of_bound (fun _ => coeffSum_nonneg _)
  intro x
  have h := mignotte x.monic x.p
  rwa [mul_comm x.p x.R,←show x.a=x.R*x.p from x.first] at h

theorem q_size : LinearSize scale (fun x => x.q.natDegree) :=
  c_size.of_le fun x => x.reduced.bp

theorem q_control : Controlled scale (fun x => coeffSum x.q) := by
  apply ((q_size.power 2 (by norm_num)).mul b_control).of_bound (fun _ => coeffSum_nonneg _)
  intro x
  have h := mignotte x.monic x.q
  rwa [mul_comm x.q x.R,←show x.b₀=x.R*x.q from x.second] at h

theorem D_control : Controlled scale (fun x => coeffSum x.D) := by
  have ht := (p_control.mul v_control).add (q_control.mul u_control) scale_one
  apply ((N_size.cast.add one scale_one).mul ht).of_bound (fun _ => coeffSum_nonneg _)
  intro x
  have hv := x.dv_degree
  have hu := x.du_degree
  have hn := x.size_N
  have hq : x.q.natDegree ≤ x.c := x.reduced.bp
  apply products (P:=x.p) (Q:=x.V) (R:=x.q) (S:=x.U) (n:=x.N)
  · change x.c+_ ≤ _
    omega
  omega

theorem sinh_inv_control : Controlled scale (fun x => ‖sinh x.α‖⁻¹) :=
  m_size.cast.of_bound (fun _ => by positivity) (fun x => inv_sinh_angle x.hd x.pos x.lt)

theorem delta_control : Controlled scale (fun x => ‖x.delta‖) :=
  (m_size.cast.mul sinh_inv_control).of_bound (fun _ => norm_nonneg _)
    (fun x => (delta_norm x.hm x.hd).le)

theorem delta_inv_control : Controlled scale (fun x => ‖x.delta‖⁻¹) := by
  apply one.of_bound (fun _ => by positivity)
  intro x
  rw [delta,α,delta_norm x.hm x.hd,mul_inv_rev,inv_inv]
  apply (mul_le_of_le_one_left (by positivity) (imaginary_hyp (angle_re x.d x.m)).1).trans
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ x.m from le_trans (by decide : 1≤2) x.hm))

end XXZ.Step65.Orbits.Annulus.Centre

end

/-! Step 65 orbit §2 (4). The constants in the weighted
inequality are controlled by exp(C s), where s ≥ n controls
the four input polynomials A,B,U,V. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus.Centre
open Step60.Fusion
variable {L E : Centre → ℕ} {F G : Centre → ℂ[X]} {A B : Centre → ℝ}

def circlePrice (x : Centre) (l e : ℕ) (u v : ℝ) :=
  (l+e+1:ℝ)*(24*(u*11^l)*(v*11^e)/‖sinh x.α‖)

theorem circle_control (hl : LinearSize scale L) (he : LinearSize scale E)
    (ha : Controlled scale A) (hb : Controlled scale B) :
    Controlled scale (fun x => circlePrice x (L x) (E x) (A x) (B x)) := by
  have ht := (hl.cast.add he.cast scale_one).add one scale_one
  have hu := (scale_one.const 24 (by norm_num)).mul (ha.mul (hl.power 11 (by norm_num)))
  have hv := hb.mul (he.power 11 (by norm_num))
  simp only [circlePrice,div_eq_mul_inv]
  exact ht.mul ((hu.mul hv).mul sinh_inv_control)

theorem W_control (hl : LinearSize scale L) (he : LinearSize scale E)
    (hf : ∀ x, (F x).natDegree ≤ L x) (hg : ∀ x, (G x).natDegree ≤ E x)
    (ha : Controlled scale (fun x => coeffSum (F x)))
    (hb : Controlled scale (fun x => coeffSum (G x))) :
    Controlled scale (fun x => coeffSum (W x.α (F x) (G x))) :=
  (circle_control hl he ha hb).of_bound (fun _ => coeffSum_nonneg _)
    (fun x => W_bound (angle_re _ _) x.regular_angle (hf x) (hg x))

theorem source_control : Controlled scale (fun x => sourceBound x.m x.d x.D) := by
  have h := circle_control N_size m_size D_control one
  apply (m_size.cast.mul h).of_bound (fun _ => sum_nonneg (fun _ _ => coeffSum_nonneg _))
  intro x
  let t := circlePrice x x.N x.m (coeffSum x.D) 1
  apply le_trans (b:=∑ _ : Fin x.m, t)
  · refine sum_le_sum fun i _ => ?_
    have ht := W_bound (angle_re _ _) x.regular_angle x.source_degree
      ((natDegree_X_pow_le i.val).trans i.isLt.le)
    rw [show coeffSum (X^i.val) = 1 by simp [coeffSum]] at ht
    exact ht
  simp [t]

theorem H_control : Controlled scale (fun x => coeffSum x.H) := by
  have ht := W_control N_size M_size source_degree (fun x => le_refl x.R.natDegree)
    D_control R_control
  have hh : LinearSize scale (fun x => x.H.natDegree) :=
    N_size.of_le fun x => x.H_degree.trans (Nat.sub_le _ _)
  have h := ((M_size.add N_size).cast.add one scale_one).mul (delta_control.add ht scale_one)
  apply ((hh.power 2 (by norm_num)).mul h).of_bound (fun _ => coeffSum_nonneg _)
  intro x
  have hd : (W x.α x.D x.R).natDegree ≤ x.M+x.N := by
    apply (W_le x.regular_angle _ _).trans
    rw [add_comm x.M]
    exact Nat.add_le_add x.source_degree le_rfl
  exact factor_bound (Step61.Limit.prod_degree x.α x.monic rfl).1 x.eq hd

theorem price_control : Controlled scale price := by
  have hs := separation_control scale_one m_size M_size N_size R_control H_control
    source_control delta_inv_control
  have ht : LinearSize scale (fun x => x.N-1) := N_size.of_le fun _ => Nat.sub_le _ _
  exact distance_control scale_one m_size M_size ht P_size R_control (hs.pow 2)

theorem uniform_distance :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Centre) (G : ℂ[X]), G.degree < x.N →
      ∃ F : ℂ[X], F.degree < ↑(2*x.P.natDegree) ∧
        euclidean (G-F.comp (orbitLambda x.m x.d)*x.R) ≤
          Real.exp (C*x.scale) * euclidean (W x.α G x.R) := by
  obtain ⟨C,hC,h⟩ := price_control
  refine ⟨C,hC,fun x G hg => ?_⟩
  obtain ⟨F,hf,he⟩ := x.estimate G hg
  exact ⟨F,hf,he.trans (mul_le_mul_of_nonneg_right (h x).2 (Real.sqrt_nonneg _))⟩

end XXZ.Step65.Orbits.Annulus.Centre
