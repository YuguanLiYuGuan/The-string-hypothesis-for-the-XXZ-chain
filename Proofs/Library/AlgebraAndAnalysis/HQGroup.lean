import XXZ.Paper93BHQOrbit
import XXZ.Paper93BCTActual

/-! Proposition 3.7, the size of the roots at a fixed rational angle.
Use the same f, R, P as the partition by transfer characters. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Paper93B.HQ
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Site Step61.Chart
  Step61.Auxiliary Step61.Orbit Step65.Orbits.Annulus

variable {n m d k : ℕ} {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

def qRadius (n : ℕ) := (16*(4*Real.exp 4))*(n:ℝ)^2
def groupRadius (m n : ℕ) :=
  (4*(2*(n:ℝ))*(headRadius m + (2+4*qRadius n)) + 1)^m

theorem group_power (m : ℕ) : ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n →
    groupRadius m n ≤ (2*(n:ℝ))^c := by
  let K := headRadius m + (2+4*(16*(4*Real.exp 4)))
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (8*K+1) (by norm_num : (1:ℝ)<2)
  refine ⟨(a+3)*m,fun n hn => ?_⟩
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 := one_le_pow₀ hn' (n:=2)
  have h3 := one_le_pow₀ hn' (n:=3)
  have hk : headRadius m + (2+4*qRadius n) ≤ K*(n:ℝ)^2 := by
    have le := mul_le_mul_of_nonneg_left h2 (show 0 ≤ headRadius m + 2 by
      linarith [head_one m])
    unfold K qRadius
    linarith
  rw [groupRadius,pow_mul,pow_add]
  have hh : 0 ≤ headRadius m := by linarith [head_one m]
  have hq : 0 ≤ qRadius n := by unfold qRadius; positivity
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 4*(2*(n:ℝ))*(K*(n:ℝ)^2) + (n:ℝ)^3 := by gcongr
    _ = (8*K+1)*(n:ℝ)^3 := by ring
    _ ≤ (2:ℝ)^a*(n:ℝ)^3 := mul_le_mul_of_nonneg_right ha.le (by positivity)
    _ ≤ (2*(n:ℝ))^a*(2*(n:ℝ))^3 := by gcongr <;> linarith

theorem residual_root (hn : 1 ≤ n) (h : Homogeneous n m d O H A B τ)
    (i : Word n) {R P : ℂ[X]} (he : A i (angle d m) = R * P.comp (orbitLambda m d))
    {z : ℂ} (hz : R.IsRoot z) : ‖z‖ ≤ qRadius n := by
  apply homogeneous_root hn h i
  rw [IsRoot,he,eval_mul,show R.eval z = 0 from hz,zero_mul]

theorem product_root (hn : 1 ≤ n) (h : Homogeneous n m d O H A B τ)
    (i : Word n) {R P : ℂ[X]} (he : A i (angle d m) = R * P.comp (orbitLambda m d))
    {z : ℂ} (hz : (Limit.prodForm (cosh (angle d m)) R.natDegree R).IsRoot z) :
    ‖z‖ ≤ 2+4*qRadius n :=
  Step65.Orbits.Rational.prod_root (angle_re d m) (fun _ => residual_root hn h i he) hz

theorem centre_root (hn : 1 ≤ n) (hm : 0 < m) (h : Homogeneous n m d O H A B τ)
    (i : Word n) {R P : ℂ[X]} (he : A i (angle d m) = R * P.comp (orbitLambda m d))
    {z : ℂ} (hz : P.IsRoot z) : ‖z‖ ≤ (qRadius n + 1)^m := by
  have hh := disc hm d
  obtain ⟨u,hu⟩ := IsAlgClosed.eval_surjective (hh.degree.trans_ne hm.ne') z
  change (orbitLambda m d).eval u = z at hu
  have hx : (A i (angle d m)).IsRoot u := by
    rw [IsRoot,he,eval_mul,eval_comp,hu,show P.eval z = 0 from hz,mul_zero]
  rw [←hu]
  exact (hh.upper u).trans (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (homogeneous_root hn h i hx) _) _)

theorem base_trace (hm : 2 ≤ m) (hd : d.Coprime m) (h : Homogeneous n m d O H A B τ)
    (i : Word n) {w : Normal n m k 0} {x : Param n m k 0}
    (hx : Base d (A i (angle d m)) (B i (angle d m)) w x) :
    TraceAt m d (X^(2*n)) (Chart.monic x.1) (centerPolynomial x.2.1) := by
  have ht := (h.solution i).center.trace (R:=Chart.monic x.1)
    (B:=Auxiliary.first x.2.1) (V:=companion d x) hm hd hx.first_eq hx.second_eq
  have he : rhs d (Auxiliary.scalar x.2.1) (Auxiliary.first x.2.1) (companion d x) =
      centerPolynomial x.2.1 := by
    rw [companion_eq (by omega : 0 < m) (Nat.zero_le k)]
    exact restore_center _ _ _ _ _
  rw [scalar_one x.2.1 rfl] at he
  rwa [he] at ht

theorem base_root (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : Homogeneous n m d O H A B τ) (i : Word n)
    {w : Normal n m k 0} {x : Param n m k 0}
    (hx : Base d (A i (angle d m)) (B i (angle d m)) w x)
    {z : ℂ} (hz : (centerPolynomial x.2.1).IsRoot z) :
    ‖z‖ ≤ groupRadius m n := by
  have hf := coord_top (x:=x.2.1) (by omega : k-0 ≤ k+0)
  have hq : A i (angle d m) =
      Chart.monic x.1 * (Auxiliary.first x.2.1).comp (orbitLambda m d) := hx.first_eq
  refine orbit_root (k:=k) hn hm hd (monic_degree _).1 ?_
    (B:=qRadius n) (by unfold qRadius; positivity) (fun _ => residual_root hn h i hq)
    (base_trace hm hd h i hx) hf.1 (hf.2.trans (by omega)) hz
  rw [(monic_degree _).2,Nat.sub_add_cancel hx.bound]

theorem group_root (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : Homogeneous n m d O H A B τ)
    {R f P : Word n → ℂ[X]} (ha : CT.Attached A B m d R f P) (i : Word n)
    {z : ℂ} (hz : (f i).IsRoot z) : ‖z‖ ≤ groupRadius m n := by
  obtain ⟨k,w,x,a,hx,_,_,_,he,_⟩ := ha i
  rw [he] at hz
  exact base_root hn hm hd h i hx hz

theorem homogeneous_group (m : ℕ) (hm : 2 ≤ m) :
    ∃ c : ℕ, ∀ {n d : ℕ}, 1 ≤ n → d.Coprime m →
      ∀ {O : Mat n} {H : ℂ → FcMat n} {A B : Word n → ℂ → ℂ[X]}
        {τ : Word n → ℂ → ℂ → ℂ}, Homogeneous n m d O H A B τ →
      ∃ R f P, CT.Realized A τ m d R f P ∧ CT.Attached A B m d R f P ∧
        ∀ i : Word n, ∀ z, (f i).IsRoot z → ‖z‖ ≤ (2*(n:ℝ))^c := by
  obtain ⟨c,hc⟩ := group_power m
  refine ⟨c,?_⟩
  intro n d hn hd O H A B τ h
  obtain ⟨R,f,P,hr,ha⟩ := CT.homogeneous_attached h hn hm hd
  exact ⟨R,f,P,hr,ha,fun i _ hz => (group_root hn hm hd h ha i hz).trans (hc n hn)⟩

end XXZ.Paper93B.HQ
