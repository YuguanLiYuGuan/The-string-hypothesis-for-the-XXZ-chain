import XXZ.Paper93BJAt
import XXZ.Paper93BJWCount
import XXZ.Paper93BIOrigin

/-! The two directions of specialization at homogeneous sites. Quantify over
every zero of the group equation, with no regularity or lift as input. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1600000

open Step65.Orbits Step65.Orbits.Nodes Step65.Orbits.Rational

open Real

theorem residual_of_solution (s : Shape) {O : Mat s.n} {H : ℂ → FcMat s.n}
    {A B : Word s.n → ℂ → ℂ[X]} {τ : Word s.n → ℂ → ℂ → ℂ}
    {R f P : Word s.n → ℂ[X]} (h : Homogeneous s.n s.m s.d O H A B τ)
    (ha : CT.Attached A B s.m s.d R f P) (x : Limit.Point s.n) (hx : s.Φ x=0) :
    ∃ i, R i=s.R x := by
  obtain ⟨y,hy,_⟩ := Specialize.count_near (n:=s.n) s.hm s.hd
    (f:=fun _ => True) (Eventually.of_forall fun _ => trivial)
  exact all_residual_of_count s.hm s.hd s.hk h ha hy
    (Walk.rows_pos s.hm hy.rows s.k s.hk) x hx

def Estimates (m d : ℕ) (b : ℝ) : Prop :=
  ∀ s : Shape, s.m=m → s.d=d → 1 ≤ s.n → ∀ x : Limit.Point s.n, s.Φ x=0 →
    HR.groupEstimates s x (exp (b*s.n*log (2*s.n))) ∧ RootEstimates s.n s.k (s.F x) b

theorem fixed_angle (hm : 2 ≤ m) (hd : d.Coprime m) (h₀ : 0 < d) (h₁ : d < m) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ b : ℝ, c ≤ b → Estimates m d b := by
  obtain ⟨a,ha,hh⟩ := all_lengths hm hd h₀ h₁
  obtain ⟨c,hc,ht⟩ := root_estimates hm hd h₀ h₁
  refine ⟨a+c,by positivity,?_⟩
  intro b hb s hsm hsd hn x hx
  subst m d
  obtain ⟨O,H,A,B,τ,h⟩ := homogeneous_all s.n s.hm s.hd
  obtain ⟨R,f,P,hr,ha'⟩ := CT.homogeneous_attached h hn s.hm s.hd
  obtain ⟨i,hi⟩ := residual_of_solution s h ha' x hx
  obtain ⟨hf,hg⟩ := hh hn h ha' i s.k s.hk ((congrArg natDegree hi).trans (s.R_degree x))
  rw [hi] at hg
  have hn' : (1:ℝ) ≤ s.n := by exact_mod_cast hn
  have hlog : 0 ≤ log (2*(s.n:ℝ)) := log_nonneg (by linarith)
  have hle : exp (a*s.n*log (2*s.n)) ≤ exp (b*s.n*log (2*s.n)) := by
    gcongr
    linarith
  obtain ⟨he,hu⟩ := GroupAt.identify s x (hg.mono hle) hx
  refine ⟨hu,?_⟩
  rw [he]
  exact ht hn h hr ha' i hf b (by linarith)

/-- Uniform even in the reduced numerator. The only input is the denominator. -/
theorem proposition_3_7 (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 0 < d → d < m → d.Coprime m → Estimates m d C := by
  let I := {i : Fin m // 0 < i.val ∧ i.val.Coprime m}
  have h (i : I) := fixed_angle hm i.property.2 i.property.1 i.val.isLt
  choose c hc hh using h
  refine ⟨∑ i : I, c i,Finset.sum_nonneg (fun i _ => hc i),?_⟩
  intro d h₀ h₁ hd
  let i : I := ⟨⟨d,h₁⟩,h₀,hd⟩
  exact hh i _ (Finset.single_le_sum (f:=c) (fun j _ => hc j) (Finset.mem_univ i))

/-- Conversely the members of every abstract homogeneous group are
represented in the actual spectrum, with the specified first polynomial. -/
theorem group_lines (s : Shape) (hn : 1 ≤ s.n) (h₀ : 0 < s.d) (h₁ : s.d < s.m)
    {O : Mat s.n} {H : ℂ → FcMat s.n}
    {A B : Word s.n → ℂ → ℂ[X]} {τ : Word s.n → ℂ → ℂ → ℂ}
    {R f P : Word s.n → ℂ[X]} (h : Homogeneous s.n s.m s.d O H A B τ)
    (hr : CT.Realized A τ s.m s.d R f P) (ha : CT.Attached A B s.m s.d R f P)
    (x : Limit.Point s.n) (hx : s.Φ x=0) :
    (s.F x).eval 0 ≠ 0 ∧ ∀ v : Values s.k 0, centerPolynomial v=s.F x →
      ∃ j, R j=s.R x ∧ f j=s.F x ∧ P j=first v := by
  obtain ⟨i,hi⟩ := residual_of_solution s h ha x hx
  obtain ⟨a,_,hh⟩ := all_lengths s.hm s.hd h₀ h₁
  have hg := (hh hn h ha i s.k s.hk ((congrArg natDegree hi).trans (s.R_degree x))).2
  rw [hi] at hg
  rw [(GroupAt.identify s x hg hx).1]
  refine ⟨actual_origin ha s.hm s.hd i,?_⟩
  intro v hv
  obtain ⟨j,hj,hf,hp⟩ := JC.realized_line hr i v hv
  exact ⟨j,hj.trans hi,hf,hp⟩

end XXZ.Paper93B.Centre
