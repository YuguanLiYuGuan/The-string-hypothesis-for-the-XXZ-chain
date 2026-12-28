import XXZ.Paper93BJGroup
import XXZ.Paper93BJTarget
import XXZ.Paper93BJPExhaust

/-! Identify the given solution of the polynomial equations by its residual
polynomial. In particular the bound does not depend on which actual line
inside the group is used to recover the coefficient vector. -/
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

theorem GroupAt.identify (s : Shape) (x : Limit.Point s.n) {F : ℂ[X]} {K : ℝ}
    (hg : GroupAt s.n s.m s.d s.k (s.R x) F K) (hx : s.Φ x=0) :
    s.F x=F ∧ HR.groupEstimates s x K := by
  obtain ⟨t,h₁,h₂,h₃,h₄,ht⟩ := hg
  have he : t=s := by
    cases s
    cases t
    simp only at h₁ h₂ h₃ h₄
    subst_vars
    rfl
  subst t
  obtain ⟨z,_,_,hf,he,hu⟩ := ht
  have := hu x hx rfl
  subst z
  exact ⟨hf,he⟩

theorem all_lengths (hm : 2 ≤ m) (hd : d.Coprime m) (h₀ : 0 < d) (h₁ : d < m) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {n : ℕ} {O : Mat n} {H : ℂ → FcMat n}
      {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ},
    1 ≤ n → Homogeneous n m d O H A B τ →
    ∀ {R f P : Word n → ℂ[X]}, CT.Attached A B m d R f P →
    ∀ (i : Word n) (k : ℕ), k*m ≤ n → (R i).natDegree=n-k*m →
      (f i).IsMonicOfDegree (2*k) ∧
      GroupAt n m d k (R i) (f i) (exp (c*n*log (2*n))) := by
  obtain ⟨a,ha,hL⟩ := long_estimates hm hd h₀ h₁
  obtain ⟨b,hb,hS⟩ := HR.short_estimates hm hd h₀ h₁
  refine ⟨a+b,by positivity,?_⟩
  intro n O H A B τ hn h R f P ht i k hk hr
  obtain ⟨l,w,p,t,hp,hl,_,he,hf,_⟩ := ht i
  have hdeg : (R i).natDegree=n-l*m := he ▸ (Chart.monic_degree p.1).2
  have hel : l=k := by
    have hh := hp.bound
    exact Nat.eq_of_mul_eq_mul_right (show 0 < m by omega) (by omega)
  subst l
  rw [he,hf]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ log (2*(n:ℝ)) := log_nonneg (by linarith)
  refine ⟨CT.output_degree ⟨k,p.2.1⟩,?_⟩
  rcases le_or_gt m n with hm'|hs
  · refine (hL hm' h i hp).mono ?_
    gcongr
    linarith
  obtain ⟨y,hy,hr',hf',hg⟩ := hS hn hs hk (w:=w) (x:=t (angle d m)) hl.solved.self_of_nhds
  let s : Shape := ⟨n,m,k,d,hm,hd,hk⟩
  have hu := group_at s y hy hg
  have he₁ := congrArg (fun z : Param n m k 0 => z.1) hl.initial
  have he₂ := congrArg (fun z : Param n m k 0 => z.2.1) hl.initial
  change (t (angle d m)).1 = p.1 at he₁
  change (t (angle d m)).2.1 = p.2.1 at he₂
  have hr'' : s.R y=Chart.monic p.1 :=
    hr'.trans (congrArg Chart.monic he₁)
  have hf'' : s.F y=centerPolynomial p.2.1 :=
    hf'.trans (congrArg centerPolynomial he₂)
  rw [hr'',hf''] at hu
  refine hu.mono ?_
  gcongr
  linarith

end XXZ.Paper93B.Centre
