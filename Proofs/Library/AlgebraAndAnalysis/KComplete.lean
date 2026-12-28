import XXZ.Paper93BKValues
import XXZ.Paper93BKCount

/-! Theorem 3.1 (i) and (ii), statements at the homogeneous special point.
The equality of sets below only uses the polynomial equations on the
right. It includes no analytic or genericity test on their solutions.
Joint holomorphic dependence and the Laurent term are separate questions. -/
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

def equationValues (n m d : ℕ) (hm : 2 ≤ m) (hd : d.Coprime m) :
    Set (ℂ[X] × ℂ[X]) :=
  {z | ∃ (k : ℕ) (hk : k*m ≤ n) (x : Limit.Point n),
    let s : Shape := ⟨n,m,k,d,hm,hd,hk⟩
    s.Φ x=0 ∧ ∃ v : polynomialFibre k (s.F x),
      z = limitPair m d (s.R x) v.val.1 v.val.2}

variable {O : Mat n} {H : ℂ → FcMat n}

theorem values_equal (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (h₀ : 0 < d) (h₁ : d < m)
    (h : Homogeneous n m d O H A B τ)
    (hr : CT.Realized A τ m d R f P) (ha : CT.Attached A B m d R f P) :
    Set.range (fun i => (A i (angle d m),B i (angle d m))) = equationValues n m d hm hd := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨k,w,p,t,hp,hl,_,he,hf,hP⟩ := ha i
    have hdeg : (R i).natDegree=n-k*m := he ▸ (Chart.monic_degree p.1).2
    obtain ⟨b,_,hh⟩ := all_lengths hm hd h₀ h₁
    obtain ⟨s,hs,hm',hd',hk',x,hx,hs',hf',_⟩ := (hh hn h ha i k hp.bound hdeg).2
    let y : Shape := ⟨n,m,k,d,hm,hd,hp.bound⟩
    have hy : s=y := by
      cases s
      simp only at hs hm' hd' hk'
      unfold y
      congr
    subst s
    let v : polynomialFibre k (y.F x) :=
      ⟨(first p.2.1,second ordinary p.2.1),auxiliary_first _,auxiliary_second _,
       (auxiliary_centre _).symm.trans (hf.symm.trans hf'.symm)⟩
    refine ⟨k,hp.bound,x,hx,v,?_⟩
    let u : polynomialFibre k (f i) :=
      ⟨(first p.2.1,second ordinary p.2.1),auxiliary_first _,auxiliary_second _,
       (auxiliary_centre _).symm.trans hf.symm⟩
    have hv := line_values ha hm i u hP
    rw [←hs'] at hv
    exact hv
  · rintro ⟨k,hk,x,hx,v,rfl⟩
    let s : Shape := ⟨n,m,k,d,hm,hd,hk⟩
    exact (all_members s hn h₀ h₁ h hr ha x hx v).exists

def GroupProperties (s : Shape) (x : Limit.Point s.n) : Prop :=
  NoOrbit (orbitLambda s.m s.d) (s.R x) ∧
  Function.Bijective (s.dΦ x) ∧
  (s.F x).IsMonicOfDegree (2*s.k) ∧
  (s.F x).eval 0 ≠ 0 ∧
  (∀ z, (s.F x).IsRoot z → (derivative (s.F x)).eval z ≠ 0) ∧
  RegularFibre s.k (s.F x) ∧
  Nonempty (Fin (s.k.centralBinom) ≃ polynomialFibre s.k (s.F x)) ∧
  ∀ u : polynomialFibre s.k (s.F x), IsCoprime u.val.1 u.val.2

theorem group_properties (s : Shape) (hn : 1 ≤ s.n) (h₀ : 0 < s.d) (h₁ : s.d < s.m)
    (x : Limit.Point s.n) (hx : s.Φ x=0) : GroupProperties s x := by
  obtain ⟨b,_,hb⟩ := fixed_angle s.hm s.hd h₀ h₁
  obtain ⟨hg,hf,hball,hz,_⟩ := hb b le_rfl s rfl rfl hn x hx
  obtain ⟨O,H,A,B,τ,h⟩ := homogeneous_all s.n s.hm s.hd
  obtain ⟨R,f,P,hr,ha⟩ := CT.homogeneous_attached h hn s.hm s.hd
  obtain ⟨i,hi⟩ := residual_of_solution s h ha x hx
  have hnO := (hr.1 i).2.1
  rw [hi] at hnO
  have hreg : RegularFibre s.k (s.F x) := by
    simpa only [sub_zero] using hball 0 (by
      rw [degree_zero,← Nat.cast_two (R:=WithBot ℕ),← Nat.cast_mul]
      exact WithBot.bot_lt_coe _) (by simp [Annulus.euclidean,exp_pos])
  obtain ⟨e⟩ := hreg.1
  refine ⟨hnO,hg.choose_spec.2.2.2.1,hf,(group_lines s hn h₀ h₁ h hr ha x hx).1,
    ?_,hreg,⟨e.trans (fibreEquiv hf)⟩,?_⟩
  · intro z he
    exact norm_pos_iff.mp ((exp_pos _).trans_le (hz z he).2)
  intro u
  obtain ⟨v,rfl⟩ := (fibreEquiv hf).surjective u
  exact (hreg.2 v).2

theorem homogeneous_values (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (h₀ : 0 < d) (h₁ : d < m) :
    ∃ (O : Mat n) (H : ℂ → FcMat n) (A B : Word n → ℂ → ℂ[X])
      (τ : Word n → ℂ → ℂ → ℂ),
      Homogeneous n m d O H A B τ ∧
      Function.Injective (fun i => A i (angle d m)) ∧
      Set.range (fun i => (A i (angle d m),B i (angle d m))) = equationValues n m d hm hd := by
  obtain ⟨O,H,A,B,τ,h⟩ := homogeneous_all n hm hd
  obtain ⟨R,f,P,hr,ha⟩ := CT.homogeneous_attached h hn hm hd
  exact ⟨O,H,A,B,τ,h,first_separates hr hm,values_equal hn hm hd h₀ h₁ h hr ha⟩

end XXZ.Paper93B.Centre
