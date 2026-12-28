import XXZ.Paper93BJEncode
import XXZ.Paper93BJMGroup
import XXZ.Paper93BJOFinite

/-! The full coefficient system, on every group of the actual family.
The unique solution used below has exactly the prescribed R and f.
There is no choice of a generic representative. -/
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

open Real Annulus

def GroupAt (n m d k : ℕ) (R F : ℂ[X]) (K : ℝ) : Prop :=
  ∃ s : Shape, s.n=n ∧ s.m=m ∧ s.d=d ∧ s.k=k ∧
    ∃ x : Limit.Point s.n, s.Φ x=0 ∧ s.R x=R ∧ s.F x=F ∧ HR.groupEstimates s x K ∧
      ∀ y, s.Φ y=0 → s.R y=R → y=x

theorem group_at (s : Shape) (z : Limit.Point s.n) {K : ℝ}
    (hz : s.Φ z=0) (hg : HR.groupEstimates s z K) :
    GroupAt s.n s.m s.d s.k (s.R z) (s.F z) K := by
  refine ⟨s,rfl,rfl,rfl,rfl,z,hz,rfl,rfl,hg,?_⟩
  intro y hy hr
  exact (Specialize.unique_aux (n:=s.n) (m:=s.m) (k:=s.k) (d:=s.d)
    hg.choose_spec.2.2.2.1.1 hr.symm (hz.trans hy.symm)).symm

theorem GroupAt.mono {R F : ℂ[X]} {K K' : ℝ}
    (h : GroupAt n m d k R F K) (hle : K ≤ K') : GroupAt n m d k R F K' := by
  obtain ⟨s,rfl,rfl,rfl,rfl,x,hx,rfl,rfl,⟨U,hU,h₁,h₂⟩,_⟩ := h
  exact group_at s x hx ⟨U,hU,h₁.trans hle,h₂⟩

theorem frame_site (z : Frame) {U : ℂ[X]} (hu : U.degree < z.m)
    (he : Corrects z.m z.d U) :
    let x := encodeInput z.w z.d U z.u
    z.shape.Φ x=0 ∧ z.shape.R x=z.R ∧ z.shape.F x=centerPolynomial z.x.2.1 ∧
      z.shape.pr x=z.chosen := by
  let x := encodeInput z.w z.d U z.u
  have hc : output z.w z.d (angle z.d z.m,z.u) = baseOffset z.n := z.lift.solved.self_of_nhds
  obtain ⟨hx,hR,hF,_⟩ := HR.encoded_zero z.hm z.hd z.base.bound hc hu he
  have hr := congrArg Prod.fst z.lift.initial
  change z.u.1=z.x.1 at hr
  have hv := congrArg (fun p => p.2.1) z.lift.initial
  change z.u.2.1=z.x.2.1 at hv
  have hr' : z.shape.R x=z.R := hR.trans (congrArg Chart.monic hr)
  obtain ⟨y,hy,hy',_,hy''⟩ := z.site_exists
  have heq : y=x :=
    Specialize.unique_aux (n:=z.n) (m:=z.m) (k:=z.k) (d:=z.d)
      (HR.group_bijective z hy hy'').1 (hy'.trans hr'.symm) (hy.trans hx.symm)
  exact ⟨hx,hr',hF.trans (congrArg centerPolynomial hv),(congrArg z.shape.pr heq).symm.trans hy''⟩

theorem frame_estimates {L : ℝ} (hL : 0 ≤ L) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ z : Frame, z.bounded → ∀ {U : ℂ[X]}, U.degree < z.m →
      Corrects z.m z.d U → coeffSum U ≤ L →
      GroupAt z.n z.m z.d z.k z.R (centerPolynomial z.x.2.1) (exp (b*z.growth)) := by
  obtain ⟨cost,hcost,hh⟩ := HR.group_control (encCost L) (fullCost L)
    (enc_control hL) (full_control hL)
  obtain ⟨b,hb,hc⟩ := hcost
  refine ⟨b,hb,?_⟩
  intro z hz U hu he hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := frame_site z hu he
  have hb' := enc_ball z hz hu hs z.u (by simp)
  have ht := group_at z.shape _ h₁ (hh z hz _ h₁ h₄ hb' (full_inverse z hz hu he hs))
  rw [h₂,h₃] at ht
  exact ht.mono (hc z).2

variable {O : Mat n} {H : ℂ → FcMat n}

theorem long_estimates (hm : 2 ≤ m) (hd : d.Coprime m) (h₀ : 0 < d) (h₁ : d < m) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {n : ℕ} {O : Mat n} {H : ℂ → FcMat n}
      {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ},
    m ≤ n → Homogeneous n m d O H A B τ →
    ∀ (i : Word n) {k : ℕ} {w : Normal n m k 0} {x : Param n m k 0},
    Base d (A i (angle d m)) (B i (angle d m)) w x →
      GroupAt n m d k (Chart.monic x.1) (centerPolynomial x.2.1) (exp (c*n*log (2*n))) := by
  obtain ⟨U,hu,he⟩ := correction hm hd
  obtain ⟨a,ha,hh⟩ := GB.actual_variations hm hd h₀ h₁
  obtain ⟨b,hb,hc⟩ := frame_estimates (coeffSum_nonneg U)
  have ha₀ : 0 ≤ a := by linarith
  refine ⟨12+6*(b*a)+4*0,by positivity,?_⟩
  intro n O H A B τ hn h i k w x hx
  obtain ⟨hv,ht⟩ := hh hn h i
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlarge : GroupAt n m d k (Chart.monic x.1) (centerPolynomial x.2.1)
      (exp (b*(a*n*(1+log n)))) := by
    refine use_frame hm hn hd h₀ h₁
      (le_mul_of_one_le_left (by positivity) (show 1 ≤ a by linarith)) h i hv ht hx
      (fun l r q p => GroupAt l r d q (Chart.monic p.1) (centerPolynomial p.2.1)
        (exp (b*(a*n*(1+log l))))) ?_
    intro z hd' hm' hs hz
    have h' := hc z hz (U:=U) (by rwa [hm']) (by rwa [hm',hd']) le_rfl
    rw [Frame.growth,Frame.logScale,hs,hd'] at h'
    exact h'
  refine hlarge.mono ?_
  rw [show b*(a*n*(1+log n))=b*a*n*(1+log n) by ring]
  exact le_trans (le_mul_of_one_le_left (exp_pos _).le (show 1 ≤ 6*(n:ℝ) by linarith))
    (log_budget hn' (mul_nonneg hb ha₀) (le_refl 0)).1

end XXZ.Paper93B.Centre
