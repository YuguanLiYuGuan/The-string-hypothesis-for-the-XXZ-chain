import XXZ.Paper93BJPrice
import XXZ.Paper93BJCCoprime

/-! Quantify over the actual branch and the given base before choosing a
projected complement. The complement changes, the base point does not. -/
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
variable {O : Mat n} {H : ℂ → FcMat n}

theorem use_frame (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    (h₀ : 0 < d) (h₁ : d < m) {S : ℝ} (hS : (n:ℝ) ≤ S)
    (h : Homogeneous n m d O H A B τ) (i : Word n)
    (hv : NodeValues n m d (exp S) (A i) (B i))
    (hvar : NodeVariation n m d (exp S) (A i) (B i))
    {w : Normal n m k 0} {p : Param n m k 0}
    (hx : Base d (A i (angle d m)) (B i (angle d m)) w p)
    (G : ∀ n m k : ℕ, Param n m k 0 → Prop)
    (hg : ∀ a : Frame, a.d=d → a.m=m → a.scale=S → a.bounded → G a.n a.m a.k a.x) :
    G n m k p := by
  obtain ⟨v,b,j,hat⟩ := Step65.Det.at_node h hm hd
  obtain ⟨w',hx',hp⟩ := Nodes.projected hm hd hx
  obtain ⟨a,hl⟩ := hx'.rescaled (h.solution i) hm hd
  let z : Frame :=
    ⟨n,m,d,k,S,hm,hn,hd,h₀,h₁,hS,A i,B i,v i,w',p,a,h.solution i,hx',hp,hl,
      hv,hvar,hat.polynomials.mono fun _ hz => hz i⟩
  refine hg z rfl rfl rfl ?_
  intro r hr
  have hh : (A i (angle d m)).IsRoot r := by
    change (z.A z.α).IsRoot r
    have he : z.A z.α=z.R * z.centre.p := z.centre.first
    rw [he,Polynomial.IsRoot,Polynomial.eval_mul,show z.R.eval r=0 from hr,zero_mul]
  exact (Node.Fine.root hm hn hd h i (h.solution i).center.monic
    (h.solution i).center.degree hh).le

theorem inv_at_actual (hm : 2 ≤ m) (hd : d.Coprime m) (h₀ : 0 < d) (h₁ : d < m) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ {n : ℕ} {O : Mat n} {H : ℂ → FcMat n}
      {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ},
    1 ≤ n → Homogeneous n m d O H A B τ →
    ∀ {R f P : Word n → ℂ[X]}, CT.Realized A τ m d R f P → CT.Attached A B m d R f P →
    ∀ (i : Word n) {k : ℕ} (x : Values k 0), centerPolynomial x = f i →
    ∀ v, ‖v‖ ≤ exp (b*n*log (2*n)) * ‖fderiv ℂ (auxiliaryMap k) x v‖ := by
  obtain ⟨a,ha,hh⟩ := GB.actual_variations hm hd h₀ h₁
  obtain ⟨c,hc,hb⟩ := cost_control
  have ha₀ : 0 ≤ a := by linarith
  refine ⟨2*c*a,by positivity,?_⟩
  intro n O H A B τ hn h R f P hr ha' i k x hx
  obtain ⟨j,w,p,hp,rfl⟩ := JC.realized_base hr ha' i x hx
  by_cases hmn : m ≤ n
  · obtain ⟨hv,hu⟩ := hh hmn h j
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 1/2 ≤ log (2*n) := by
      refine le_trans ?_ (log_le_log (by norm_num : (0:ℝ) < 2) (by linarith))
      have ht := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
      norm_num at ht
      exact ht
    have he : exp (c*(a*n)) ≤ exp (2*c*a*n*log (2*n)) := by
      apply exp_le_exp.mpr
      convert mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*c*a*n by positivity) using 1
      ring
    refine use_frame hm hmn hd h₀ h₁
      (le_mul_of_one_le_left (by positivity) (show 1 ≤ a by linarith)) h j hv hu hp
      (fun _ _ l y => ∀ v, ‖v‖ ≤ exp (2*c*a*n*log (2*n)) *
        ‖fderiv ℂ (auxiliaryMap l) y.2.1 v‖) ?_
    intro z _ _ hS _ v
    have ht := (hb z).2
    rw [hS] at ht
    exact (frame_inverse z v).trans (mul_le_mul_of_nonneg_right (ht.trans he) (norm_nonneg _))
  have hk : k = 0 := by
    by_contra! h'
    exact hmn ((Nat.le_mul_of_pos_left m (by omega : 0 < k)).trans hp.bound)
  subst k
  intro v
  have hzero : v = 0 := by
    funext i
    have hi : eqIndex i < 2*0 := (baseIndex 0 i).isLt
    omega
  rw [hzero,map_zero,norm_zero,mul_zero]

end XXZ.Paper93B.Centre
