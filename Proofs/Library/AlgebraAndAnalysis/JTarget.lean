import XXZ.Paper93BJReal
import XXZ.Paper93BJLFibre
import XXZ.Paper93BJDRadius

/-! Proposition 3.7. The exponent precedes the chain length, the
homogeneous data and the choice of a group. -/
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

open Real Finset
variable {O : Mat n} {H : ℂ → FcMat n}

theorem uniform_ball (hm : 2 ≤ m) (hd : d.Coprime m) (h₀ : 0 < d) (h₁ : d < m) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {n : ℕ} {O : Mat n} {H : ℂ → FcMat n}
      {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ},
    1 ≤ n → Homogeneous n m d O H A B τ →
    ∀ {R f P : Word n → ℂ[X]}, CT.Realized A τ m d R f P → CT.Attached A B m d R f P →
    ∀ (i : Word n) {k : ℕ}, (f i).IsMonicOfDegree (2*k) →
      FibreBall k (f i) (exp (-(c*n*log (2*n)))) := by
  obtain ⟨a,ha,hu⟩ := JC.actual_coprime m hm
  obtain ⟨b,hb,hb'⟩ := inv_at_actual hm hd h₀ h₁
  obtain ⟨c,hc,h⟩ := auxiliary_radius ha hb
  refine ⟨c,hc,?_⟩
  intro n O H A B τ hn hh R f P hr ht i k hf
  have hi := hb' hn hh hr ht i (k:=k)
  have hi' := hu hn hd h₀ h₁ hh hr ht i (k:=k)
  obtain ⟨g,_⟩ := hr.2.2
  obtain ⟨⟨l,w⟩,rfl⟩ := g.index.surjective i
  have he : k = g.k l := by
    have he := hf.natDegree_eq
    rw [g.target l w,(g.monic l).natDegree_eq] at he
    omega
  subst k
  obtain ⟨r,hr',hs,hs',hc'⟩ := h n (g.k l) hn (g.bound l)
  have ho : 1 ≤ exp (b*n*log (2*n)) := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact one_le_exp_iff.mpr (mul_nonneg (by positivity) (log_nonneg (by linarith)))
  have ht' : ∀ x : auxiliaryFibre (g.k l) (f (g.index ⟨l,w⟩)),
      Function.Bijective (fderiv ℂ (auxiliaryMap (g.k l)) x.val) := by
    rw [g.target l w]
    exact group_regular ht hm hd g l
  have he' : Nonempty (Fin (g.k l).centralBinom ≃ auxiliaryFibre (g.k l) (f (g.index ⟨l,w⟩))) := by
    rw [g.target l w]
    exact ⟨g.fibre l⟩
  have hb'' := quantitative_fibre_ball hf he' hr' ho hs' ht'
    (fun x => hi x.val (fibre_equation hf x))
    (fun x y hy => hi' x.val (fibre_equation hf x) y (hy.trans hs))
  intro u hu' hdist
  rw [neg_mul,neg_mul] at hc'
  exact hb'' u hu' (hdist.trans_le hc')

def RootEstimates (n k : ℕ) (F : ℂ[X]) (b : ℝ) :=
  ∃ hf : F.IsMonicOfDegree (2*k),
    FibreBall k F (exp (-(b*n*log (2*n)))) ∧
    (∀ z, F.IsRoot z → ‖z‖ ≤ (2*(n:ℝ))^b ∧
      exp (-(b*n*log (2*n))) ≤ ‖(derivative F).eval z‖) ∧
    ∀ i : Fin (2*k), (∑ j ∈ univ.erase i, |log ‖CT.rootList hf i-CT.rootList hf j‖|) ≤
      b*n*log (2*n)

theorem root_estimates (hm : 2 ≤ m) (hd : d.Coprime m) (h₀ : 0 < d) (h₁ : d < m) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ {n : ℕ} {O : Mat n} {H : ℂ → FcMat n}
      {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ},
    1 ≤ n → Homogeneous n m d O H A B τ →
    ∀ {R f P : Word n → ℂ[X]}, CT.Realized A τ m d R f P → CT.Attached A B m d R f P →
    ∀ (i : Word n) {k : ℕ}, (f i).IsMonicOfDegree (2*k) → ∀ t : ℝ, b ≤ t →
      RootEstimates n k (f i) t := by
  obtain ⟨a,ha,hh⟩ := uniform_ball hm hd h₀ h₁
  obtain ⟨c,hc⟩ := data_bounds m hm
  refine ⟨a+5*((c:ℝ)+1),by positivity,?_⟩
  intro n O H A B τ hn h R f P hr ht i k hf t ht'
  have hb := hh hn h hr ht i hf
  obtain ⟨l,hl,hf',_,hz,hg⟩ := hc hn hd h hr ht i
  have he : l = k := by have h := hf'.natDegree_eq.symm.trans hf.natDegree_eq;omega
  subst l
  obtain ⟨hs,hdist⟩ := hg a (hb.coprime hf)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl' : 0 ≤ log (2*(n:ℝ)) := log_nonneg (by linarith)
  have hmono (x y : ℝ) (hxy : x ≤ y) : x*n*log (2*n) ≤ y*n*log (2*n) := by gcongr
  refine ⟨hf,?_,?_,fun i => (hdist i).trans (hmono _ _ ht')⟩
  · exact fun u hu hv => hb u hu (hv.trans_le (exp_le_exp.mpr
      (neg_le_neg (hmono _ _ (by linarith)))))
  intro z hroot
  refine ⟨(hz z hroot).1.trans ?_, le_trans ?_ (hs z hroot)⟩
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  exact exp_le_exp.mpr (neg_le_neg (hmono _ _ (by linarith)))

end XXZ.Paper93B.Centre
