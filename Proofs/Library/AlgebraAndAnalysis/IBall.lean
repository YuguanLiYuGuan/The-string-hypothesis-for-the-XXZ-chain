import XXZ.Paper93BIContinuation
/-! A common positive Euclidean radius for a fixed chain.
The exponent uniform in n in Proposition 3.7 is not asserted here. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1300000

open Step65.Orbits.Annulus

def FibreBall (k : ℕ) (F : ℂ[X]) (r : ℝ) : Prop :=
  ∀ u : ℂ[X], u.degree < 2*k → euclidean u < r → RegularFibre k (F-u)

theorem FibreBall.coprime {F : ℂ[X]} {r : ℝ}
    (h : FibreBall k F r) (hf : F.IsMonicOfDegree (2*k)) : GoodBall k F r := by
  intro u hu hr v
  have hg : (F-u).IsMonicOfDegree (2*k) := by
    by_cases he : u = 0
    · simpa [he] using hf
    exact hf.sub ((natDegree_lt_iff_degree_lt he).mpr hu)
  obtain ⟨w,rfl⟩ := (fibreEquiv hg).surjective v
  exact ((h u hu hr).2 w).2

theorem regular_ball {F : ℂ[X]} (h : RegularFibre k F) (hf : F.IsMonicOfDegree (2*k)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), FibreBall k F r := by
  obtain ⟨s,hs,ht⟩ := neighbourhood h
  filter_upwards [(eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds] with r hr
  intro u hu hu'
  have hg : (F-u).IsMonicOfDegree (2*k) := by
    by_cases he : u = 0
    · simpa [he] using hf
    exact hf.sub ((natDegree_lt_iff_degree_lt he).mpr hu)
  apply ht _ hg
  apply (dist_pi_lt_iff hs).mpr
  intro i
  have hi : eqIndex i < 2*k := (finSumFinEquiv i).isLt.trans_le (by omega)
  simp only [coefficients,Limit.segment,hi,↓reduceDIte,Dimension.low,dist_eq_norm,
    coeff_sub,sub_sub_cancel_left,norm_neg]
  exact (coeff_euclidean _ _).trans_lt (hu'.trans hr)

theorem simultaneous_ball (ha : CT.Attached A B m d R f P) (hm : 2 ≤ m)
    (hd : d.Coprime m) (a : CT.AuxiliaryGroups n (Set.range R) (Word n) f P) :
    ∃ r : ℝ, 0 < r ∧ ∀ g, FibreBall (a.k g) (a.output g) r ∧
      GoodBall (a.k g) (a.output g) r := by
  classical
  have h (g) : RegularFibre (a.k g) (a.output g) :=
    ⟨⟨a.fibre g⟩,fun u => ⟨group_regular ha hm hd a g u,
      group_coprime ha (by omega) a g (fibreEquiv (a.monic g) u)⟩⟩
  have hu := eventually_all.mpr (fun g => regular_ball (h g) (a.monic g))
  obtain ⟨r,hr,he⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and hu).exists
  exact ⟨r,hr,fun g => ⟨he g,(he g).coprime (a.monic g)⟩⟩

theorem actual_ball (n m d : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ (O : Mat n) (H : ℂ → FcMat n) (A B : Word n → ℂ → ℂ[X])
      (τ : Word n → ℂ → ℂ → ℂ) (R f P : Word n → ℂ[X]),
      Homogeneous n m d O H A B τ ∧ CT.Realized A τ m d R f P ∧ CT.Attached A B m d R f P ∧
      ∃ r : ℝ, 0 < r ∧ ∀ i : Word n, ∃ k : ℕ, k ≤ n ∧ (f i).IsMonicOfDegree (2*k) ∧
        FibreBall k (f i) r ∧ GoodBall k (f i) r := by
  obtain ⟨O,H,A,B,τ,h⟩ := homogeneous_all n hm hd
  obtain ⟨R,f,P,hr,ha⟩ := CT.homogeneous_attached h hn hm hd
  obtain ⟨a,_⟩ := hr.2.2
  obtain ⟨r,hpos,hb⟩ := simultaneous_ball ha hm hd a
  refine ⟨O,H,A,B,τ,R,f,P,h,hr,ha,r,hpos,fun i => ?_⟩
  obtain ⟨⟨g,w⟩,rfl⟩ := a.index.surjective i
  rw [a.target g w]
  exact ⟨a.k g,a.bound g,a.monic g,hb g⟩

end XXZ.Paper93B.Centre
