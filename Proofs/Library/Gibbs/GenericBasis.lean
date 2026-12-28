import AnnalsGibbs.GenericRoots
import AnnalsGibbs.GenericSpin
import AnnalsGibbs.QWeights

/-! Lemma 2.1. For every M-subset construct the local root branch
and a normalized creation product. The algebraic Bethe ansatz is used
only on a single regular solution with nonzero vector. The generic
point is then chosen inside the continuation domain. -/
noncomputable section
open Filter Matrix
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic

variable {X J : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [Fintype J] {L M : ℕ}
  {E : X → Equation J} {H : X → ℂ → Matrix (Sector L M) (Sector L M) ℂ}
  {U : Set X} {x y : X}

abbrev Params (X : Type) (s : Sector L M) := X × (s.val → ℂ)

def OnShell (E : X → Equation J) (H : X → ℂ → Matrix (Sector L M) (Sector L M) ℂ)
    (s : Sector L M) (F : System X s.val) (C : Params X s → s.val → Op L) (x : X) : Prop :=
  ∀ᶠ p in 𝓝 (x,(0 : s.val → ℂ)), Complex.sinh (F.η p.1) ≠ 0 → Allowed F p →
    vector s (C p) ≠ 0 → ∃ (τ : ℂ → ℂ) (q : J → ℂ),
      (∀ u, H p.1 u *ᵥ vector s (C p) = τ u • vector s (C p)) ∧
      q ≠ 0 ∧ ((E p.1).withEigenvalue τ).TQ ((E p.1).eval q)

structure Data (E : X → Equation J) (H : X → ℂ → Matrix (Sector L M) (Sector L M) ℂ)
    (x : X) where
  η : X → ℂ
  analytic : AnalyticAt ℂ η x
  varies : ∃ᶠ t in 𝓝 x, Complex.sinh (η t) ≠ 0
  F : ∀ s : Sector L M, System X s.val
  same : ∀ s, (F s).η = η
  regular : ∀ s, Regular (F s) x
  C : ∀ s : Sector L M, Params X s → s.val → Op L
  continuous : ∀ s, ContinuousAt (C s) (x,0)
  lowering : ∀ s i, ∃ a : ℂ, a ≠ 0 ∧ C s (x,0) i = a • lower i.val
  action : ∀ s, OnShell E H s (F s) (C s) x

theorem Data.basis (d : Data E H x) :
    ∀ᶠ t in 𝓝 x, Complex.sinh (d.η t) ≠ 0 → BetheBasis (E t) (H t) := by
  classical
  choose z hz ha he using fun s => (d.regular s).branch
  let B := fun (s : Sector L M) (t : X) => d.C s (t,z s t)
  have ht (s) : Tendsto (fun t => (t,z s t)) (𝓝 x) (𝓝 (x,0)) := by
    simpa only [hz s,id_eq] using (continuousAt_id.prodMk (ha s).continuousAt).tendsto
  have hc (s) : ContinuousAt (B s) x := (d.continuous s).comp_of_eq
    (continuousAt_id.prodMk (ha s).continuousAt) (by simp [hz s])
  have hi := vectors_independent B hc (by simpa only [B,hz] using d.lowering)
  have ho := eventually_all.mpr fun s => (ht s).eventually (d.action s)
  filter_upwards [hi,ho,eventually_all.mpr he] with t hit hot het hn
  refine ⟨basisOfPiSpaceOfLinearIndependent hit,fun s => ?_⟩
  rw [coe_basisOfPiSpaceOfLinearIndependent]
  have hn' : Complex.sinh ((d.F s).η t) ≠ 0 := by rw [d.same]; exact hn
  exact hot s hn' ((het s).2 hn') (hit.ne_zero s)

theorem Data.open_basis (d : Data E H x) (hx : U ∈ 𝓝 x) :
    ∃ t ∈ U, ∀ᶠ z in 𝓝 t, BetheBasis (E z) (H z) := by
  have hc : ∀ᶠ t in 𝓝 x, ContinuousAt (fun z => Complex.sinh (d.η z)) t :=
    (Complex.analyticAt_sinh.comp d.analytic).eventually_analyticAt.mono
      fun _ h => h.continuousAt
  obtain ⟨t,hn,hu,hc',hb⟩ := (d.varies.and_eventually
    ((eventually_mem_set.mpr hx).and (hc.and d.basis.eventually_nhds))).exists
  exact ⟨t,hu,(hc'.eventually_ne hn).mp hb⟩

variable [DecidableEq J]

theorem real_TQ_of_creation (d : Data E H x) (hU : IsPreconnected U) (hx : U ∈ 𝓝 x)
    (hy : y ∈ U) (hf : ∀ t ∈ U, AnalyticFactors (K := ℂ) E t)
    (ha : ∀ t ∈ U, ∀ u m n, AnalyticAt ℂ (fun z => H z u m n) t)
    {τ : ℂ → ℂ} {v : Sector L M → ℂ} (hne : v ≠ 0) (hv : ∀ u, H y u *ᵥ v = τ u • v)
    {b : ℂ} (hw : ScalarData (E y) b)
    (hadj : ∀ u, (H y (conj u - (E y).η))ᴴ = b • H y u) :
    ∃ q, ((E y).withEigenvalue τ).RealSolution q := by
  obtain ⟨t,ht,h⟩ := d.open_basis hx
  exact real_TQ_adjoint hU ht hy hf ha h hne hv hw hadj

theorem analytic_TQ_of_creation [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    (d : Data E H x) (hU : IsPreconnected U) (hx : U ∈ 𝓝 x)
    (hf : ∀ t ∈ U, AnalyticFactors (K := ℂ) E t)
    (ha : ∀ t ∈ U, ∀ u m n, AnalyticAt ℂ (fun z => H z u m n) t)
    {s : ℝ} {p : ℝ → X} {f : ℝ → ℂ → ℂ}
    (hl : ∀ᶠ t in 𝓝 s, p t ∈ U ∧ ∃ v ≠ 0, ∀ u, H (p t) u *ᵥ v = f t u • v)
    (hp : AnalyticAt ℝ p s)
    (hev : ∀ᶠ t in 𝓝 s, ∀ u, AnalyticAt ℝ (fun z => f z u) t)
    (hw : ∀ᶠ t in 𝓝 s, ∃ b, ScalarData (E (p t)) b ∧
      ∀ u, (H (p t) (conj u - (E (p t)).η))ᴴ = b • H (p t) u) :
    ∃ (j : J) (q : ℝ → J → ℂ), ∀ᶠ t in 𝓝 s,
      AnalyticAt ℝ q t ∧ q t j = 1 ∧ ((E (p t)).withEigenvalue (f t)).RealSolution (q t) := by
  obtain ⟨t,ht,h⟩ := d.open_basis hx
  exact analytic_TQ_adjoint hU ht hf ha h hl hp hev hw

#print axioms Data.basis
#print axioms Data.open_basis
#print axioms real_TQ_of_creation
#print axioms analytic_TQ_of_creation
end XXZ.AnnalsGibbs.Q.Generic
