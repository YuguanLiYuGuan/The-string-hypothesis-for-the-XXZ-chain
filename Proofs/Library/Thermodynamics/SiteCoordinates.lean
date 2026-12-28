import XXZ.PhaseFourSiteHomogeneous

/-! Recover the actual coordinates for any given saturated branch. -/
noncomputable section
open Polynomial Matrix Complex Filter
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart Fixed.Comparison

variable {n m d : ℕ} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

theorem Recovered.related {α : ℂ} {f : Line n → ℂ} {a : Word n → ℂ → ℂ}
    (h : Recovered H α f a) (i : Word n) (ha : AnalyticAt ℂ (a i) α) :
    Related α (column H i) f (a i) := by
  obtain ⟨M,hm,he⟩ := h.continuation
  refine ⟨ha.meromorphicAt,M,hm.1,hm.2,?_⟩
  filter_upwards [he,h.action.filter_mono nhdsWithin_le_nhds] with z hz hc
  rw [hz]
  funext j
  have e := congrArg (fun D : Sq n ℂ => D j i) hc
  rw [mul_diagonal] at e
  exact e.trans (mul_comm _ _)

theorem Homogeneous.coordinates (h : Homogeneous n m d U H A B τ)
    (hm : 2 ≤ m) (hd : d.Coprime m) (i : Word n) :
    ∃ w : ℂ → Index n → ℂ, Coordinates (angle d m) (column H i) w ∧
      ∀ᶠ z in 𝓝[≠] angle d m, A i z = Q n (w z) ∧ B i z = C (δ m z) * FcWronskian.T n (w z) := by
  have hv := (h.frame.line i).nonzero
  obtain ⟨w,hw⟩ := (h.frame.line i).coefficients
  have hδ : Meromorphic (δ m) := by
    intro z
    exact (show AnalyticAt ℂ (fun t => (sinh (m*t))) z by fun_prop).meromorphicAt.div
      (analyticAt_sinh.meromorphicAt)
  have ha (j : Fin n) : ∀ᶠ z in 𝓝[≠] angle d m, (A i z).coeff j.val = w z (.inl j) :=
    ((h.first j).related i ((h.solution i).first.coeff _)).eq (hw (.inl j)) hv (fun _ => rfl)
  have hb (j : Fin n) : ∀ᶠ z in 𝓝[≠] angle d m, (B i z).coeff j.val = δ m z * w z (.inr j) :=
    ((h.second j).related i ((h.solution i).second.coeff _)).eq
      ((Related.scalar _ _ hδ).mul (hw (.inr j))) hv (fun _ => rfl)
  refine ⟨w,hw,?_⟩
  filter_upwards [eventually_all.mpr ha,eventually_all.mpr hb,
    (h.solution i).equation,Jac.delta_event hm hd] with z h1 h2 he hz
  constructor
  · ext k
    rcases lt_trichotomy k n with hk|rfl|hk
    · exact (h1 ⟨k,hk⟩).trans (input_low _ 1 (w z ∘ Sum.inl) ⟨k,hk⟩).symm
    · rw [Q,input_top,←he.degree]
      exact he.monic.coeff_natDegree
    rw [Q,input_high _ _ _ k hk,coeff_eq_zero_of_natDegree_lt (he.degree.trans_lt hk)]
  ext k
  rw [coeff_C_mul]
  by_cases hk : k < n
  · exact (h2 ⟨k,hk⟩).trans (congrArg (δ m z * ·) (input_low _ 0 (w z ∘ Sum.inr) ⟨k,hk⟩).symm)
  have he' : (C (δ m z)⁻¹ * B i z).coeff k = 0 := by
    rcases eq_or_lt_of_le (le_of_not_gt hk) with hne|hne
    · rw [←hne]; exact he.repr
    exact coeff_eq_zero_of_natDegree_lt (he.upper.trans_lt (by simpa using hne))
  rw [coeff_C_mul] at he'
  rw [(degree_lt_iff_coeff_zero _ _).mp (T_degree_lt _ _) k (le_of_not_gt hk),mul_zero]
  exact (mul_eq_zero.mp he').resolve_left (inv_ne_zero hz.2)

end XXZ.Step61.Site

