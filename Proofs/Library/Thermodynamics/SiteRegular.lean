import XXZ.PhaseFourSiteRecovery

/-! Step 61 resolve §§2,4. The compactness theorem is valid for a
varying source without a genericity restriction. Apply it at the
homogeneous source and exclude poles on each analytic eigenline. -/
noncomputable section
open Polynomial Complex Filter Finset
open scoped Topology Classical
namespace XXZ.Step61.Site
open Step33 Step37 FcWronskian Step60.Fusion Orbit Chart

variable {n d m : ℕ} {α : ℂ} {v : ℂ → Word n → ℂ}
  {w : ℂ → Index n → ℂ} {P : ℂ → ℂ[X]} {u : ℕ → ℂ}

def extend (P : ℂ → ℂ[X]) (α : ℂ) (B : ℂ[X]) (z : ℂ) :=
  if z = α then B else P z

theorem extend_analytic (hu : Tendsto u atTop (𝓝[≠] α))
    {B : ℂ[X]} (ht : Converges (P ∘ u) B)
    (hp : ∀ j, MeromorphicAt (fun z => (P z).coeff j) α)
    (hb : ∃ N, ∀ z, (P z).natDegree ≤ N) : Family (extend P α B) α := by
  obtain ⟨N,hN⟩ := hb
  refine ⟨⟨max N B.natDegree,fun z => ?_⟩,?_⟩
  · unfold extend
    split
    · exact le_max_right _ _
    exact (hN z).trans (le_max_left _ _)
  intro j
  have h0 : 0 ≤ meromorphicOrderAt (fun z => (P z).coeff j) α := by
    by_contra! h
    apply not_tendsto_atTop_of_tendsto_nhds (ht.2 j).norm
    rw [tendsto_norm_atTop_iff_cobounded]
    exact (tendsto_cobounded_of_meromorphicOrderAt_neg h).comp hu
  obtain ⟨g,hg,eg⟩ := (hp j).meromorphicOrderAt_nonneg_iff.mp h0
  have hv := hg.continuousAt.tendsto.comp (hu.mono_right nhdsWithin_le_nhds)
  have he : g α = B.coeff j := tendsto_nhds_unique hv ((ht.2 j).congr' (hu.eventually eg))
  apply hg.congr
  filter_upwards [eventually_nhdsWithin_iff.mp eg] with z hz
  by_cases h : z = α
  · simp [extend,h,he]
  simp only [extend,ite_eq_right h]
  exact (hz h).symm

theorem input_meromorphic {N : ℕ} (c : ℂ) {x : ℂ → Fin N → ℂ}
    (hx : ∀ i, MeromorphicAt (fun z => x z i) α) (j : ℕ) :
    MeromorphicAt (fun z => (input N c (x z)).coeff j) α := by
  rcases lt_trichotomy j N with h|h|h
  · have e (z : ℂ) : (input N c (x z)).coeff j = x z ⟨j,h⟩ := input_low N c (x z) ⟨j,h⟩
    simp only [e]
    exact hx _
  · subst j; simp only [input_top]; exact MeromorphicAt.const _ _
  simp only [fun z => input_high N c (x z) j h]
  exact MeromorphicAt.const _ _

/-- Simultaneous realization on a single line through the centre.
The second analytic family is δT, including at its removable singularity. -/
structure RegularPair (n m d : ℕ) (A B : ℂ → ℂ[X]) : Prop where
  first : Family A (angle d m)
  second : Family B (angle d m)
  monic : ∀ᶠ z in 𝓝 (angle d m), (A z).IsMonicOfDegree n
  center : AtAngle n m d 0 1 (X^(2*n)) (A (angle d m)) (B (angle d m))
  equation : ∀ᶠ z in 𝓝[≠] angle d m,
    Equation n m 0 z 1 (X^(2*n)) (A z) (C (δ m z)⁻¹ * B z)

theorem Coordinates.regular (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : Eigenline n (angle d m) v) (hw : Coordinates (angle d m) v w) :
    ∃ A B : ℂ → ℂ[X], RegularPair n m d A B ∧
      ∀ᶠ z in 𝓝[≠] angle d m, A z = Q n (w z) ∧ B z = C (δ m z) * FcWronskian.T n (w z) := by
  let α := angle d m
  let q (z : ℂ) := Q n (w z)
  let t (z : ℂ) := FcWronskian.T n (w z)
  let b (z : ℂ) := C (δ m z) * t z
  have he : ∀ᶠ z in 𝓝[≠] α, Equation n m 0 z 1 (X^(2*n)) (q z) (t z) ∧ δ m z ≠ 0 := by
    filter_upwards [hw.site_eq h,Jac.delta_event hm hd] with z hz hr
    exact ⟨of_site hr.1 _ hz _,hr.2⟩
  obtain ⟨s,hs⟩ := exists_seq_tendsto (𝓝[≠] α)
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hs.eventually he)
  let e (i : ℕ) := s (i+a)
  have hu : Tendsto e atTop (𝓝[≠] α) := hs.comp (tendsto_add_atTop_nat a)
  obtain ⟨φ,c,P,R,hφ,_,hp,hr,hc⟩ :=
    at_angle hm hd (hu.mono_right nhdsWithin_le_nhds)
      (Eventually.of_forall fun i => (ha (i+a) (Nat.le_add_left _ _)).2)
      (Converges.const _) (fun i => (ha (i+a) (Nat.le_add_left _ _)).1)
  have hs' : c = 1 := hc.scalar rfl
  subst c
  have hv := hu.comp hφ.tendsto_atTop
  have ha' : Family (extend q α P) α := by
    apply extend_analytic hv hp
    · exact input_meromorphic (x:=fun z => w z ∘ Sum.inl) _ (fun i => (hw (.inl i)).1)
    exact ⟨n,fun z => (Q_leading n (w z)).2.le⟩
  have hb' : Family (extend b α R) α := by
    apply extend_analytic (P:=b) hv hr
    · intro j
      simp only [b,coeff_C_mul]
      have hn : sinh α ≠ 0 := by
        simpa [α] using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
      exact (Family.delta analyticAt_id hn m).meromorphicAt.mul
        (input_meromorphic (x:=fun z => w z ∘ Sum.inr) 0 (fun i => (hw (.inr i)).1) j)
    exact ⟨n,fun z => (natDegree_C_mul_le _ _).trans
      (natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => input_high n 0 _ i hi))⟩
  refine ⟨extend q α P,extend b α R,⟨ha',hb',.of_forall ?_,?_,?_⟩,?_⟩
  · intro z
    unfold extend
    split
    · exact ⟨hc.degree,hc.monic⟩
    exact ⟨(Q_leading n (w z)).2,(Q_leading n (w z)).1⟩
  · simpa [extend,α] using hc
  · filter_upwards [self_mem_nhdsWithin,he] with z hz hez
    change z ≠ α at hz
    simp only [extend,ite_eq_right hz,b,←mul_assoc,←map_mul,inv_mul_cancel₀ hez.2,map_one,one_mul]
    exact hez.1
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ α at hz
  simp only [extend,ite_eq_right hz,q,b,t,and_self]

end XXZ.Step61.Site


