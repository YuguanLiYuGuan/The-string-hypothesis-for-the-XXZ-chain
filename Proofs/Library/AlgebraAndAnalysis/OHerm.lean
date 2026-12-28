import XXZ.Paper93BMReduce

/-! Section 3.1, regularity of Q and U in the ordered sites.
At a node the recovered T may have a pole. On the punctured imaginary
axis the factor δ is real, so the scaled matrices are Hermitian. Pass
to the limit only after taking the joint analytic extension.

We use tendsto_nhds_unique_of_frequently_eq and continuity of conjugate
transpose from leanprover-community/mathlib4 v4.36.0 (Apache-2.0). -/
noncomputable section
open Complex Filter Matrix
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Paper93B.Positive
open Step33 Step37 Step37.FcWronskian Step60.Fusion Step61.Site Step61.Orbit
open Step65.Det Step65.Station
variable {n m d : ℕ} {P : Formula n} {θ : FcSite n} {z : ℂ}
set_option maxHeartbeats 750000

/-- No size or reality condition on the ordered complex sites. -/
theorem joint (hr : UnscaledRead P) (hel : H.Defined P)
    (hm : 2 ≤ m) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    (j : Index n) (θ : FcSite n) :
    AnalyticAt ℂ (fun p : ℂ × FcSite n => H.extended P m p.2 j p.1) (angle d m,θ) := by
  rcases le_or_gt m n with hn|hn
  · exact HS.joint_scaled hr hel hm hn hd h0 h1 j θ
  exact Centre.extended_at_pivots hel (Centre.short_pivots hn hm hd) m j θ

theorem commutes_near (hr : UnscaledRead P) (hel : H.Defined P)
    (hm : 2 ≤ m) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m) :
    ∀ᶠ z in 𝓝 (angle d m), ∀ (θ : FcSite n) (j k : Index n),
      Commute (H.extended P m θ j z) (H.extended P m θ k z) := by
  rcases le_or_gt m n with hn|hn
  · exact H.commutes_near hr hel hm hn hd h0 h1
  filter_upwards [GA.local_pivots (Centre.short_pivots hn hm hd)] with z hz θ j k
  rw [H.on_regular (hel z hz θ),H.on_regular (hel z hz θ)]
  exact ((HR.recovered_commute (hel z hz θ) j k).smul_left _).smul_right _

theorem delta_real (hi : conj z = -z) (m : ℕ) : conj (δ m z) = δ m z := by
  rw [δ,map_div₀,← sinh_conj,← sinh_conj,map_mul,map_natCast,hi,mul_neg,
    sinh_neg,sinh_neg,neg_div_neg_eq]

theorem hermitian_regular (hr : UnscaledRead P) (hel : H.Defined P)
    (hp : Pivots n z) (hi : conj z = -z) (hθ : Step61.Site.Station.realSites θ)
    (m : ℕ) (j : Index n) : (H.extended P m θ j z).IsHermitian := by
  have he := hel z hp θ
  have hx := Step61.Site.Station.isHermitian hr he (pivot_all hp) hi hθ j
  rw [H.on_regular he,H.scaled,scaleMatrix,Matrix.IsHermitian,conjTranspose_smul,hx]
  have hd : star (δ m z) = δ m z := delta_real hi m
  cases j <;> simp only [Sum.elim_inl,Sum.elim_inr,star_one,hd]

theorem hermitian (hr : UnscaledRead P) (hel : H.Defined P)
    (hm : 2 ≤ m) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    (hθ : Step61.Site.Station.realSites θ) (j : Index n) :
    (H.extended P m θ j (angle d m)).IsHermitian := by
  have ht : Tendsto (H.extended P m θ j) (𝓝[≠] angle d m)
      (𝓝 (H.extended P m θ j (angle d m))) := by
    have hc : ContinuousAt (fun z : ℂ => (z,θ)) (angle d m) := by fun_prop
    exact ((joint hr hel hm hd h0 h1 j θ).continuousAt.tendsto.comp
      hc.tendsto).mono_left nhdsWithin_le_nhds
  have hf := (frequent_imaginary m d).and_eventually (near_regular n (angle d m))
  exact tendsto_nhds_unique_of_frequently_eq ht.star ht
    (hf.mono fun _ hu => (hermitian_regular hr hel hu.2 hu.1 hθ m j).eq)

theorem hermitian_near (hr : UnscaledRead P) (hel : H.Defined P)
    (hm : 2 ≤ m) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m) :
    ∀ᶠ z in 𝓝 (angle d m), conj z = -z → ∀ θ : FcSite n,
      Step61.Site.Station.realSites θ → ∀ j : Index n,
        (H.extended P m θ j z).IsHermitian := by
  filter_upwards [eventually_nhdsWithin_iff.mp (near_regular n (angle d m))]
    with z hz hi θ hθ j
  by_cases he : z = angle d m
  · subst z
    exact hermitian hr hel hm hd h0 h1 hθ j
  exact hermitian_regular hr hel (hz he) hi hθ m j

theorem line_real (hr : UnscaledRead P) (hel : H.Defined P)
    (hm : 2 ≤ m) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    (hθ : Step61.Site.Station.realSites θ) {χ : Index n → ℂ}
    (hl : H.IsLine (fun j => H.extended P m θ j (angle d m)) χ) (j : Index n) :
    conj (χ j) = χ j := by
  obtain ⟨v,hv,ha⟩ := hl
  have hh := (hermitian hr hel hm hd h0 h1 hθ j).eq
  have he := Step61.Site.Station.conj_eigen (by rw [hh]) (ha j)
  rw [hh,ha] at he
  exact smul_left_injective ℂ hv he.symm

end XXZ.Paper93B.Positive
