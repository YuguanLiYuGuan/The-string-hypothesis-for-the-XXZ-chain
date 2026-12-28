import ProofCoordProjection
/-! Section 2. The physical perturbations can be chosen at the specified
logarithms, not just modulo periods. -/
noncomputable section
namespace XXZ.Annals55.Coordinate
open MvPolynomial RegularLimit Complex Filter Set
open scoped Topology
variable {U V R : Type} [Fintype U] [Fintype V] [Fintype R]

omit [Fintype V] in
theorem open_parameters : IsOpenMap (extP (U:=U) (V:=V)) := by
  have h : IsOpenMap (Pi.map (fun _ : U => Complex.exp) : (U → ℂ) → (U → ℂ)) :=
    IsOpenMap.piMap (fun _ => Complex.isOpenMap_exp)
      (by rw [Filter.eventually_iff,Filter.mem_cofinite]; exact Set.toFinite _)
  let e := Homeomorph.sumPiEquivProdPi U V (fun _ => ℂ)
  exact e.symm.isOpenMap.comp (h.prodMap (Homeomorph.refl (V → ℂ)).isOpenMap)

omit [Fintype U] [Fintype V] [Fintype R] in
theorem Cut.fiber {P : Space U V R → Prop} (h : Cut coords P)
    (a : (U → ℂ) × (V → ℂ)) :
    InImage P (extP a) ↔ ∃ r : R → ℂ, P (a,r) := by
  constructor
  · rintro ⟨⟨b,r⟩,he,hx⟩
    change extP b = extP a at he
    have w : coords (b,r) = coords (a,r) := by
      funext i
      rcases i with (i|i|i)
      · exact congrFun he i
      · have hx' : exp (b.1 i) = exp (a.1 i) := congrFun he (.inl i)
        change exp (-b.1 i) = exp (-a.1 i)
        rw [exp_neg,exp_neg,hx']
      · rfl
    obtain ⟨F,G,hg⟩ := h
    exact ⟨r,(hg _).mpr (w ▸ (hg _).mp hx)⟩
  · rintro ⟨r,hr⟩
    exact ⟨(a,r),rfl,hr⟩

theorem Cut.perturb {P : Space U V R → Prop} (h : Cut coords P)
    {p : (U → ℂ) × (V → ℂ)} (he : ∀ᶠ t in 𝓝 p, ∃ r, P (t,r))
    (a : (U → ℂ) × (V → ℂ)) (d : U → ℂ) (e : V → ℂ)
    (hd : ∀ i, d i ≠ 0) (he' : ∀ i, e i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : U → ℝ) (v : V → ℝ) (r : R → ℂ), (∀ i, |u i| < ε) ∧
      (∀ i, |v i| < ε) ∧ P ((fun i => a.1 i + d i * u i,fun i => a.2 i + e i * v i),r) := by
  obtain ⟨A,D,hg⟩ := h.projection
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp he
  have hs : ∀ y ∈ extP '' W, HasSolutions A D y := by
    rintro _ ⟨t,ht,rfl⟩
    exact (hg _).mpr ((h.fiber t).mpr (hW ht))
  let C : U ⊕ V → Chart := Sum.elim
    (fun i => Chart.mulArc _ _ (Complex.exp_ne_zero (a.1 i)) (hd i))
    (fun i => Chart.line (a.2 i) _ (he' i))
  obtain ⟨x,hx,hf⟩ := real_perturbation A D (open_parameters _ ho)
    ⟨extP p,p,hw,rfl⟩ hs C hε
  let b := ((fun i => a.1 i + d i * x (.inl i)), (fun i => a.2 i + e i * x (.inr i)))
  have eq : (fun i => (C i).param (x i)) = extP b := by
    funext i
    cases i <;> simp [C,b,Chart.param,extP,Complex.exp_add]
  rw [eq] at hf
  obtain ⟨r,hr⟩ := (h.fiber b).mp ((hg _).mp hf)
  exact ⟨_,_,r,fun i => hx (.inl i),fun i => hx (.inr i),hr⟩

#print axioms open_parameters
#print axioms Cut.fiber
#print axioms Cut.perturb
end XXZ.Annals55.Coordinate
end
