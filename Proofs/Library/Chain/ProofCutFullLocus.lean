import ProofCutFull

/-! Pull back the nonempty complex parameter neighbourhood to the
exponential chart. For the periodic twist use a multiplicative arc. -/
noncomputable section
namespace XXZ.Annals55.Coordinate
open RegularLimit Complex Filter Set Separate
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1150000

variable {U V R : Type} [Fintype U] [Fintype V] [Fintype R]

theorem Cut.perturb_twist {P : Space U V R → Prop} (h : Cut coords P)
    {p : (U → ℂ) × (V → ℂ)} (he : ∀ᶠ t in 𝓝 p, ∃ r, P (t,r))
    (a : (U → ℂ) × (V → ℂ)) (d : U → ℂ) (e : V → ℂ)
    (hz : ∀ i, a.2 i ≠ 0) (hd : ∀ i, d i ≠ 0) (he' : ∀ i, e i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : U → ℝ) (v : V → ℝ) (r : R → ℂ), (∀ i, |u i| < ε) ∧
      (∀ i, |v i| < ε) ∧ P ((fun i => a.1 i + d i * u i,fun i => a.2 i * Complex.exp (e i * v i)),r) := by
  obtain ⟨A,D,hg⟩ := h.projection
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp he
  have hs : ∀ y ∈ extP '' W, HasSolutions A D y := by
    rintro _ ⟨t,ht,rfl⟩
    exact (hg _).mpr ((h.fiber t).mpr (hW ht))
  let C : U ⊕ V → Chart := Sum.elim
    (fun i => Chart.mulArc _ _ (Complex.exp_ne_zero (a.1 i)) (hd i))
    (fun i => Chart.mulArc _ _ (hz i) (he' i))
  obtain ⟨x,hx,hf⟩ := real_perturbation A D (open_parameters _ ho)
    ⟨extP p,p,hw,rfl⟩ hs C hε
  let b := ((fun i => a.1 i + d i * x (.inl i)), (fun i => a.2 i * Complex.exp (e i * x (.inr i))))
  have eq : (fun i => (C i).param (x i)) = extP b := by
    funext i
    cases i <;> simp [C,b,Chart.param,extP,Complex.exp_add]
  rw [eq] at hf
  obtain ⟨r,hr⟩ := (h.fiber b).mp ((hg _).mp hf)
  exact ⟨_,_,r,fun i => hx (.inl i),fun i => hx (.inr i),hr⟩

variable {L M : ℕ} {l : List (Fin L)}

theorem periodic_full_locus (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    ∃ p : Param L Unit, ∀ᶠ y in 𝓝 p, ∃ r : Tags L M → ℂ,
      PerFull hl hall (per L y) (fun s => z s (y,r)) := by
  obtain ⟨p,hp⟩ := periodic_locus M hl hall
  have ht : Tendsto (per L) (𝓝 ((per L).symm p)) (𝓝 p) := by
    have hc : Continuous (per L) := (per L).toLinearMap.continuous_of_finiteDimensional
    simpa only [LinearEquiv.apply_symm_apply] using hc.tendsto ((per L).symm p)
  refine ⟨(per L).symm p,?_⟩
  filter_upwards [ht.eventually hp] with y h
  obtain ⟨⟨hn,w,hi,_,hc,hf⟩,hg⟩ := h
  refine ⟨(fun j => w j.1 j.2),hn,hg,hi,hc,fun s => ?_⟩
  exact ⟨(hf s).1,(hf s).2.1.1,(hf s).2.2.1⟩

theorem open_full_locus (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    ∃ p : Param L Bool, ∀ᶠ y in 𝓝 p, ∃ r : Tags L M → ℂ,
      OpFull hl hall (op L y) (fun s => z s (y,r)) := by
  obtain ⟨p,hp⟩ := open_locus_actual M hl hall
  have ht : Tendsto (op L) (𝓝 ((op L).symm p)) (𝓝 p) := by
    have hc : Continuous (op L) := (op L).toLinearMap.continuous_of_finiteDimensional
    simpa only [LinearEquiv.apply_symm_apply] using hc.tendsto ((op L).symm p)
  refine ⟨(op L).symm p,?_⟩
  filter_upwards [ht.eventually hp] with y h
  obtain ⟨⟨hn,w,hi,_,hc,hf⟩,hg⟩ := h
  refine ⟨(fun j => w j.1 j.2),hn,hg,hi,hc,fun s => ?_⟩
  exact ⟨(hf s).1,(hf s).2.1.1,(hf s).2.2.1⟩

#print axioms Cut.perturb_twist
#print axioms periodic_full_locus
#print axioms open_full_locus
end XXZ.Annals55.Coordinate
end
