import ProofAttainOne
import StringsIX.SelectPaths

/-! The last, boundary-parameter limit. At each displaced parameter the
angle selection has already been made. The same subsequence controls the
whole frame, the projective coefficients and membership in the closure. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Complex Filter
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L M k s : ℕ}
  {per : Bool} {t b d : ℝ}

theorem boundary_limit {P : ℝ → Prop} {p : ℕ → ℝ} (hn : sinh (I*t) ≠ 0)
    (hp : Tendsto p atTop (𝓝 b)) (hP : ∀ n, P (p n))
    (h : ∀ n, ∃ V f q, AtAngle per L M t (p n) d V f q ∧
      PaperAttain per 1 t (p n) d V q) :
    ∃ V q, BoundaryLimit per L M t b d P V q ∧
      Fixed per L M t b d V (valueAt per t b d V) q ∧ PaperAttain per 1 t b d V q := by
  choose B f c hh using h
  have hc (n : ℕ) (i : Sector L M) : c n i ≠ 0 := by
    intro hz
    apply (((hh n).1.fixed i).2).1
    funext u
    simp [Q.Equation.eval,hz]
  have ha (n : ℕ) : PaperAttain per 1 t (p n) d (B n) (fun i => normalize (c n i)) :=
    (hh n).2.rescale (fun i => (‖c n i‖:ℂ)⁻¹)
      (fun i => inv_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc n i))))
  obtain ⟨σ,V,q,hσ,hv,hq⟩ :=
    RegularLimit.compact (fun n i => B n i) c (fun n => (B n).orthonormal) hc
  have hb : Tendsto (p ∘ σ) atTop (𝓝 b) := hp.comp hσ.tendsto_atTop
  have hu : BoundaryLimit per L M t b d P V q :=
    ⟨p ∘ σ,B ∘ σ,f ∘ σ,c ∘ σ,hb,fun n => hP (σ n),fun n => (hh (σ n)).1,hv,
      fun i => (hq i).1⟩
  refine ⟨V,q,hu,hu.fixed hn,?_⟩
  exact PaperAttain.limit (T := fun _ => t) (B := p ∘ σ) (D := fun _ => d)
    (F := B ∘ σ) (Q := fun n i => normalize (c (σ n) i))
    (fun n => ha (σ n)) tendsto_const_nhds hb tendsto_const_nhds hv (fun i => (hq i).1)

/-- Use the actual multiplier and boundary prescription of
Selection. The only input about angle selection is at nonresonant fields. -/
theorem prescribed_attain (hn : sinh (I*t) ≠ 0) (hs : 0 < s) (b : ℝ)
    (h : ∀ r, Nonresonant per L k s t r d →
      ∃ V f q, AtAngle per L M t r d V f q ∧ PaperAttain per 1 t r d V q) :
    ∃ V f q, Prescribed per L M k s t b d V f q ∧ PaperAttain per 1 t b d V q := by
  by_cases h0 : Nonresonant per L k s t b d
  · obtain ⟨V,f,q,hv,ha⟩ := h b h0
    exact ⟨V,f,q,⟨fun _ => hv,fun h' => (h' h0).elim⟩,ha⟩
  obtain ⟨p,hp,hb⟩ := sequence_of_eventually (near_nonresonant hn hs per L k b d)
  obtain ⟨V,q,hv,_,ha⟩ := boundary_limit
    (P := fun r => Nonresonant per L k s t r d ∧ r ≠ b) hn hb hp
    (fun n => h (p n) (hp n).1)
  exact ⟨V,valueAt per t b d V,q,⟨fun h' => (h0 h').elim,fun _ => ⟨hv,rfl⟩⟩,ha⟩

theorem selected_attain (hn : sinh (I*t) ≠ 0) (hL : 0 < L) (hs : 0 < s) (b : ℝ)
    (h : ∀ r, Nonresonant per L k s t r d →
      ∃ V f q, AtAngle per L M t r d V f q ∧ PaperAttain per 1 t r d V q) :
    ∃ S : Selected per L M k s t b d, PaperAttain per 1 t b d S.B S.q := by
  obtain ⟨V,f,q,hc,ha⟩ := prescribed_attain hn hs b h
  have hf := hc.fixed hn
  choose μ hm hp using hf.empirical hL
  exact ⟨⟨V,f,q,μ,hc,hf,hm,hp⟩,ha⟩

#print axioms boundary_limit
#print axioms prescribed_attain
#print axioms selected_attain
end XXZ.Annals55.BetheFrame
end
