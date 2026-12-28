import Bridge.SixRates
import Bridge.SixPieceP
import Bridge.ImpFinal

/-!
Theorem 6.2 for Δ = cos πα, 0 < α ≤ 1/2 irrational (13c_distinct.tex:2-7, 234-272).

* `pos_row`: the available positions of a row in the coordinate of Ψ_U, in which Lemma 6.4 gives the bound for the pairs of
  close positions of two rows;
* `far_irrational`: over one interval of centres all but few strings of a fixed type have a deviation at most e^{-cL}, from the
  data of `data_irrational` on a larger interval and the bound `ImpZ.close_psi_of_est`;
* `fixed_irrational_uniform`: Theorem 6.2, where the exponents c_{i,K} are chosen before the sequence h_L and the strings;
* `fixed_irrational`: the statement for one sequence h_L.

The premises are those of `strong_irrational`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology Real ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc Axis Lim Plane
open Har (Rect Rect_mono)
open Inv (CRect HolExt UnitTwist SecEst dimR)
open Ang (reflCyl)

/-- The available positions of the row j in the coordinate of the string centres and in the coordinate of Ψ_U, where the first
edge of the row has the height 0. -/
theorem pos_row (h : ℕ → ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (α : ℝ) (j : ℕ) (x₁ x₂ : ℝ) :
    {y ∈ Icc x₁ x₂ | Pos (psiP h F α j) y} =
      Pairs.PosPsi (Har.PsiO h F (row α j).u (row α j).v) x₁ x₂ (Har.hgtO α j) := by
  have h2 : (rowTau α j).im = -Har.hgtO α j := by
    simp only [rowTau, tU, Har.hgtO, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have e : rowTau α j = -((Har.hgtO α j : ℝ) * Complex.I) := by apply Complex.ext <;> simp [rowTau_re α j, h2]
  ext y
  simp only [Pos, psiP, Pairs.PosPsi, e, ← sub_eq_add_neg]

section Irrational
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {n : ∀ L, Ω L → ℕ} {h : ℕ → ℝ} {α x₁ x₂ : ℝ}
  (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
  (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) (e : Ends) (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
  {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
    (fDf α (fun i => (hole α b z i).fn) j) (d j))
include h0 h1 hi hz hd he hr hν hF h32

/-- **The loss of few strings of the type i over [x₁,x₂], 0 < α ≤ 1/2 irrational** (13c_distinct.tex:234-272).  Let [x₁,x₂] be
contained in the interior of [a₁,a₂] ∌ 0.  There is c > 0 such that for every κ > 0, with probability tending to one, at most κN
strings of the type i with centre in [x₁,x₂] of a family with the deviations e^{-10 b_L} have a deviation larger than e^{-cL}. -/
theorem far_irrational (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) (i : Sp ⊤) {a₁ a₂ : ℝ}
    (g1 : a₁ < x₁) (g2 : x₁ ≤ x₂) (g3 : x₂ < a₂) (hx : Icc a₁ a₂ ⊆ halfR e \ {0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧
      Tendsto (fun L => P L {ω | ¬ ∀ S : Strings (fun i : Sp ⊤ => i.1.len α) ℝ (n L ω),
        Fits volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
          (fun i => spd (rhoE ⊤ α b z) (tauE ⊤ α b z) i.1) (halfR e) (e.r * L) (fun i => posP (r L ω i)) ε S →
        S.Near (fun i k => ((angle α i.1 k : ℝ) : Circ)) (halfR e) (fun i => posP (r L ω i))
          (Real.exp (-(10 * bL (h L) L))) →
        (∀ s, Pos (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) α (S.t s).1.idx) (S.c s)) → Sep S →
        ((far S (fun i k => ((angle α i.1 k : ℝ) : Circ)) (fun i => posP (r L ω i)) i (Icc x₁ x₂)
          (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (e.r * L : ℕ)}) atTop (𝓝 0) := by
  have hL := inf_of_irrational h0 h1 hi
  have hD := Dn_of_competitor hL (eqComp hL b z)
  have g4 : a₁ ≤ a₂ := by linarith
  have hx0 : ∀ x ∈ Icc a₁ a₂, x ≠ 0 := fun x hx' => (hx hx').2
  obtain ⟨ε₀, τ, b₀, M, γ, k, k', p₀, p', m1, hγ, -, -, -, -, -, m5, m6⟩ :=
    data_irrational P h0 h1 hi hz hd e he r hr hν hF h32 hh hh' g4 hx0 i.1.idx
  have key := far_of_contours coord_plane (fun x ξ => ⟨ξ, rfl, (Real.dist_eq _ _).ge⟩) e.r_pos
    (roots_plane P e hD (Inv.thmA_irrational_of_est P h0 h1 hi hz hd e he r hr hν hF h32).2.2.2) hD (halfR_null e)
    (T := typesN i.1.idx) (fun k _ => (Species.data hL k.1 (Species.idx_mem k.2)).len_pos) (mem_typesN.2 le_rfl)
    (hgt_inj hL i) (hgt_after hL i) g1 g2 g3 (injOn_id _)
    (by rw [image_id]; exact fun x hx' => (hx (Ioo_subset_Icc_self hx')).1) hh hh' m5.width hγ m5.con
    (fun i => Plane.sg_sq α _) m5.low m5.phase
    (m5.modulus.mono fun a ha i hi x hx' => ha i hi x (Ioo_subset_Icc_self hx')) m1 m1
    (m5.loc.mono fun a ha ε e1 e2 D e3 e4 e5 => ha ε e1 e2 D e3 e4 e5 _ subset_rfl) (Eventually.of_forall m5.pts) m6
    (Px := fun L ω i => Pos (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) α i.1.idx))
    (Eventually.of_forall fun a k ξ hk y _ hy => by rw [← hy] at hk; exact hk) fun k _ hki ε hε δ hδ => by
      have hne : i.1.idx ≠ k.1.idx := fun h => hki (Subtype.ext ((ordinary_eq k.2 (ENat.natCast_lt_top _)).trans
        (h ▸ (ordinary_eq i.2 (ENat.natCast_lt_top _)).symm)))
      simp only [pos_row]
      exact ImpZ.close_psi_of_est P h0 h1 hi b z e he r hr hν hF h32 (Species.idx_mem i.2).1 (Species.idx_mem k.2).1 hne g4
        hx0 hε hδ
  simpa only [image_id] using key

/-- **Theorem 6.2 for Δ = cos πα, 0 < α ≤ 1/2 irrational** (13c_distinct.tex:2-7, 234-272).  There are numbers c_{i,K} > 0 for
the types i and the sets K of centres such that for all h_L → ∞, h_L = o(L), there is one family of strings with the properties of
Theorem 6.1 (deviation at most e^{-h_L}, centres at available positions, different for strings of one type), in which, for every
type i and every compact set K in the half line without the point 0, the strings of type i with centre in K have a deviation at
most e^{-c_{i,K}L}, with probability tending to one. -/
theorem fixed_irrational_uniform :
    ∃ c : Sp ⊤ → Set ℝ → ℝ, (∀ i K, 0 < c i K) ∧ ∀ h : ℕ → ℝ, Tendsto h atTop atTop →
      Tendsto (fun L => h L / L) atTop (𝓝 0) → ∃ S : ∀ L ω, Strings (fun i : Sp ⊤ => i.1.len α) ℝ (n L ω),
      Strong P e.r volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
        (fun i => spd (rhoE ⊤ α b z) (tauE ⊤ α b z) i.1) (halfR e) (fun L ω i => posP (r L ω i))
        (fun L ω i => Pos (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) α i.1.idx)) h S ∧
      ∀ i : Sp ⊤, ∀ K : Set ℝ, IsCompact K → K ⊆ halfR e \ {0} →
        Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn (fun i k => ((angle α i.1 k : ℝ) : Circ)) (fun i => posP (r L ω i)) i K
          (Real.exp (-c i K * L))}) atTop (𝓝 0) := by
  have hL := inf_of_irrational h0 h1 hi
  have hD := Dn_of_competitor hL (eqComp hL b z)
  refine fixed_line_uniform e e.r_pos
    (roots_plane P e hD (Inv.thmA_irrational_of_est P h0 h1 hi hz hd e he r hr hν hF h32).2.2.2) hD
    (fun h hh hh' x₁ x₂ h12 hx T _ δ hδ => piece_irrational P h0 h1 hi hz hd e he r hr hν hF h32 hh hh' h12.le
      (fun x hx' => (hx hx').2) T hδ)
    fun h hh hh' i _ x₁ x₂ h12 hx => ?_
  obtain ⟨τ, hτ, -, hτ'⟩ := Inv.exists_margin ((halfR_open e).sdiff isClosed_singleton) h12.le hx one_pos
  exact far_irrational P h0 h1 hi hz hd e he r hr hν hF h32 hh hh' i (by linarith) h12.le (by linarith) hτ'

/-- Theorem 6.2 for 0 < α ≤ 1/2 irrational and one sequence h_L. -/
theorem fixed_irrational (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) :
    ∃ S : ∀ L ω, Strings (fun i : Sp ⊤ => i.1.len α) ℝ (n L ω),
      Strong P e.r volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
        (fun i => spd (rhoE ⊤ α b z) (tauE ⊤ α b z) i.1) (halfR e) (fun L ω i => posP (r L ω i))
        (fun L ω i => Pos (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) α i.1.idx)) h S ∧
      ∀ i : Sp ⊤, ∀ K : Set ℝ, IsCompact K → K ⊆ halfR e \ {0} → ∃ c : ℝ, 0 < c ∧
        Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn (fun i k => ((angle α i.1 k : ℝ) : Circ)) (fun i => posP (r L ω i)) i K
          (Real.exp (-c * L))}) atTop (𝓝 0) :=
  let ⟨c, h2, h3⟩ := fixed_irrational_uniform P h0 h1 hi hz hd e he r hr hν hF h32
  (h3 h hh hh').imp fun _ H => ⟨H.1, fun i K hK hKG => ⟨c i K, h2 i K, H.2 i K hK hKG⟩⟩

end Irrational

#print axioms pos_row
#print axioms far_irrational
#print axioms fixed_irrational_uniform
#print axioms fixed_irrational
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
