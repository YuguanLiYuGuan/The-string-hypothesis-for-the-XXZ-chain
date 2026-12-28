import AFOSixPlaneRows
import Bridge.SixPieceP

/-! Section 6.3. Adapted from Bridge.SixPieceP. Both the common contour
and the mass of roots are taken from the same input weak limit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology Real ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
open Asg Raw Trunc Axis Lim Plane
open Har (Rect Rect_mono)
open Inv (CRect HolExt UnitTwist SecEst dimR)
open Ang (reflCyl)

variable {α : ℝ} {x₁ x₂ : ℝ}
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {n : ∀ L, Ω L → ℕ} {h : ℕ → ℝ}

section Irrational
variable (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
 (e : Ends) (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
  {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
    (fDf α (fun i => (hole α b z i).fn) j) (d j))
    (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (e.r * L) (cylP ∘ r L ω)) - ∫ y, f (zeta y) ∂((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0))
  (hh : Tendsto h atTop atTop)
  (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0))
include h0 h1 hi hz he hr hν hF h32 hμ hh hh'


theorem data_irrational (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (N : ℕ) :
    ∃ (ε₀ τ b₀ M γ : ℝ) (k k' : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (p' : ∀ a, Fin (k' a) → ℂ), 0 < ε₀ ∧ 0 < γ ∧ τ < π ∧
      (∀ x ∈ Icc (x₁ - τ) (x₂ + τ), x ≠ 0) ∧
      (∀ a i, ∃ σ ∈ arcShifts (π*α) (rowsN α N), Qplane (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ a) u : ℕ∞) =
        ∑ σ ∈ arcShifts (π*α) (rowsN α N), analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) ∧
      ZeroList P (Finset.Icc 1 N) (fun j a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) α j)
        (Rect x₁ x₂ 0 (2*τ)) p' ∧
      DataP α P r x₁ x₂ h e.r (typesN N) (fun a => Sum.elim (p₀ a) (p' a)) (fun a ε η w => ∀ j ∈ Icc 1 N,
          LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α)
            (row α j).u (row α j).v ε η (w + rowTau α j))
        (fun i a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) α i.1.idx)
        (fun i => (row α i.1.idx).σ) ε₀ ε₀ γ τ b₀ M ∧
      ∀ᶠ a : Σ L, Ω L in likely P, ∃ F', Listed id (fun y : ℝ => (y : Circ)) (fun j => posP (r a.1 a.2 j))
        (fun v : arcShifts (π*α) (rowsN α N) => (((v:ℂ).im : ℝ) : Circ)) (typesN N)
        (fun i => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) α i.1.idx) (CRect x₁ x₂ 0 τ)
        (Sum.elim (p₀ a) (p' a)) F' := by
  have : Nonempty (Sp ⊤) := ⟨⟨.U 1, le_rfl, le_top⟩⟩
  obtain ⟨τ₁, k', p', γ, hτ₁, hγ, k3, hcon⟩ :=
    Trunc.AF.local_irrational_unif (b := b) P h0 h1 hi hz e he r hr hν hF h32
      (fun f ε hε => by rw [Ang.cylE_eq (inf_of_irrational h0 h1 hi)]; exact hμ f hε) h12 hx N
  obtain ⟨k,p₀,k1,k2,k4⟩ := hcon h hh hh'
  obtain ⟨ε₀, τ, b₀, M, m1, m2, m3, m4, m5⟩ := data_ordinary P (inf_of_irrational h0 h1 hi) b z e he r hr hν hF
    (fun j h1 _ => h32 j h1) hh hh' h12 hx (T := typesN N) (fun i _ => ENat.natCast_lt_top _) hτ₁ hγ
    (fun i hi q hq => mem_rowsN.2 ⟨_, ⟨(Species.idx_mem i.2).1, mem_typesN.1 hi⟩, hq⟩) k2 k4
    fun a ε η w H i hi => H _ ⟨(Species.idx_mem i.2).1, mem_typesN.1 hi⟩
  refine ⟨ε₀, τ, b₀, M, γ, k, k', p₀, p', m1, hγ, m3, m4, k1, k2, k3.mono (Rect_mono (by linarith)), m5, m5.listed m3
    (fun σ hσ => arcShifts_re (fun q hq => ?_) hσ) k2 (k3.2.2.mono fun a ha u hu => ?_)⟩
  · obtain ⟨j, -, hq⟩ := mem_rowsN.1 hq
    simp only [rowArcs, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> exact rowTau_re α j
  · rw [ha u (CRect_sub (by linarith [m5.width]) hu), typesN, Finset.sum_map]
    exact (Finset.sum_attach (Finset.Icc 1 N) fun j => analyticOrderAt (fun z =>
      1 + psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) α j z) u).symm


theorem piece_irrational (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (T : Finset (Sp ⊤)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => P L {ω | ¬ ∃ S : Strings (fun i : Sp ⊤ => i.1.len α) ℝ (n L ω),
      OnPiece volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
        (fun i => spd (rhoE ⊤ α b z) (tauE ⊤ α b z) i.1) T (Ioo x₁ x₂) (e.r * L) (fun i => posP (r L ω i)) (Real.exp (-h L)) δ S ∧
      (∀ s, Pos (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) α (S.t s).1.idx) (S.c s)) ∧ Sep S})
        atTop (𝓝 0) := by
  have hL := inf_of_irrational h0 h1 hi
  have hD := Dn_of_competitor hL (eqComp hL b z)
  obtain ⟨ε₀, τ, b₀, M, γ, k, k', p₀, p', m1, hγ, -, -, -, -, -, m5, -⟩ :=
    AF.data_irrational (b := b) P h0 h1 hi hz e he r hr hν hF h32 hμ hh hh' h12 hx (T.sup fun i => i.1.idx)
  exact piece_plane hL e.r_pos (roots_plane P e hD hμ) hD
    h12 hh (fun i => Plane.sg_sq α _) m1 m1 hγ
    (m5.sub fun i hi => mem_typesN.2 (Finset.le_sup (f := fun i : Sp ⊤ => i.1.idx) hi)) hδ


theorem strong_irrational :
    ∃ S : ∀ L ω, Strings (fun i : Sp ⊤ => i.1.len α) ℝ (n L ω),
      Strong P e.r volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
        (fun i => spd (rhoE ⊤ α b z) (tauE ⊤ α b z) i.1) (halfR e) (fun L ω i => posP (r L ω i))
        (fun L ω i => Pos (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) α i.1.idx)) h S := by
  have hL := inf_of_irrational h0 h1 hi
  have hD := Dn_of_competitor hL (eqComp hL b z)
  exact strong_line e e.r_pos (roots_plane P e hD hμ) hD hh
    fun x₁ x₂ h12 hx T _ δ hδ => AF.piece_irrational (b := b) P h0 h1 hi hz e he r hr hν hF h32 hμ hh hh' h12.le
      (fun x hx' => (hx hx').2) T hδ
end Irrational

#print axioms AF.data_irrational
#print axioms AF.piece_irrational
#print axioms AF.strong_irrational

end XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
