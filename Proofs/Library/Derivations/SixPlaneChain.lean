import AFOSixStrongP
import AFOSixStrongL
import Bridge.SixChainEnd
import Bridge.Rational

/-! Section 6.3 at easy-plane angles. The Gibbs law is conditioned on the sector.
For a rational angle we use the prescribed frame and its Baxter polynomials. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.AF
open Lim Seg Plane Inv Asg Six
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed Prescribed)
open Gibbs.Bond (pressure)
open Raw (likely)
open Trunc (ZeroList Contours LocalO LocalT arcShifts rowsN rowsJ typesJ psiP psiJ lastTy rowTau mul)
open Har (Rect)

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν α : ℝ}

variable [∀ L, Nonempty (Sector L (m L))] (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)

set_option quotPrecheck false
local notation "ℙ" => gibbs per (π*α) a g V b
include h0 h1 hm hν hν' hn hz hr

theorem strong_irrational (hi : Irrational α) (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
    {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) :
    ∃ S : ∀ L (_ : Sector L (m L)), Strings (fun i : Sp ⊤ => i.1.len α) ℝ ((ends per a g).r * m L),
      Strong ℙ (ends per a g).r volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
        (fun i => spd (rhoE ⊤ α b z) (tauE ⊤ α b z) i.1) (halfR (ends per a g)) (fun L ω i => posP (r L ω i))
        (fun L ω i => Six.Pos (psiP ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
          (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L ω)) α i.1.idx)) h S := by
  exact Six.AF.strong_irrational (b := b) ℙ h0 h1 hi (Rows.field_nonpos hν hν' hz) (ends per a g)
    (ends_unit per a g) r (conj_plane hF hr) (num hn _ _) (hol_plane hF hr)
    (fun _ hj => sec_plane hF h0 h1 hm hν (by linarith) hn hz hj (by rw [(len_eq_top_iff h0 h1).2 hi]; exact le_top))
    (Original.prob_irrational hF hr h0 h1 hi hm hν hν' hn hz) hh hh'

theorem exp_rational {p s J : ℕ} (hps : p.Coprime s) (hα : α = p / s) (hJ : Complete α J)
    (hF : ∀ L, Prescribed per L (m L) p s (π*α) a g (V L) (f L) (q L)) :
    ∃ c : Set ℝ → ℝ, (∀ K, 0 < c K) ∧ ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S : ∀ L (_ : Sector L (m L)), Strings (fun i : Sp (J:ℕ∞) => i.1.len α) ℝ ((ends per a g).r * m L),
        Strong ℙ (ends per a g).r volume (fun i : Sp (J:ℕ∞) => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
          (fun i => spd (rhoE J α b z) (tauE J α b z) i.1) (halfR (ends per a g)) (fun L ω i => posP (r L ω i))
          (fun L ω i => Six.Pos (psiS ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
          (Six.signJ α J ((ends per a g).r * m L))
          (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L ω)) α J i.1)) h S ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ halfR (ends per a g) \ {0} → Tendsto (fun L => ℙ L {ω | ¬ ∀ i, (S L ω).NearOn
          (fun i k => ((angle α i.1 k : ℝ) : Circ)) (fun i => posP (r L ω i)) i K (Real.exp (-c K * L))}) atTop (𝓝 0) := by
  have hF' := fixed_preset h0 h1 hF
  refine Six.AF.exp_rational (b := b) ℙ hJ (Rows.field_nonpos hν hν' hz) (ends per a g)
    (ends_unit per a g) r (conj_plane hF' hr) (num hn _ _) (hol_plane hF' hr) (fun j hj hj2 => sec_plane hF' h0 h1 hm hν
      (by linarith) hn hz hj ((by exact_mod_cast hj2 : (j:ℕ∞) ≤ J).trans hJ.isLen.eq_len.le))
    (Original.prob_rational hps hα h0 h1 hJ hF hr hm hν hν' hn hz)
    (ς := fun L _ => Six.signJ α J ((ends per a g).r * m L)) (fun L _ => Six.signJ_sq _ _ _)
    (fun L i => Six.signJ_turn hJ h0 _) ?_
  intro L i
  obtain ⟨C,hC,hQ⟩ := hr L i
  obtain ⟨K, c, hK, hs, hc, hsK, rfl, rfl⟩ := Rational.model_of hps hα h0 h1
  have hEq : J = K := by exact_mod_cast hJ.isLen.eq_len.trans hK.isLen.eq_len.symm
  subst K
  have h3 : c.s = (row α J).u + (row α J).v := hsK
  have h4 := u_pos α J hJ.one_le
  have h5 := (hJ.toAdm.inv J le_rfl).v_pos
  rw [← h3]
  exact Six.div63_prescribed (hF L) i (by omega) hs.1 (by rw [← hc]; exact c.hp) hC hQ

#print axioms AF.strong_irrational
#print axioms AF.exp_rational
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.AF
end
