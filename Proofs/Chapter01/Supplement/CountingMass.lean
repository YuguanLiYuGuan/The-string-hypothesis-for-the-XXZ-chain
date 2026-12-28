import Bridge.StepsFrac

set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1300000

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.TwoStrings
open Main Lines Lim Axis Inv Seg LinesAxis Six
open scoped LogQuad

/-- The equations and solution class at Δ = 1 and b = z = 0. -/
structure Equilibrium (l T : ℕ → ℝ → ℝ) : Prop where
  nonlinear : Class44 0 l ∧ Eq42 sLin 1 0 l
  linear : BddRows T ∧ Eq43 sLin l T

def particle (l T : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) :=
  T j x / (1 + Real.exp (l j x))

theorem equilibrium_exists : ∃ l T, Equilibrium l T := by
  obtain ⟨l,T,hl,hT,_⟩ := Main.lemma_4_1_isotropic 0
  exact ⟨l 0,T 0,⟨(hl 0).1,(hl 0).2.1⟩,⟨(hT 0).1,(hT 0).2.1⟩⟩

variable {l T : ℕ → ℝ → ℝ}

/-- The filling at length two is 1/9 and eight holes correspond to each occupied position. -/
theorem values (h : Equilibrium l T) (x : ℝ) :
    Real.exp (l 2 x) = 8 ∧ particle l T 2 x = T 2 x - hole l T 2 x ∧
    particle l T 2 x = hole l T 2 x / 8 ∧
    particle l T 2 x = 2 / (π * (x^2 + 4) * (x^2 + 16)) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := h
  have h1 := nonlinear_iff.2 ⟨a,b⟩
  have h2 := linear_iff.2 ⟨c,d⟩
  rw [sLin_eq] at h1 h2
  have h3 : Real.exp (l 2 x) = 8 := by
    have hh := (lineModel.zero_field h1 h2 (j:=2) (by norm_num) x).1
    norm_num at hh
    exact hh
  have h4 : particle l T 2 x = hole l T 2 x / 8 := by
    unfold particle hole
    rw [h3]
    ring
  refine ⟨h3,?_,h4,?_⟩
  · unfold particle hole
    rw [h3]
    ring
  · obtain ⟨u,v⟩ := Main.eq_4_6_isotropic a b c d (j:=2) (by norm_num) x
    rw [h4,u,v]
    norm_num
    ring

/-- The per-site mass of centres, the mass of all roots and the fraction from length two. -/
theorem masses (h : Equilibrium l T) :
    (∫ x, particle l T 2 x) = 1/24 ∧
    (∀ e : Bdry, (e.r : ℝ) * ∫ x in rational.centres e, particle l T 2 x = 1/24) ∧
    densityTBA volume (holes l T) T = 1/2 ∧
    2 * (∫ x, particle l T 2 x) / densityTBA volume (holes l T) T = 1/6 := by
  have hz := (example_isotropic (nonlinear_iff.2 h.nonlinear) (linear_iff.2 h.linear)).1
  have hc (e : Bdry) : (e.r : ℝ) * ∫ x in rational.centres e, particle l T 2 x = 1/24 := by
    have hm := mass_every_isotropic h.nonlinear h.linear (ρ:=particle l T) (fun _ _ => rfl)
      (e:=e) (j:=2) (by norm_num)
    norm_num at hm
    exact hm
  have hm : (∫ x, particle l T 2 x) = 1/24 := by
    have hp := hc (.periodic (fun _ => 0))
    change ((1:ℕ):ℝ) * ∫ x in Set.univ, particle l T 2 x = 1/24 at hp
    simpa using hp
  exact ⟨hm,hc,hz.density,by rw [hm,hz.density]; norm_num⟩

#print axioms equilibrium_exists
#print axioms values
#print axioms masses
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.TwoStrings
end
