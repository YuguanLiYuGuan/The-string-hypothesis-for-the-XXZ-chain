import StringsIX.ProbIXSource
import StringsIX.ProbIXCompact
import StringsIX.ProbIXProduct

/-! Apply the concentration criterion to the empirical measures. The
sector restriction fixes the total mass. The origin at chain length zero
is excluded from each deterministic sequence. -/
noncomputable section
namespace XXZ.StringsIX.ProbIX
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 250000


open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Inversion XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.AnnalsGibbs.Q.Generic
open scoped Classical

abbrev Lines (m : ℕ → ℕ) := fun n => Sector n (m n)
abbrev Sample (m : ℕ → ℕ) := Sigma (Lines m)

variable {m : ℕ → ℕ} {μ : Measures m} {c : ℝ}

def weights (hm : ∀ n, m n ≤ n) (E : ∀ n, Sector n (m n) → ℝ) : Prob.Weights (Lines m) where
  p n := Gibbs.boltzmann (E n)
  pos n := Gibbs.boltzmann_nonneg (E n)
  total := Eventually.of_forall fun n => by
    let := sector_index_nonempty (hm n)
    exact Gibbs.sum_boltzmann (E n)

def RootMass (μ : Measures m) : Prop :=
  ∀ n, 0 < n → ∀ i, IsFiniteMeasure (μ n i) ∧ (μ n i).real univ = (m n:ℝ) / n

theorem mass_of_family {K : ℂ → Point → ℝ} {D : Equations m}
    {q : ∀ n, Coeff n (m n)} {d : ℕ} (h : Family d K D q μ) : RootMass μ :=
  fun n hn i => ⟨(h.potential n hn i).1,(h.potential n hn i).2.1⟩

theorem mass_of_sine {α φ : ℝ} {τ : Ends.Values m} {q : ∀ n, Coeff n (m n)}
    (h : SineMeasures α φ τ q μ) : RootMass μ :=
  fun n hn i => ⟨(h n hn i).2.1,(h n hn i).2.2.1⟩

def observed (μ : Measures m) (y : Sample m) :=
  if 0 < y.1 then μ y.1 y.2 else 0

theorem RootMass.finite (h : RootMass μ) (y : Sample m) : IsFiniteMeasure (observed μ y) := by
  unfold observed
  split_ifs with hy
  · exact (h _ hy _).1
  infer_instance

theorem RootMass.along (h : RootMass μ)
    (hc : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c)) :
    MassAlong Sigma.fst (observed μ) c := by
  intro b hb
  apply (hc.comp hb.tendsto_atTop).congr'
  filter_upwards [hb.tendsto_atTop.eventually_gt_atTop 0] with n hn
  change (m (b n).1:ℝ) / (b n).1 = (observed μ (b n)).real univ
  unfold observed
  change 0 < (b n).1 at hn
  rw [ite_eq_left hn,(h _ hn _).2]

def rootLaw (hr : RootMass μ) := sources (observed μ) hr.finite

theorem rootLaw_eq (hr : RootMass μ) (n : ℕ) (hn : 0 < n) (i : Sector n (m n)) :
    rootLaw hr ⟨n,i⟩ = onSphere (μ n i) (hr n hn i).1 := by
  have h : observed μ ⟨n,i⟩ = μ n i := ite_eq_left hn
  apply Subtype.ext
  exact congrArg (fun s : Measure Point => s.map coordinate) h

variable {J I : Type} {F : J → Sample m → Set ℂ} {U : Set ℂ}
    {w : Prob.Weights (Lines m)} {G : ℕ → Sample m → ℂ → ℂ}
    {K : ℂ → Point → ℝ} {H : ℂ → ℂ → Point → ℝ} {R : ℂ → ℂ} {α : ℝ}

def TestedLimit (hr : RootMass μ) (F : J → Sample m → Set ℂ)
    (U : Set ℂ) (G : ℕ → Sample m → ℂ → ℂ) (c : ℝ)
    (K : ℂ → Point → ℝ) (H : ℂ → ℂ → Point → ℝ)
    (v : I → ℂ) (u : I → ℕ → ℂ) (a : I → ℂ) (ρ : SphereMeasure) : Prop :=
  Laplace.mass ρ = c ∧ ∃ b : ℕ → Sample m, StrictMono (Sigma.fst ∘ b) ∧
    (∀ n, 0 < (b n).1) ∧ Passes volume F b ∧ Decay U G b ∧
    Tendsto (rootLaw hr ∘ b) atTop (𝓝 ρ) ∧
    SobolevLimit K H (fun n => μ (b n).1 (b n).2) ρ ∧
    Fields K H (fun n => μ (b n).1 (b n).2) ρ v (fun i => u i ∘ Sigma.fst ∘ b) a

theorem tested {B : (ℕ × ℕ × ℕ) → Sample m → Set ℂ}
    (hr : RootMass μ) (hB : ∀ b, Passes volume B b → Decay U G b)
    {v : I → ℂ} {u : I → ℕ → ℂ} {a : I → ℂ} {ρ : SphereMeasure}
    (h : Witness Sigma.fst (Sum.elim F B) (observed μ) hr.finite c K H v u a ρ) :
    TestedLimit hr F U G c K H v u a ρ := by
  obtain ⟨hz,b,hb,hp,ht,hw,hs,hf⟩ := h
  have hl : Passes volume F b := by
    filter_upwards [ht] with x hx j
    exact hx (Sum.inl j)
  have hd : Passes volume B b := by
    filter_upwards [ht] with x hx j
    exact hx (Sum.inr j)
  have he : observed μ ∘ b = fun n => μ (b n).1 (b n).2 := by
    funext n
    exact ite_eq_left (hp n)
  rw [he] at hs hf
  exact ⟨hz,b,hb,hp,hl,hB b hd,hw,hs,hf⟩

/-- The terms of the sum are exactly the Gibbs masses of all lines
whose empirical measure lies in the prescribed open neighborhood. -/
def Convergence (w : Prob.Weights (Lines m)) (hr : RootMass μ)
    (U : Set ℂ) (G : ℕ → Sample m → ℂ → ℂ) (c : ℝ)
    (K : ℂ → Point → ℝ) (H : ℂ → ℂ → Point → ℝ) : Prop :=
  ∀ {J I : Type} [Countable J] [Countable I] (F : J → Sample m → Set ℂ),
    Small (Prob.large w) volume F → ∀ (v : I → ℂ) (u : I → ℕ → ℂ) (a : I → ℂ),
    (∀ i, Tendsto (u i) atTop (𝓝 (a i))) →
    (∀ ρ ν, TestedLimit hr F U G c K H v u a ρ → TestedLimit hr F U G c K H v u a ν →
      SamePotential K ρ ν) →
    ∃ ρ, TestedLimit hr F U G c K H v u a ρ ∧ Tendsto (rootLaw hr) (Prob.large w) (𝓝 ρ) ∧
      ∀ A, IsOpen A → ρ ∈ A →
        Tendsto (fun n => ∑ i, if rootLaw hr ⟨n,i⟩ ∈ A then w.p n i else 0) atTop (𝓝 1)

theorem convergence (hr : RootMass μ) (hc : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c))
    (h : Comparison w U G) (hk : Formula K R α) (hs : Sobolev K H) :
    Convergence w hr U G c K H := by
  intro J I _ _ F hf v u a hu he
  obtain ⟨B,hb,hB⟩ := h.tests
  have hf' : Small (Prob.large w) volume (Sum.elim F B) := by
    rintro (j|k)
    · exact hf j
    exact hb k
  obtain ⟨ρ,hρ,ht⟩ := weak_probability (Prob.length w) hf' hk hs hr.finite (hr.along hc)
    v hu (fun ρ ν hρ hν => he ρ ν (tested hr hB hρ) (tested hr hB hν))
  exact ⟨ρ,tested hr hB hρ,ht,fun A ho ha => success_probability w ht (ho.mem_nhds ha)⟩

#print axioms XXZ.StringsIX.ProbIX.mass_of_family
#print axioms XXZ.StringsIX.ProbIX.mass_of_sine
#print axioms XXZ.StringsIX.ProbIX.RootMass.finite
#print axioms XXZ.StringsIX.ProbIX.RootMass.along
#print axioms XXZ.StringsIX.ProbIX.rootLaw_eq
#print axioms XXZ.StringsIX.ProbIX.tested
#print axioms XXZ.StringsIX.ProbIX.convergence
end XXZ.StringsIX.ProbIX
end
