import AFYCounts
import ReadDet

set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1300000

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.TwoStrings
open Main Lines Lim Axis Inv Seg LinesAxis Six
open scoped LogQuad

open scoped Matrix
variable {J f : ℝ} {e : Boundary} (B : ∀ n, JointBasis J f 1 e n)
  {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit}
  {P : ∀ n, Measure (Spins (n+2))} {l T : ℕ → ℝ → ℝ}

/-- The full law is uniform on all basis vectors, irrespective of degeneracies. -/
theorem uniform (n : ℕ) (U : Set (Spins (n+2))) :
    ((B n).gibbs 0 0).real U = (U.ncard : ℝ) / 2^(n+2) := by
  rw [JointBasis.gibbs_eq, Chain.law_zero]

/-- All root lists and centres use the same basis vectors. The probability
    assertions concern the very same family S of disjoint strings. -/
def Result (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit)
    (P : ∀ n, Measure (Spins (n+2))) (l T : ℕ → ℝ → ℝ) (h : ℕ → ℝ) : Prop :=
  ∃ S : ∀ n i, StringsAt (e.r * (B n).minority i),
    DeterministicStrings rational P (e.conv J false 0) w (fun j : ℕ => j) angle (particle l T)
      (fun n i => posAxis rational (e.conv J false fun _ => (B n).M i) (n+2) (rational.Q (w n i))) h S ∧
    Tendsto (fun n => P n {i | ¬ PairsNear (e.conv J false 0) (w n i) (S n i)
      (Real.exp (-h (n+2)))}) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {i | ε ≤ |(count (S n i) : ℝ) / (n+2 : ℕ) - 1/24|}) atTop (𝓝 0) ∧
      Tendsto (fun n => P n {i | ε ≤ |((B n).minority i : ℝ) / (n+2 : ℕ) - 1/2|}) atTop (𝓝 0) ∧
      Tendsto (fun n => P n {i | ε ≤ |2 * (count (S n i) : ℝ) / (B n).minority i - 1/6|}) atTop (𝓝 0)

/-- For either ensemble at zero inverse temperature, all joint bases and all
    attached lists of Baxter roots satisfying the transformed convention. -/
theorem selected (hJ : J ≠ 0) (hw : ∀ n, RootsZ 0 rational (neg:=false) (Δ:=1) (B n) (w n))
    (he : Equilibrium l T) (hp : P ∈ Laws B 0 0 (1/2)) {h : ℕ → ℝ}
    (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) :
    Result B w P l T h := by
  obtain ⟨l',T',hl,hT,el,eT⟩ := Main.family_line he.nonlinear he.linear
  have hz : HasDerivAt (fun z => pressureP sLin aLin 1 0 (l' z 0)) (1/2 - 1/2) 0 :=
    (half_filling 1 0).congr_of_eventuallyEq (.of_forall fun z => (pressP_isotropic hl 0 z).symm)
  obtain ⟨_,_,h0⟩ := Six.theorem_6_isotropic hl hT hJ (neg:=false) B hw
    (by norm_num) le_rfl hz (ρ:=particle l T) (fun j x => by rw [el,eT]; rfl)
  obtain ⟨S',hs',_⟩ := (h0 P hp).1 h hh hh'
  have hρ : ∀ j x, particle l T j x = T j x / (1 + Real.exp (l j x)) := fun _ _ => rfl
  have hm := ((Main.field_isotropic hl hT 0 (ν:=1/2) (by norm_num) le_rfl).2 0 le_rfl hz).1
  rw [el,eT] at hm
  simp only [Main.sub_hole hρ] at hm
  obtain ⟨S,hs,_⟩ := hs'.deterministic
    (Regime.inner_line rfl rfl rfl _ (Main.dens_isotropic he.nonlinear he.linear hρ)
      (Main.even_isotropic he.nonlinear he.linear hρ) (Main.sum_from_one hm))
    (root_number B hJ hp)
  exact ⟨S,hs,physical hs.toStrongStrings,fun ε hε =>
    ⟨count_limit he hs.cover ε hε,minority_limit_law B hJ hp ε hε,
     fraction_limit B hJ hp he hs.cover ε hε⟩⟩

/-- A given orthonormal basis of simultaneous eigenvectors of the Hamiltonian,
    number operator and transfer matrices admits a list of roots as above. -/
theorem own_basis
    (h : ∀ n i, ∃ F : ℂ → ℂ, ∀ u, tauZ 0 (Complex.I * (1:ℝ)) (n+2) u (e.unit J) *ᵥ
      (B n).ψ i = F u • (B n).ψ i) :
    ∃ w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit,
      ∀ n, RootsZ 0 rational (neg:=false) (Δ:=1) (B n) (w n) := by
  choose r hr using fun n => roots_own_isotropic (B n) (h n)
  exact ⟨r,hr⟩

/-- Introduction, final paragraph. The chain itself supplies admissible data.
    The estimate applies to every such choice, with deviation exp(-√L). -/
theorem introduction {J : ℝ} (hJ : J ≠ 0) (f : ℝ) (e : Boundary) :
    (∃ (B : ∀ n, JointBasis J f 1 e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit),
      ∀ n, RootsZ 0 rational (neg:=false) (Δ:=1) (B n) (w n)) ∧
    ∃ l T, Equilibrium l T ∧ (∫ x, particle l T 2 x) = 1/24 ∧
      densityTBA volume (holes l T) T = 1/2 ∧
      2 * (∫ x, particle l T 2 x) / densityTBA volume (holes l T) T = 1/6 ∧
      ∀ (B : ∀ n, JointBasis J f 1 e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit),
        (∀ n, RootsZ 0 rational (neg:=false) (Δ:=1) (B n) (w n)) →
          ∀ P ∈ Laws B 0 0 (1/2), Result B w P l T (fun L => √(L:ℝ)) := by
  obtain ⟨l,T,he⟩ := equilibrium_exists
  obtain ⟨hm,_,hd,hf⟩ := masses he
  exact ⟨LinesAxis.exists_roots_isotropic hJ f false e, l,T,he,hm,hd,hf,
    fun B _ hw _ hp => selected B hJ hw he hp sqrt_scale.1 sqrt_scale.2⟩

#print axioms uniform
#print axioms selected
#print axioms own_basis
#print axioms introduction
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.TwoStrings
end
