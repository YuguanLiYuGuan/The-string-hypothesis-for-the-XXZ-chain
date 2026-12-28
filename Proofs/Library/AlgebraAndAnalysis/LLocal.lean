import XXZ.Paper93BLCleared
import XXZ.Paper93BLLines

/-! Theorem 3.1, parts (i)–(ii), around the homogeneous base.
The determinant in the original coordinates in part (iii) is separate. -/
noncomputable section
open Polynomial Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 Step37.FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Site Step65.Det Step65.Station
variable {n m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {U : Mat n} {W : ℂ → FcMat n}
    {P : Formula n} {e : ℂ → ℂ} {v : Word n → SiteVariables n → Values n 0}
set_option maxHeartbeats 1500000
open Step65.Orbits

def SimpleLines (P : Formula n) (m : ℕ) (e : ℂ → ℂ)
    (v : Word n → SiteVariables n → Values n 0) : Prop :=
  ∀ᶠ p in 𝓝 (0 : ℂ × FcSite n), ∃ Z : FcMat n, IsUnit Z.det ∧
    (∀ j, operators P m e p j * Z = Z * diagonal (fun i => v i (inputs n p) j)) ∧
    ∀ i (r : Word n → ℂ), (∀ j, operators P m e p j *ᵥ r = v i (inputs n p) j • r) →
      ∃ c : ℂ, r = c • Z.col i

theorem simple_lines (ha : Exhaustive e v) (hs : OrderedSpectrum P m e v) :
    SimpleLines P m e v := by
  have ht := (inputs_at n 0).continuousAt.tendsto
  rw [inputs_zero] at ht
  filter_upwards [hs, ht.eventually ha] with p hz hp
  obtain ⟨Z,hu,he⟩ := hz.1
  exact ⟨Z,hu,he,column_unique hp.1 hu he⟩

/-- No site genericity assumption. On the divisor we assert the scaled
equation for these branches, not simplicity of the cleared equation. -/
theorem homogeneous_case (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (h₀ : 0 < d) (h₁ : d < m) :
    ∃ (O : Mat n) (W : ℂ → FcMat n) (A B : Word n → ℂ → ℂ[X])
      (τ : Word n → ℂ → ℂ → ℂ) (e : ℂ → ℂ) (v : Word n → SiteVariables n → Values n 0),
      Homogeneous n m d O W A B τ ∧
      Function.Injective (fun i => A i (angle d m)) ∧
      Set.range (fun i => (A i (angle d m),B i (angle d m))) = equationValues n m d hm hd ∧
      e 0 = angle d m ∧ AnalyticAt ℂ e 0 ∧
      (∀ᶠ t in 𝓝 0, δ m (e t) = t) ∧ (∀ᶠ z in 𝓝 (angle d m), e (δ m z) = z) ∧
      (∀ i, JointLine n (A i) (B i) e (v i)) ∧ Exhaustive e v ∧
      (∃ P : Formula n, UnscaledRead P ∧ H.Defined P) ∧
      (∀ᶠ z in 𝓝 (0 : SiteVariables n), ∀ i,
        Nodes.scaled m (2 * Complex.cosh (e z.1)) (v i z) = z.1 • z.2) ∧
      ∀ P : Formula n, UnscaledRead P → H.Defined P →
        OrderedSpectrum P m e v ∧ SimpleLines P m e v := by
  obtain ⟨O,W,A,B,τ,e,v,h,hi,heq,he₀,he,her,hel,hv,ha,hex,hs⟩ :=
    homogeneous_spectrum hn hm hd h₀ h₁
  exact ⟨O,W,A,B,τ,e,v,h,hi,heq,he₀,he,her,hel,hv,ha,hex,
    eventually_all.mpr (fun i => cleared_near hm hd he₀ he her (hv i)),
    fun P hr hel' => ⟨hs P hr hel',simple_lines ha (hs P hr hel')⟩⟩

end XXZ.Paper93B.Centre
