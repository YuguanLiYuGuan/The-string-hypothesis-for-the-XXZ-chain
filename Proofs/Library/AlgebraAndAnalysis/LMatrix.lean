import XXZ.Paper93BLFrame
import XXZ.Paper93BLIdentify
import XXZ.Paper93BLShortFrame

/-! The complete ordered-site spectral correspondence for the germs
through the homogeneous point. In particular no extra hypothesis on
the roots or discriminant of the moving site polynomial is used. -/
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

def OrderedSpectrum (P : Formula n) (m : ℕ) (e : ℂ → ℂ)
    (v : Word n → SiteVariables n → Values n 0) : Prop :=
  ∀ᶠ p in 𝓝 (0 : ℂ × FcSite n),
    (∃ W : FcMat n, IsUnit W.det ∧ ∀ j, operators P m e p j * W =
      W * diagonal (fun i => v i (inputs n p) j)) ∧
    ∀ y, H.IsLine (operators P m e p) y ↔ ∃! i, v i (inputs n p) = y

theorem ordered_spectrum (h : Homogeneous n m d U W A B τ)
    (hr : UnscaledRead P) (hel : H.Defined P)
    (hm : 2 ≤ m) (hd : d.Coprime m) (h₀ : 0 < d) (h₁ : d < m)
    (he₀ : e 0 = angle d m) (he : AnalyticAt ℂ e 0)
    (her : ∀ᶠ t in 𝓝 0, δ m (e t) = t)
    (hv : ∀ i, JointLine n (A i) (B i) e (v i))
    (ha : Exhaustive e v) :
    OrderedSpectrum P m e v := by
  have hl (i : Word n) : ∀ᶠ p in 𝓝 (0 : ℂ × FcSite n),
      H.IsLine (operators P m e p) (v i (inputs n p)) := by
    obtain ⟨χ,hχ,hχ₀,hχ'⟩ := all_germs h hr hel hm hd h₀ h₁ he₀ he i
    have heq := identify_family hr hel hm hd he₀ he her hv ha i hχ hχ₀ hχ'
    filter_upwards [heq,hχ'] with z hz hline
    rw [hz]
    exact hline
  have ht := (inputs_at n 0).continuousAt.tendsto
  rw [inputs_zero] at ht
  filter_upwards [eventually_all.mpr hl,ht.eventually ha] with p hp hp'
  obtain ⟨Z,hz,heq⟩ := line_frame hp'.1 hp
  refine ⟨⟨Z,hz,heq⟩,fun y => ?_⟩
  constructor
  · rintro ⟨r,hne,hr'⟩
    obtain ⟨i,hi⟩ := HR.diagonal_member hz heq hne hr'
    exact ⟨i,hi.symm,fun j hj => hp'.1 (hj.trans hi)⟩
  · rintro ⟨i,rfl,_⟩
    exact hp i

/-- Theorem 3.1(i) around the homogeneous base. Numeric positive-site
configurations far from that base are not covered by this local theorem. -/
theorem homogeneous_spectrum (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m)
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
      ∀ P : Formula n, UnscaledRead P → H.Defined P → OrderedSpectrum P m e v := by
  obtain ⟨O,W,A,B,τ,e,v,h,hi,heq,he₀,he,her,hel,hv,ha⟩ := exhaustive_chart hn hm hd h₀ h₁
  exact ⟨O,W,A,B,τ,e,v,h,hi,heq,he₀,he,her,hel,hv,ha,H.choose_read n,
    fun _ hr hel' => ordered_spectrum h hr hel' hm hd h₀ h₁ he₀ he her hv ha⟩

end XXZ.Paper93B.Centre
