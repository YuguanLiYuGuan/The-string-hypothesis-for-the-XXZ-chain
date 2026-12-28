import XXZ.Paper93BHQFinal
import XXZ.Paper93BHSJoint
import XXZ.Paper93BHQGroup

noncomputable section
open Complex Polynomial Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.HQ
open Step33 Step34 Step37 Step37.FcWronskian Step61.Site Step61.Site.Fusion Step65.Det
variable {n : ℕ} {P : Formula n}

theorem coefficient_joint (hn : 1 ≤ n) (hP : UnscaledRead P)
    (he : ∀ z, Pivots n z → ∀ θ, Eligible P z θ)
    (j : ℕ) : AnalyticOnNhd ℂ (coefficient P j) Set.univ := by
  rcases lt_trichotomy j n with h|rfl|h
  · rw [show coefficient P j = _ from low P ⟨j,h⟩]
    exact HS.joint_Q hn hP he _
  · rw [leading]
    exact analyticOnNhd_const
  · rw [high P h]
    exact analyticOnNhd_const

theorem full_Q (hn : 1 ≤ n) :
    ∃ P : Formula n, UnscaledRead P ∧
      (∀ θ : FcSite n, ∀ j : Fin n, ∀ z,
        (fun w => recovered P (w,θ) (.inl j)) =ᶠ[𝓝[≠] z] HS.first P θ j) ∧
      coefficient P n = (fun _ => 1) ∧
      (∀ j : ℕ, AnalyticOnNhd ℂ (coefficient P j) Set.univ) ∧
      (∀ j : ℕ, ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) →
        ∀ z : ℂ, |z.re| ≤ 1/(256*n) →
          ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (coefficient P j (z,θ))‖ ≤ Real.exp (279*n)) ∧
      (∀ α : ℂ, α.re = 0 → ∀ r : ℂ,
        (evaluate n n 1 (fun j => HS.first P 0 j α) r).det = 0 →
        ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2) ∧
      (∀ α : ℂ, α.re = 0 → ∀ v : Word n → ℂ, v ≠ 0 → ∀ a : Fin n → ℂ,
        (∀ j, HS.first P 0 j α *ᵥ v = a j • v) →
        ∀ r : ℂ, (input n 1 a).IsRoot r → ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2) := by
  obtain ⟨P,hP,he,hg,hl,hs,hd,hr⟩ := alg_Q hn
  exact ⟨P,hP,hg,hl,coefficient_joint hn hP he,fun j θ hθ => (hs j θ hθ).2,hd,hr⟩

theorem actual_group (m : ℕ) (hm : 2 ≤ m) :
    ∃ c : ℕ, ∀ n d : ℕ, 1 ≤ n → d.Coprime m →
      ∃ (O : Mat n) (H : ℂ → FcMat n) (A B : Word n → ℂ → ℂ[X])
        (τ : Word n → ℂ → ℂ → ℂ), Homogeneous n m d O H A B τ ∧
      ∃ R f P, CT.Realized A τ m d R f P ∧ CT.Attached A B m d R f P ∧
        ∀ i : Word n, ∀ z, (f i).IsRoot z → ‖z‖ ≤ (2*(n:ℝ))^c := by
  obtain ⟨c,hc⟩ := homogeneous_group m hm
  refine ⟨c,?_⟩
  intro n d hn hd
  obtain ⟨O,H,A,B,τ,h⟩ := homogeneous_all n hm hd
  exact ⟨O,H,A,B,τ,h,hc hn hd h⟩

end XXZ.Paper93B.HQ
