import AFOSixArcs

/-! At the terminal pair both origins must be treated. The second arc
has the complementary length v and follows from the last interchange. -/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Original.AF
open Lim Seg Plane Ang Ang.Tie Har Trunc
open Axis (Cyl VC mC)
variable {α : ℝ} {Λ : ℕ∞}

section Rows
variable {J : ℕ} (hJ : Complete α J) (b : ℝ) {z : ℝ} (z0 : z ≤ 0) {μ : Measure Cyl} [IsFiniteMeasure μ]
  (hμ : μ.map reflCyl = μ)
  (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ J → DRow α (Ang.hE J α b z) μ r)
  {G : ℝ → ℝ → Prop} {D : ℝ → ℕ → ℝ → ℝ} (hD : ∀ n, DV α μ univ G n D)
include hJ z0 hμ hR hD


theorem terminal {q : ℂ × ℕ × ℕ} (hq : q ∈ lastArcs α J) :
    StrictOnArc (fun _ => univ) D q := by
  have hL := hJ.isLen
  have hU : ∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ J → offG α r ∈ (univ : Set ℝ) := fun _ _ => mem_univ _
  have hU' : ∀ r : ℕ, 1 ≤ r → ((r+1:ℕ):ℕ∞) ≤ J →
      -((row α r).σ * (row α r).A) ∈ (univ : Set ℝ) := fun _ _ _ => mem_univ _
  have hA : (row α J).A = (row α J).c := sub_eq_zero.mp hJ.d_last
  obtain ⟨⟨nu, hu⟩, ⟨nv, hv⟩⟩ := steps_uv (hJ.toAdm.inv J le_rfl)
  let p : ℝ := (row α J).σ * (row α J).A - 2
  let p' : ℝ := p + 2 * (row α J).u * α
  have hpu : p' = -((row α J).σ * (row α J).c) + 2 * (nu-1 : ℤ) := by
    unfold p' p; push_cast; rw [← hA]; linear_combination 2 * hu
  have hpv : p' + 2 * (row α J).v * α =
      (row α J).σ * (row α J).A + 2 * (nu-1+nv : ℤ) := by
    rw [hpu,hA]; push_cast; linear_combination 2 * hv
  have hV : ∀ a : ℝ, ∀ i : ℕ, ∀ x : ℝ, x ≠ 0 →
      (∃ m : ℤ, a + 2*i*α = -((row α J).σ * (row α J).c) + 2*m) →
      ∀ k : ℕ, i < k → k < i+(row α J).v →
      D a k x < min (D a i x) (D a (i+(row α J).v) x) := by
    rintro a i x hx ⟨m,hm⟩
    apply AF.reindex hL b z0 hμ hR hD hU hU' (mem_univ a) le_rfl hx
    rcases switch_inv hJ.le_half hJ.one_le with h | ⟨r, hr, hv', hc, -⟩
    · exact .inl h
    have h : ((r+1:ℕ):ℕ∞) ≤ J := Nat.cast_le.mpr hr.le
    obtain ⟨m₀, -, -, -, g₀, -⟩ := steps_tie hL h
    obtain ⟨hc',hσ⟩ := hc J hr le_rfl
    exact .inr ⟨r, h, hv', m - m₀, by rw [hm,g₀,dG_next,hσ,hc']; push_cast; ring⟩
  have ta : (lastTau α J).im = π * (p+1) := by simp [lastTau,p,tU]; ring
  have tb : (lastTauV α J).im = π * (p'+1) := by simp [lastTauV,p',p,tU]; ring
  refine ⟨(lastArcs_spec hJ hq).1, ?_⟩
  simp only [lastArcs, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp only
  · refine ⟨p, ta, _, mem_univ _, le_rfl, fun x hx => ?_⟩
    simpa only [zero_add] using AF.middle hL b z0 hμ hR hD hU hU' (i := 0) (mem_univ p)
      le_rfl hJ.one_le le_rfl hx ⟨-1, by simp [p]; ring⟩
  · exact ⟨p, ta, _, mem_univ _, le_rfl, fun x hx => hV p _ x hx ⟨nu-1, hpu⟩⟩
  · refine ⟨p', tb, _, mem_univ _, le_rfl, fun x hx => ?_⟩
    simpa only [zero_add] using hV p' 0 x hx ⟨nu-1, by simpa using hpu⟩
  · exact ⟨p', tb, _, mem_univ _, le_rfl, fun x hx =>
      AF.middle hL b z0 hμ hR hD hU hU' (mem_univ p') le_rfl hJ.one_le le_rfl hx ⟨nu-1+nv, hpv⟩⟩
end Rows

#print axioms AF.terminal
end XXZ.AnnalsGibbs.TBA.Original.AF
