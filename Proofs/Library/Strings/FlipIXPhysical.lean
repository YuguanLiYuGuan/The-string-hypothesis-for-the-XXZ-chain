import StringsIX.FlipIXLift
import AnnalsGibbs.EModelVII

/-! Complete finite spin sectors for negative anisotropy. The scalar D
is the positive magnitude of the original anisotropy. The fields g,k
are in physical site order, so k enters the outer boundary. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
open Matrix Complex Finset Step33.WallCount Gibbs.Bond.FlipIX
open scoped ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 380000
variable {L M : ℕ} {z Ω : ℂ} {l : List (Fin L)}

open Gibbs Gibbs.Bond Energy
variable {D : ℝ}
abbrev Frame (L M : ℕ) := SectorBasis (Sector L M) L M

def Joint (M : ℕ) (T : ℂ → Product.Physical L)
    (P : (ℂ → ℂ) → Equation (Fin (M+1))) (Δ g k φ : ℝ) (per : Bool) : Prop :=
  ∃ (B : Frame L M) (τ : Sector L M → ℂ → ℂ) (E : Sector L M → ℝ),
    (∀ i,
      (∀ u, T u *ᵥ vector B i = τ i u • vector B i) ∧
      (reduced Δ g k φ per L *ᵥ vector B i = (E i:ℂ) • vector B i) ∧
      (∀ u, AnalyticAt ℂ (τ i) u) ∧ ∃ q, (P (τ i)).RealSolution q) ∧
    (∀ b μ : ℝ, lineLaw B (exponent b μ Δ g k φ per L) =
      boltzmann (fun i => -b * E i)) ∧
    ∀ J h : ℝ, J ≠ 0 → ∀ i,
      hamiltonian J h (g*J) (k*J) Δ φ per L *ᵥ vector B i =
        ((-(J/2)*E i + h*((M:ℝ)-L/2):ℝ):ℂ) • vector B i

theorem joint_of_lines {T : ℂ → Product.Physical L}
    {P : (ℂ → ℂ) → Equation (Fin (M+1))} {Δ g k φ : ℝ} {per : Bool}
    (B : Frame L M) (τ : Sector L M → ℂ → ℂ)
    (he : ∀ i, (∀ u, T u *ᵥ vector B i = τ i u • vector B i) ∧
      (∃ E : ℝ, reduced Δ g k φ per L *ᵥ vector B i = (E:ℂ) • vector B i) ∧
      (∀ u, AnalyticAt ℂ (τ i) u) ∧ ∃ q, (P (τ i)).RealSolution q) :
    Joint M T P Δ g k φ per := by
  choose E hE using fun i => (he i).2.1
  refine ⟨B,τ,E,fun i => ⟨(he i).1,hE i,(he i).2.2⟩,?_,?_⟩
  · intro b μ
    refine Eq.trans ?_ (boltzmann_shift (fun i => -b * E i) (μ*((M:ℝ)-L/2)))
    exact lineLaw_eq B _ _ fun i => sector_gibbs_action b μ Δ g k φ per B i (E i) (hE i)
  intro J h hJ i
  exact actual_action J h (g*J) (k*J) Δ φ per hJ B i _ (by
    rw [mul_div_cancel_right₀ _ hJ,mul_div_cancel_right₀ _ hJ]
    exact hE i)

def omegaShift (D : ℝ) : ℂ := if D < 1 then Real.pi*I else Real.pi

def eta (D : ℝ) : ℂ := omegaShift D - I*Energy.angle D

theorem period_of_ne (hne : D ≠ 1) :
    Period (Energy.scale D) (omegaShift D) ∧ physicalScale (omegaShift D) := by
  rcases lt_or_gt_of_ne hne with h|h
  · simp only [Energy.scale,omegaShift,ite_eq_left h]
    exact ⟨hyperbolic,hyperbolicScale⟩
  simp only [Energy.scale,omegaShift,ite_eq_right h.not_gt,ite_eq_left h]
  exact ⟨trigonometric,trigonometricScale⟩

theorem physical_negative (hD : 0 ≤ D) (hne : D ≠ 1) :
    s (Energy.scale D) (eta D) ≠ 0 ∧ c (Energy.scale D) (eta D) = -(D:ℂ) := by
  have he := (period_of_ne hne).1
  rw [eta,he.reflect_s,he.reflect_c,(physical hD).2.2.2]
  exact ⟨(physical hD).2.2.1,rfl⟩

theorem reduced_open (Δ g k φ ψ : ℝ) (L : ℕ) :
    reduced Δ g k φ false L = reduced Δ g k ψ false L := by
  simp [reduced,dimensionless,hamiltonian,endEnergy]

theorem negative_periodic (M : ℕ) (hL : 2 ≤ L) (hD : 0 ≤ D) (hne : D ≠ 1) (φ : ℝ) :
    Joint M (fun u => spinMatrix (perFull (down L) (Energy.scale D) (eta D) (twist φ) u))
      (fun τ => Q.periodic L M (s (Energy.scale D)) (c (Energy.scale D)) τ (eta D) (twist φ))
      (-D) 0 0 φ true := by
  obtain ⟨h,hΩ⟩ := period_of_ne hne
  obtain ⟨B,τ,_,hb⟩ := Energy.periodic_basis M hL hD (φ+Real.pi*L)
  refine joint_of_lines (turned B) (fun i => perEigen M (τ i)) ?_
  intro i
  obtain ⟨_,he,⟨E,hE⟩,ha,q,_,_,hq⟩ := hb i
  have ht := h.periodic_line B hΩ (η := I*Energy.angle D) (τ := τ i) (φ := φ) (q := q) i he hq
  refine ⟨ht.1,⟨-E,?_⟩,?_,_,ht.2⟩
  · simpa only [neg_zero] using turned_energy B (φ := φ) (E := E) i hE
  intro u
  change AnalyticAt ℂ (fun x => (-1:ℂ)^M * τ i (-x)) u
  exact analyticAt_const.mul ((ha (-u)).comp analyticAt_id.neg)

theorem negative_open (M : ℕ) (hL : 2 ≤ L) (hD : 0 ≤ D) (hne : D ≠ 1) (g k : ℝ) :
    let z := Energy.scale D
    Joint M (fun u => spinMatrix (opFull (down L) z (eta D)
         (coefficient z (eta D) k) (coefficient z (eta D) g) u))
      (fun τ => Q.openEnds L M (s z) (c z) τ (eta D) k g) (-D) g k 0 false := by
  obtain ⟨h,hΩ⟩ := period_of_ne hne
  obtain ⟨B,τ,_,hb⟩ := Energy.open_basis M hL hD (-k) (-g)
  refine joint_of_lines (turned B) (fun i => openEigen (τ i)) ?_
  intro i
  obtain ⟨_,he,⟨E,hE⟩,ha,q,hq⟩ := hb i
  have ht := h.open_line B hΩ (η := I*Energy.angle D) (g := -k) (k := -g) (τ := τ i)
    (q := q) (l := down L) i (Or.inl rfl) he hq
  simp only [neg_neg] at ht
  refine ⟨ht.1,⟨-E,?_⟩,?_,_,ht.2⟩
  · rw [reduced_open D (-g) (-k) 0 (0+Real.pi*L)] at hE
    simpa only [neg_neg] using turned_energy B (φ := 0) (E := E) i hE
  intro u
  change AnalyticAt ℂ (fun x => -τ i (-x)) u
  exact ((ha (-u)).comp analyticAt_id.neg).neg

#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.joint_of_lines
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.period_of_ne
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.physical_negative
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.reduced_open
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.negative_periodic
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.negative_open
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
end
