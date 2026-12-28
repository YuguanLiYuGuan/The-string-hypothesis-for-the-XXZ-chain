import AnnalsGibbs.ClaudeTBAGapB4
import AnnalsGibbs.ClaudeTBAGapB8
import AnnalsGibbs.ClaudeTBAGapB11
import AnnalsGibbs.ClaudeTBAGapB
import AnnalsGibbs.ClaudeTBASmoothPl
import AnnalsGibbs.ClaudeTBAGapD18
import AnnalsGibbs.ClaudeTBAPlaneX

/-!
Corollaries to Section 4.4 in the form of the text: the fixed points of the contraction are the solutions of (4.22)
(08_easyplane.tex:114-120), the inverse of I - 𝒦q on every L^p (123-128), linear uniqueness on an infinite table (441-445),
and the continuity of p, p_b, p_z in the anisotropy (451-454).
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical

namespace XXZ.AnnalsGibbs.TBA

namespace Plane
variable {α : ℝ} {J : ℕ}

/-- **The fixed points of the contraction are the solutions of the first equation of (4.22)** (08_easyplane.tex:114-120): with
Y = h - h⁰ in (L²)^J and g = 4πb sin a e₁ s_α, Y is fixed at the point x of row j exactly if (4.22) holds there. -/
theorem Phi_fixed_iff (h : Complete α J) {lam : ℝ} (h0 : 0 < lam) (b z : ℝ) {l : ℕ → ℝ → ℝ}
    (hY : ∀ i, 1 ≤ i → i ≤ J → MemLp (fun x => hP α z i (l i x) - (row α i).refH z) 2) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J)
    (x : ℝ) :
    Phi α z J lam (fun i x => if i = 1 then 4 * π * b * Real.sin (π * α) * sP α x else 0)
        (fun i x => hP α z i (l i x) - (row α i).refH z) j x = hP α z j (l j x) - (row α j).refH z ↔
      l j x = (if j = 1 then 4 * π * b * Real.sin (π * α) * sP α x else 0) + KP α J (fun i y => hP α z i (l i y)) j x := by
  have h3 := Phi_fixed (α := α) (z := z) (J := J) (g := fun i x => if i = 1 then 4 * π * b * Real.sin (π * α) * sP α x else 0)
    (Y := fun i x => hP α z i (l i x) - (row α i).refH z) h0 (l := l) h1 x rfl
  refine h3.trans ?_
  have hj : (j:ℕ∞) ≤ (J:ℕ∞) := by exact_mod_cast h2
  have hc : ∀ c : ℝ, LL fun _ => c := fun c => LL.of_bdd (BoundedContinuousFunction.const ℝ c)
  have hY' : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ (J:ℕ∞) → LL fun x => hP α z i (l i x) - (row α i).refH z := fun i a b =>
    LL.of_two (hY i a (by exact_mod_cast b))
  have h4 : KP α J (fun i y => hP α z i (l i y)) j x =
      KP α J (fun i y => hP α z i (l i y) - (row α i).refH z) j x + lP0 α z j := by
    have e1 := Smooth.lP0_solves h.pos h.le_half z h1 (h.isLen.eq_len ▸ hj) x
    rw [← h.isLen.eq_len] at e1
    have e2 : KP α J (fun i _ => hP α z i (lP0 α z i)) j x = KP α J (fun i _ => (row α i).refH z) j x :=
      KP_congr (fun i a _ y => hP_ref α z a) h1 hj x
    rw [e1, e2, ← KP_add h.isLen hY' (fun i _ _ => hc _) h1 hj x]
    exact KP_congr (fun i _ _ y => by ring) h1 hj x
  rw [h4]
  constructor <;> intro e <;> linarith

/-- **The inverse of I - 𝒦q on L^p** (08_easyplane.tex:123-128): on a finite table I - 𝒦q and I - 𝒦ᵀq, with the equilibrium
filling q, are bijections of L^p(ℝ)^J for every 1 ≤ p ≤ ∞, with one bound for the inverses; 𝒦ᵀ = Σ𝒦Σ is the operator of the
density equation. -/
theorem inverse_Lp (h : Complete α J) (b z : ℝ) : ∃ C : ℝ≥0, ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℕ → ℝ → ℝ,
    (∀ j, 1 ≤ j → j ≤ J → MemLp (f j) p) →
    (∃ u : ℕ → ℝ → ℝ,
      (∀ j, 1 ≤ j → j ≤ J → MemLp (u j) p ∧ ∀ x, u j x - KP α J (fun i y => qE α b z i y * u i y) j x = f j x) ∧
      (∀ B : ℝ≥0∞, (∀ j, 1 ≤ j → j ≤ J → eLpNorm (f j) p ≤ B) → ∀ j, 1 ≤ j → j ≤ J → eLpNorm (u j) p ≤ C * B) ∧
      ∀ u' : ℕ → ℝ → ℝ, (∀ j, 1 ≤ j → j ≤ J → MemLp (u' j) p ∧
        ∀ᵐ x, u' j x - KP α J (fun i y => qE α b z i y * u' i y) j x = f j x) → ∀ j, 1 ≤ j → j ≤ J → u' j =ᵐ[volume] u j) ∧
    ∃ u : ℕ → ℝ → ℝ,
      (∀ j, 1 ≤ j → j ≤ J → MemLp (u j) p ∧ ∀ x, u j x - KPt α J (fun i y => qE α b z i y * u i y) j x = f j x) ∧
      (∀ B : ℝ≥0∞, (∀ j, 1 ≤ j → j ≤ J → eLpNorm (f j) p ≤ B) → ∀ j, 1 ≤ j → j ≤ J → eLpNorm (u j) p ≤ C * B) ∧
      ∀ u' : ℕ → ℝ → ℝ, (∀ j, 1 ≤ j → j ≤ J → MemLp (u' j) p ∧
        ∀ᵐ x, u' j x - KPt α J (fun i y => qE α b z i y * u' i y) j x = f j x) → ∀ j, 1 ≤ j → j ≤ J → u' j =ᵐ[volume] u j := by
  obtain ⟨C, hC⟩ := resolvent_both h
  refine ⟨C, fun p hp f hf => ?_⟩
  obtain ⟨⟨u, h1, h2, h3⟩, ⟨T, k1, k2, k3⟩⟩ := hC (qE α b z) (equilibrium_filling α b z J) f
    fun j a1 a2 => LL.of_memLp hp (hf j a1 a2)
  -- a finite common bound for the norms of f
  obtain ⟨B, hB, hB'⟩ : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ j, 1 ≤ j → j ≤ J → eLpNorm (f j) p ≤ B := by
    refine ⟨∑ j ∈ Finset.range (J+1), if 1 ≤ j ∧ j ≤ J then eLpNorm (f j) p volume else 0, ?_, fun j a1 a2 => ?_⟩
    · refine ENNReal.sum_ne_top.2 fun j _ => ?_
      split_ifs with a
      · exact (hf j a.1 a.2).eLpNorm_ne_top
      · exact ENNReal.zero_ne_top
    · have := Finset.single_le_sum (f := fun j => if 1 ≤ j ∧ j ≤ J then eLpNorm (f j) p volume else 0)
        (fun i _ => bot_le) (Finset.mem_range.2 (Nat.lt_succ_of_le a2))
      simpa only [ite_eq_left (And.intro a1 a2)] using this
  have hfin : (C:ℝ≥0∞) * B < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top hB.lt_top
  refine ⟨⟨u, fun j a1 a2 => ⟨(h2 p hp B hB' j a1 a2).trans_lt hfin, fun x => ?_⟩, h2 p hp, fun u' hu => ?_⟩,
    ⟨T, fun j a1 a2 => ⟨(k2 p hp B hB' j a1 a2).trans_lt hfin, fun x => ?_⟩, k2 p hp, fun u' hu => ?_⟩⟩
  · rw [(h1 j a1 a2).2 x]; ring
  · refine h3 u' fun j a1 a2 => ⟨LL.of_memLp hp (hu j a1 a2).1, (hu j a1 a2).2.mono fun x hx => ?_⟩
    linarith
  · rw [(k1 j a1 a2).2 x]; ring
  · refine k3 u' fun j a1 a2 => ⟨LL.of_memLp hp (hu j a1 a2).1, (hu j a1 a2).2.mono fun x hx => ?_⟩
    linarith

/-- **Linear uniqueness** (08_easyplane.tex:441-445): the hole densities of two competitors with the same fillings agree, tested
against every bounded continuous ψ, since the bound 2j‖ψ‖_∞/u_t of `holes_rate` tends to zero along the run ends. -/
theorem Competitor.holes_eq (hL : IsLen α ⊤) {T ρ T' ρ' : ℕ → ℝ → ℝ} {τ τ' : ℝ → ℝ} (C : Competitor α ⊤ T ρ τ)
    (C' : Competitor α ⊤ T' ρ' τ') {q : ℕ → ℝ →ᵇ ℝ} (hq : ∀ i x, 0 ≤ q i x ∧ q i x ≤ 1)
    (hH : ∀ i, 1 ≤ i → holes ⊤ T ρ τ i =ᵐ[volume] fun x => q i x * T i x)
    (hH' : ∀ i, 1 ≤ i → holes ⊤ T' ρ' τ' i =ᵐ[volume] fun x => q i x * T' i x) {j : ℕ} (h1 : 1 ≤ j) (ψ : ℝ →ᵇ ℝ) :
    ∫ x, (holes ⊤ T ρ τ j x - holes ⊤ T' ρ' τ' j x) * ψ x = 0 := by
  haveI := hL.isInf.swf_neBot hL.pos hL.le_half
  have h2 : Tendsto (fun t => 2 * j * ‖ψ‖ / ((row α t).u : ℝ)) (swf α) (𝓝 0) :=
    ((hL.isInf.tendsto_u hL.pos hL.le_half).mono_left swf_le).const_div_atTop _
  have h3 : |∫ x, (holes ⊤ T ρ τ j x - holes ⊤ T' ρ' τ' j x) * ψ x| ≤ 0 := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [swf_sw, swf_ge j] with t a1 a2
    exact C.holes_rate hL C' hq hH hH' h1 a2 a1 ψ
  exact abs_nonpos_iff.1 h3

/-- On an infinite table P(b,0) < P(b,z) for z > 0. -/
theorem Pr_zero_lt {α : ℝ} (hL : IsLen α ⊤) (b : ℝ) {z : ℝ} (hz : 0 < z) : Pr α b 0 < Pr α b z := by
  have hN := hL.eq_len
  have h1 := Pr_tangent hL.pos hL.le_half b 0 b (z/2)
  have h2 := Pr_tangent hL.pos hL.le_half b (z/2) b z
  have e1 : Pz α b 0 = 0 := by
    unfold Pz; rw [ite_eq_left le_rfl, ← hN, nuE_zero hL b, sub_self]
  have e2 : 0 < Pz α b (z/2) := by
    unfold Pz
    rw [ite_eq_right (not_le.2 (half_pos hz)), ← hN]
    have h3 := strictMonoOn_nuE hL b (show -(z/2) ∈ Iic (0:ℝ) from by change -(z/2) ≤ 0; linarith)
      (show (0:ℝ) ∈ Iic (0:ℝ) from by change (0:ℝ) ≤ 0; exact le_rfl) (show -(z/2) < 0 by linarith)
    beta_reduce at h3
    rw [nuE_zero hL b] at h3
    linarith
  have h4 : 0 < (z - z/2) * Pz α b (z/2) := mul_pos (by linarith) e2
  rw [e1] at h1
  linarith

/-- The criterion for equality in (4.34) is stated in the text for z ≤ 0.  On an infinite table and for z > 0 the inequality is
strict for every competitor, since ν' ≤ 1/2 and P(b,0) < P(b,z). -/
theorem Competitor.lt_Pr_pos {α : ℝ} (hL : IsLen α ⊤) (b : ℝ) {z : ℝ} (hz : 0 < z) {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}
    (C : Competitor α ⊤ T ρ τ) : entS ⊤ T ρ τ - b * enS α ⊤ ρ τ + z * (nuS α ⊤ ρ τ - 1/2) < Pr α b z := by
  have h1 := C.le_Pr hL b 0
  rw [zero_mul, add_zero] at h1
  have h2 := mul_nonneg hz.le (sub_nonneg.2 (C.nu_le hL))
  linarith [Pr_zero_lt hL b hz]

end Plane

namespace Chain

/-- **The pressure and its derivatives are continuous in the anisotropy** (08_easyplane.tex:451-454).  The first statement has no
premise.  If p = P at the rational angles, then p = P at every angle 0 < α ≤ 1/2, the derivatives p_b and p_z exist at all real
b, z, and p, p_b, p_z are jointly continuous in (α,b,z). -/
theorem press_derivatives : (∀ Δ Δ' b z : ℝ, |press Δ b z - press Δ' b z| ≤ |b| * |Δ - Δ'|) ∧
    ((∀ α : ℝ, 0 < α → α ≤ 1/2 → ¬ Irrational α → ∀ b z, press (Real.cos (π * α)) b z = Plane.Pr α b z) →
      (∀ α b z, 0 < α → α ≤ 1/2 → press (Real.cos (π * α)) b z = Plane.Pr α b z ∧
        DifferentiableAt ℝ (fun b => press (Real.cos (π * α)) b z) b ∧
        DifferentiableAt ℝ (fun z => press (Real.cos (π * α)) b z) z) ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ => press (Real.cos (π * q.1)) q.2.1 q.2.2) {q | 0 < q.1 ∧ q.1 ≤ 1/2} ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ => deriv (fun b => press (Real.cos (π * q.1)) b q.2.2) q.2.1) {q | 0 < q.1 ∧ q.1 ≤ 1/2} ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ => deriv (fun z => press (Real.cos (π * q.1)) q.2.1 z) q.2.2)
        {q | 0 < q.1 ∧ q.1 ≤ 1/2}) := by
  refine ⟨press_lip, fun hr => ?_⟩
  have h1 : ∀ α b z, Tendsto (freeE 1 0 0 0 0 true (Real.cos (π * α)) b z) atTop (𝓝 (press (Real.cos (π * α)) b z)) :=
    fun α b z => press_tendsto one_ne_zero 0 0 0 (fun _ => 0) true _ b z
  have hr' : ∀ α : ℝ, 0 < α → α ≤ 1/2 → ¬ Irrational α → ∀ b z,
      Tendsto (freeE 1 0 0 0 0 true (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)) := fun α h0 h2 h3 b z => by
    rw [← hr α h0 h2 h3 b z]; exact h1 α b z
  obtain ⟨a1, a2, a3, a4⟩ := pressure_derivatives one_ne_zero 0 0 0 0 true hr'
    (p := fun α b z => press (Real.cos (π * α)) b z) fun α b z _ _ => h1 α b z
  refine ⟨fun α b z h0 h2 => ⟨?_, a1 α b z h0 h2⟩, a2, a3, a4⟩
  exact tendsto_nhds_unique (h1 α b z) (pressure_all one_ne_zero 0 0 0 0 true (fun a h3 h4 h5 => hr' a h3 h4 h5 b z) h0 h2)

end Chain

#print axioms Plane.Phi_fixed_iff
#print axioms Plane.inverse_Lp
#print axioms Plane.Competitor.holes_eq
#print axioms Plane.Pr_zero_lt
#print axioms Plane.Competitor.lt_Pr_pos
#print axioms Chain.press_derivatives

end XXZ.AnnalsGibbs.TBA
end
