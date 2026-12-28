import AFQShort
import AFRUPaper

/-! Proposition 3.6 for all physical lengths L ≥ 2. The applications below
reuse our AFRU files (named before each section), with the new bound
sup_box_two, no existential threshold and the same XXZ transfer identities.
The AFRU proofs with an asymptotic threshold remain available unchanged. -/

-- Adapted from AFRUOpenPlane.lean
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 300000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Coeff Fixed periodic_levels open_levels)
open Step61.Site.Fusion.Spin.MetricForm
open Product.PassNorm Product.ScalarQuotient
open StringsIX.Resonance.Opp.General (stripProduct strip_off)
open Twisted

variable {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K)
  {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2)

include hε hK h0 h1 in
theorem mean_sup_ends_short_all_lengths {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) {q : ℕ} (hcyc : (dimR α j:ℝ)*(π*α) = q*π) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧  ∀ a g : ℝ, |a| ≤ β → |g| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint false L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖cD (ends false a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α j) (dimR α j) L
          (f L i) ζ‖ₑ) ∂gibbs false (π*α) a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨M,hM,hp,hd⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨W, hw, hk, hs⟩ := exists_compact_between hK (offLines_open _ isClosed_singleton) hKU
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let l : Boxes β W → ℝ := fun s => s.2.1.val
  let g₀ : Boxes β W → ℝ := fun s => s.2.2.val
  have hl : Continuous l := by unfold l; fun_prop
  have hg₀ : Continuous g₀ := by unfold g₀; fun_prop
  let v := fun s : Boxes β W => rowShift M α j s.1.val
  let r := fun s : Boxes β W => 2*(v s).re
  let y := fun s : Boxes β W => Twisted.height M (parityD α j) (π*α) (v s)
  have hv : Continuous v := by unfold v; exact (rowShift_continuous M j α).comp (by fun_prop)
  have hr : Continuous r := by unfold r; fun_prop
  have hy : Continuous y := by unfold y Twisted.height; fun_prop
  have hn (s : Boxes β W) : r s ≠ 0 := mul_ne_zero two_ne_zero (rowShift_mem (M:=M) (hs s.1.property)).1
  have had (s : Boxes β W) : Admissible (M+1) (parityD α j) (π*α) (y s) :=
    admissible_width (Nat.succ_pos M) hp hd (rowShift_mem (M:=M) (hs s.1.property)).2
  have hrec (s : Boxes β W) : Line.point (M+1) (parityD α j) (π*α) (r s) (y s) = v s :=
    Twisted.recover_point _ _ _ _
  let R := max β |Real.cos (π*α)|
  obtain ⟨_,hρ⟩ := boxFree (Real.cos (π*α)) R ε
  have hne (s : Boxes β W) : (v s).re ≠ 0 := (rowShift_mem (M:=M) (hs s.1.property)).1
  have hη : Complex.sinh (Complex.I * ((π*α : ℝ) : ℂ)) ≠ 0 := Twisted.sinh_ne hp
  rw [hM] at hcyc
  push_cast at hcyc
  obtain ⟨F,hF,hweight⟩ := EndWeights.short_bound (π*α) hl hg₀ hv hne M
  obtain ⟨A,hA,hleft⟩ := Terminal.row_bound hcyc hr hy had hn
  obtain ⟨B,γ,hB,hγ,hright⟩ := Terminal.compact_row_decay hcyc hr hy had hn hρ
  obtain ⟨C,κ,hC,hκ,N,rfl,H⟩ := sup_box_two (Fin (M+1) × Fin (M+1)) (le_max_right β |Real.cos (π*α)|) hε
    hF hA.le hB.le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ, fun a g ha hg m V f _ hf L hL hM₁ hM₂ b hb => ?_⟩
  rw [← gibbsD_cos]
  refine H false a g b (hb.trans (le_max_left _ _)) (fun _ =>
    ⟨ha.trans (le_max_left _ _), hg.trans (le_max_left _ _)⟩) m V L hL hM₁ hM₂
    (levels_plane_at (t:=π*α) hη (hL) (hf L))
    (fun i ζ => cD (ends false a g) Complex.sinh Complex.cosh ((π*α : ℝ)*Complex.I)
      (π*α) (Ang.phD α j) (dimR α j) L (f L i) ζ) ?_ ?_
  · intro i
    exact (plane_hol _ _ _ (by omega) L (joint_diff (hf L) i)).2.mono
      fun ζ hζ => (hs (interior_subset hζ)).2
  intro ζ hζ
  let s : Boxes β W := (⟨ζ,interior_subset hζ⟩,⟨a,abs_le.mp ha⟩,⟨g,abs_le.mp hg⟩)
  have hne' : (v s).re ≠ 0 := (rowShift_mem (M:=M) (hs s.1.property)).1
  choose Q hQ using fun l => (hf l).fixed
  have hB := open_levels (t:=π*α) hη hQ
  let e := Ends.mk (π*α) a g
  let η := Line.anisotropy (π*α)
  refine ⟨fun k => e.short M (v s) k.1 k.2,
    fun k => op (lastPass M η (v s) (Fin.revPerm (n:=L)) k.1 k.2),
    fun k => lastPass M η (v s) (1 : Equiv.Perm (Fin L)) k.2 k.1,hweight s,?_,?_,?_⟩
  · intro k
    have h := hleft s L Fin.revPerm k.1 k.2
    rw [hrec s] at h
    rw [norm_op]
    exact h
  · intro k t
    have h := hright s t L false k.2 k.1
    dsimp only at h
    rw [hrec s] at h
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h
  intro i
  dsimp only
  rw [cD_rowShift hM (hf L)]
  have he := e.short_eigen (M:=M) hne' (hB.1 L i).1 (fun p _ n _ => e.full_step hne' L p n)
  rw [e.coordinates,last_sum] at he
  exact he

include hε hK h0 h1 in
theorem mean_sup_ends_ordinary_all_lengths {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) (hnr : Real.sin ((dimR α j:ℝ)*(π*α)) ≠ 0) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧  ∀ a g : ℝ, |a| ≤ β → |g| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint false L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends false a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α j) (dimR α j) L
          (f L i) ζ - 1‖ₑ) ∂gibbs false (π*α) a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨M,hM,hp,hd⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨W, hw, hk, hs⟩ := exists_compact_between hK (offLines_open _ isClosed_singleton) hKU
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let l : Boxes β W → ℝ := fun s => s.2.1.val
  let g₀ : Boxes β W → ℝ := fun s => s.2.2.val
  have hl : Continuous l := by unfold l; fun_prop
  have hg₀ : Continuous g₀ := by unfold g₀; fun_prop
  let v := fun s : Boxes β W => rowShift M α j s.1.val
  let r := fun s : Boxes β W => 2*(v s).re
  let y := fun s : Boxes β W => Twisted.height M (parityD α j) (π*α) (v s)
  have hv : Continuous v := by unfold v; exact (rowShift_continuous M j α).comp (by fun_prop)
  have hr : Continuous r := by unfold r; fun_prop
  have hy : Continuous y := by unfold y Twisted.height; fun_prop
  have hn (s : Boxes β W) : r s ≠ 0 := mul_ne_zero two_ne_zero (rowShift_mem (M:=M) (hs s.1.property)).1
  have had (s : Boxes β W) : Admissible (M+1) (parityD α j) (π*α) (y s) :=
    admissible_width (Nat.succ_pos M) hp hd (rowShift_mem (M:=M) (hs s.1.property)).2
  have hrec (s : Boxes β W) : Line.point (M+1) (parityD α j) (π*α) (r s) (y s) = v s :=
    Twisted.recover_point _ _ _ _
  let R := max β |Real.cos (π*α)|
  obtain ⟨_,hρ⟩ := boxFree (Real.cos (π*α)) R ε
  have hne (s : Boxes β W) : (v s).re ≠ 0 := (rowShift_mem (M:=M) (hs s.1.property)).1
  have hη : Complex.sinh (Complex.I * ((π*α : ℝ) : ℂ)) ≠ 0 := Twisted.sinh_ne hp
  rw [hM] at hnr
  push_cast at hnr
  have hvalid (s : Boxes β W) : Line.Valid (M+1) (parityD α j) (π*α) (y s) := by
    refine ⟨?_,(had s).positive,(had s).shifted⟩
    intro k hpos hle
    by_cases hlt : k ≤ M+1
    · simpa using (had s).shifted k hpos hlt 0 (by simp)
    · have eq : k = M+2 := by omega
      simpa [eq] using hnr
  have hfamily := EndWeights.plane_family hη hl hg₀ hv hne M (M+2) (M+2)
  let e (s : Boxes β W) := Ends.mk (π*α) (l s) (g₀ s)
  let d (s : Boxes β W) := (e s).data M (M+2) (M+2) (v s)
  have hins (s : Boxes β W) : InStrip (d s) :=
    ⟨parityD α j,π*α,r s,y s,hvalid s,hn s,(e s).coordinates,(hrec s).symm⟩
  obtain ⟨F,hF,hweight⟩ := hfamily.bound
  obtain ⟨A,hA,hleft⟩ := operator_compact (continuous_const (y:=π*α)) hr hy hvalid hn
  have hU (s : Boxes β W) : ∃ H : ℝ, ∀ o L i k a b,
      ‖Product.U M (d s).η (d s).v (Product.order o L) i k a b‖ ≤ H := by
    refine ⟨A,fun o L i k a b => ?_⟩
    have h := hleft s L (Product.order o L) i k a b (0,0) (0,0)
    dsimp only at h
    rw [hrec s] at h
    erw [← (e s).coordinates] at h
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans h
  obtain ⟨B,γ,hB,hγ,hright⟩ := compact_decay (d:=d) hfamily hins hρ hU
  obtain ⟨C,κ,hC,hκ,N,rfl,H⟩ := sup_box_two (Terms M (M+2)) (le_max_right β |Real.cos (π*α)|) hε
    hF hA.le hB.le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ, fun a g ha hg m V f _ hf L hL hM₁ hM₂ b hb => ?_⟩
  rw [← gibbsD_cos]
  refine H false a g b (hb.trans (le_max_left _ _)) (fun _ =>
    ⟨ha.trans (le_max_left _ _), hg.trans (le_max_left _ _)⟩) m V L hL hM₁ hM₂
    (levels_plane_at (t:=π*α) hη (hL) (hf L))
    (fun i ζ => pD (ends false a g) Complex.sinh Complex.cosh ((π*α : ℝ)*Complex.I)
      (π*α) (Ang.phD α j) (dimR α j) L (f L i) ζ - 1) ?_ ?_
  · intro i
    exact ((plane_hol _ _ _ (by omega) L (joint_diff (hf L) i)).1.sub_const 1).mono
      fun ζ hζ => (hs (interior_subset hζ)).2
  intro ζ hζ
  let s : Boxes β W := (⟨ζ,interior_subset hζ⟩,⟨a,abs_le.mp ha⟩,⟨g,abs_le.mp hg⟩)
  have hne' : (v s).re ≠ 0 := (rowShift_mem (M:=M) (hs s.1.property)).1
  choose Q hQ using fun l => (hf l).fixed
  have hB := open_levels (t:=π*α) hη hQ
  refine decomp_data (Data.operator_sum (hfamily.valid s) L) rfl (hweight s) ?_
    (fun i k t => hright s t L i k) ?_
  · intro i k
    have h := hleft s L Fin.revPerm 0 0 0 0 i k
    dsimp only at h
    rw [hrec s] at h
    erw [← (e s).coordinates] at h
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans h
  intro i
  rw [pD_rowShift hM (hf L)]
  exact plane_remainder (e s) hne' (hB.1 L i).1

#print axioms mean_sup_ends_short_all_lengths
#print axioms mean_sup_ends_ordinary_all_lengths
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

-- Adapted from AFRUOpen.lean
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 350000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Coeff Fixed periodic_levels open_levels)
open Step61.Site.Fusion.Spin.MetricForm
open Product.PassNorm Product.ScalarQuotient
open StringsIX.Resonance.Opp.General (stripProduct strip_off)
open Twisted

variable {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K)
  {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2)


include hε h0 h1 hK in
theorem mean_sup_ends_plane_all_lengths {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧  ∀ a g : ℝ, |a| ≤ β → |g| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint false L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends false a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α j) (dimR α j) L
          (f L i) ζ - 1‖ₑ) ∂gibbs false (π*α) a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  by_cases hn : Real.sin ((dimR α j:ℝ)*(π*α)) = 0
  · obtain ⟨p,hp⟩ := Real.sin_eq_zero_iff.mp hn
    have hpos : 0 ≤ (p:ℝ) := nonneg_of_mul_nonneg_left
      (hp.symm ▸ (show 0 ≤ (dimR α j:ℝ)*(π*α) by positivity)) Real.pi_pos
    have hcyc : (dimR α j:ℝ)*(π*α) = (p.toNat:ℝ)*π := by
      have hnp : 0 ≤ p := by exact_mod_cast hpos
      rw [← hp,← Int.cast_natCast,Int.toNat_of_nonneg hnp]
    obtain ⟨A,hA,ha⟩ := cycle_comparison β hK h0 h1 hj hj2 hcyc hKU
    obtain ⟨C,γ,hC,hγ,h⟩ := mean_sup_ends_short_all_lengths hε β hK h0 h1 hj hj2 hcyc hKU
    refine ⟨A*C,γ,mul_pos hA hC,hγ,fun a g h₁ h₂ m V f _ hf L hL hm hm' b hb => ?_⟩
    rw [mul_assoc]
    exact mean_sup_le_of_norm
      (F:=fun i ζ => pD (ends false a g) Complex.sinh Complex.cosh ((π*α : ℝ)*Complex.I)
        (π*α) (Ang.phD α j) (dimR α j) L (f L i) ζ - 1)
      (G:=fun i ζ => cD (ends false a g) Complex.sinh Complex.cosh ((π*α : ℝ)*Complex.I)
        (π*α) (Ang.phD α j) (dimR α j) L (f L i) ζ)
      hA.le (ha a g h₁ h₂ m V f hf L) (h a g h₁ h₂ m V f hf L hL hm hm' b hb)
  exact mean_sup_ends_ordinary_all_lengths hε β hK h0 h1 hj hj2 hn hKU

include hε h0 h1 hK in
theorem mean_sup_ends_cstar_all_lengths {J : ℕ} (hJ : Complete α J) (hKU : K ⊆ offLines (π * (row α J).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧  ∀ a g : ℝ, |a| ≤ β → |g| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint false L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖cD (ends false a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α J) (dimR α J) L (f L i) ζ‖ₑ) ∂gibbs false (π*α) a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨q,hq⟩ := exists_num hJ
  have hp : (dimR α J:ℝ) * α = q := hq
  have hcyc : (dimR α J:ℝ)*(π*α) = q*π := by linear_combination π * hp
  exact mean_sup_ends_short_all_lengths hε β hK h0 h1 (by exact_mod_cast hJ.isLen.one_le)
    hJ.isLen.eq_len.le hcyc hKU

#print axioms mean_sup_ends_plane_all_lengths
#print axioms mean_sup_ends_cstar_all_lengths
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

-- Adapted from AFRUTwistPlane.lean
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 450000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Coeff Fixed periodic_levels open_levels)
open Step61.Site.Fusion.Spin.MetricForm
open Product.PassNorm Product.ScalarQuotient
open StringsIX.Resonance.Opp.General (stripProduct strip_off)
open Twisted

variable {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K)
  {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2)


include hε hK h0 h1 in
theorem mean_sup_twist_plane_all_lengths {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧  ∀ a g : ℝ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint true L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends true a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α j) (dimR α j) L
          (f L i) ζ - 1‖ₑ) ∂gibbs true (π*α) a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨M,hM,hp,hd⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨W, hw, hk, hs⟩ := exists_compact_between hK (offLines_open _ isClosed_singleton) hKU
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let v := fun s : W => rowShift M α j s.val
  let r := fun s : W => 2*(v s).re
  let y := fun s : W => Twisted.height M (parityD α j) (π*α) (v s)
  have hv : Continuous v := (rowShift_continuous M j α).comp continuous_subtype_val
  have hr : Continuous r := by unfold r; fun_prop
  have hy : Continuous y := by unfold y Twisted.height; fun_prop
  have hn (s : W) : r s ≠ 0 := mul_ne_zero two_ne_zero (rowShift_mem (M:=M) (hs s.property)).1
  have had (s : W) : Admissible (M+1) (parityD α j) (π*α) (y s) :=
    admissible_width (Nat.succ_pos M) hp hd (rowShift_mem (M:=M) (hs s.property)).2
  have hrec (s : W) : Line.point (M+1) (parityD α j) (π*α) (r s) (y s) = v s :=
    Twisted.recover_point _ _ _ _
  let R := max β |Real.cos (π*α)|
  obtain ⟨_,hρ⟩ := boxFree (Real.cos (π*α)) R ε
  obtain ⟨A,γ,hA,hγ,hd'⟩ := compact_free_decay (continuous_const (y:=π*α)) hr hy had hn hρ
  obtain ⟨C,κ,hC,hκ,N,rfl,H⟩ := sup_box_two (Coord (M+1)) (le_max_right β |Real.cos (π*α)|) hε
    zero_le_one zero_le_one hA.le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ, fun a g m V f _ hf L hL hM₁ hM₂ b hb => ?_⟩
  rw [← gibbsD_cos]
  refine H true a g b (hb.trans (le_max_left _ _)) (by simp) m V L hL hM₁ hM₂
    (levels_plane_at (Twisted.sinh_ne hp) (hL) (hf L))
    (fun i ζ => pD (ends true a g) Complex.sinh Complex.cosh ((π*α : ℝ)*Complex.I)
      (π*α) (Ang.phD α j) (dimR α j) L (f L i) ζ - 1) ?_ ?_
  · intro i
    exact ((plane_hol _ _ _ (by omega) L (joint_diff (hf L) i)).1.sub_const 1).mono
      fun ζ hζ => (hs (interior_subset hζ)).2
  intro ζ hζ
  let s : W := ⟨ζ,interior_subset hζ⟩
  have hne : (v s).re ≠ 0 := (rowShift_mem (M:=M) (hs s.property)).1
  choose Q hQ using fun l => (hf l).fixed
  have hB := periodic_levels (t:=π*α) (Twisted.sinh_ne hp) hQ
  refine decomp_trace (V:=fun i => Product.ScalarQuotient.entry (M+1) (Line.anisotropy (π*α)) (v s)
      (1 : Equiv.Perm (Fin L)) i i) (Twisted.norm_coeff a (M+1)) ?_ ?_
  · intro i t
    have hh := hd' s t L false i i
    dsimp only at hh
    rw [hrec s] at hh
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hh
  intro i
  rw [pD_rowShift hM (hf L)]
  have hscalar := scalar_ne_point (M+1) (parityD α j) (π*α) (y s) (hn s)
  rw [hrec s] at hscalar
  rw [← Twisted.trace_error (Product.Recovery.interior_nonzero (had s).positive) hscalar]
  have he := hB.2.2 L i _ hne (M+1)
  unfold op Selection.lifted at he
  rw [op,map_sub,_root_.sub_apply,map_one,one_apply_eq_self,he,sub_smul,one_smul]
  rfl


include hε hK h0 h1 in
theorem mean_sup_twist_cstar_all_lengths {J : ℕ} (hJ : Complete α J) (hKU : K ⊆ offLines (π * (row α J).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧  ∀ a g : ℝ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint true L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖cD (ends true a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α J) (dimR α J) L (f L i) ζ‖ₑ) ∂gibbs true (π*α) a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨M,hM,hp,hd⟩ := row_conditions h0 h1 (by exact_mod_cast hJ.isLen.one_le) hJ.isLen.eq_len.le
  obtain ⟨W, hw, hk, hs⟩ := exists_compact_between hK (offLines_open _ isClosed_singleton) hKU
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let v := fun s : W => rowShift M α J s.val
  let r := fun s : W => 2*(v s).re
  let y := fun s : W => Twisted.height M (parityD α J) (π*α) (v s)
  have hv : Continuous v := (rowShift_continuous M J α).comp continuous_subtype_val
  have hr : Continuous r := by unfold r; fun_prop
  have hy : Continuous y := by unfold y Twisted.height; fun_prop
  have hn (s : W) : r s ≠ 0 := mul_ne_zero two_ne_zero (rowShift_mem (M:=M) (hs s.property)).1
  have had (s : W) : Admissible (M+1) (parityD α J) (π*α) (y s) :=
    admissible_width (Nat.succ_pos M) hp hd (rowShift_mem (M:=M) (hs s.property)).2
  have hrec (s : W) : Line.point (M+1) (parityD α J) (π*α) (r s) (y s) = v s :=
    Twisted.recover_point _ _ _ _
  let R := max β |Real.cos (π*α)|
  obtain ⟨_,hρ⟩ := boxFree (Real.cos (π*α)) R ε
  obtain ⟨q,hq⟩ := exists_num hJ
  have hr' : (M+2:ℝ)*(π*α) = q*π := by
    have h3 : ((dimR α J : ℕ) : ℝ) * α = q := hq
    rw [hM] at h3
    push_cast at h3
    linear_combination π * h3
  obtain ⟨A,γ,hA,hγ,hd'⟩ := Terminal.compact_row_decay hr' hr hy had hn hρ
  obtain ⟨C,κ,hC,hκ,N,rfl,H⟩ := sup_box_two (Fin (M+1)) (le_max_right β |Real.cos (π*α)|) hε
    zero_le_one zero_le_one hA.le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ, fun a g m V f _ hf L hL hM₁ hM₂ b hb => ?_⟩
  rw [← gibbsD_cos]
  refine H true a g b (hb.trans (le_max_left _ _)) (by simp) m V L hL hM₁ hM₂
    (levels_plane_at (Twisted.sinh_ne hp) (hL) (hf L))
    (fun i ζ => cD (ends true a g) Complex.sinh Complex.cosh ((π*α : ℝ)*Complex.I)
      (π*α) (Ang.phD α J) (dimR α J) L (f L i) ζ) ?_ ?_
  · intro i
    exact (plane_hol _ _ _ (by omega) L (joint_diff (hf L) i)).2.mono
      fun ζ hζ => (hs (interior_subset hζ)).2
  intro ζ hζ
  let s : W := ⟨ζ,interior_subset hζ⟩
  have hne : (v s).re ≠ 0 := (rowShift_mem (M:=M) (hs s.property)).1
  choose Q hQ using fun l => (hf l).fixed
  have hB := periodic_levels (t:=π*α) (Twisted.sinh_ne hp) hQ
  refine decomp_trace (V:=fun i => lastPass M (Line.anisotropy (π*α)) (v s)
      (1 : Equiv.Perm (Fin L)) i i) (Twisted.norm_short a M) ?_ ?_
  · intro i t
    have hh := hd' s t L false i i
    dsimp only at hh
    rw [hrec s] at hh
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hh
  intro i
  rw [cD_rowShift hM (hf L)]
  exact Twisted.short_eigen hne (hB.1 L i).1 M

#print axioms mean_sup_twist_plane_all_lengths
#print axioms mean_sup_twist_cstar_all_lengths
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

-- Adapted from AFRUTwistAxis.lean
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 350000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Lim Seg Plane Ang Inv
open Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion
open Product.ScalarQuotient
open Twisted

variable {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K) {D : ℕ} (hD : 2 ≤ D)


include hε hK hD in
theorem mean_sup_twist_isotropic_all_lengths (hKU : K ⊆ offLines 1 {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧  ∀ a g : ℝ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ true L (m L) 0 1 a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends true a g) id (fun _ => 1) Complex.I 1 0 D L (f L i) ζ - 1‖ₑ) ∂gibbsD 1 true a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨W, hw, hk, hs⟩ := exists_compact_between hK (offLines_open _ isClosed_singleton) hKU
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let R := max β |(1:ℝ)|
  obtain ⟨_,hρ⟩ := boxFree 1 R ε
  have hx : Continuous fun t : W => t.val.re := by fun_prop
  have hy : Continuous fun t : W => t.val.im := by fun_prop
  have hd := hs.trans domain_rat.le
  obtain ⟨A,γ,hA,hγ,hd'⟩ := Product.Rational.compact_decay (M:=M) hx hy
    (fun t => (hd t.property).2) (fun t => (hd t.property).1) hρ
  obtain ⟨C,κ,hC,hκ,N,rfl,H⟩ := sup_box_two (Coord (M+1)) (le_max_right β |(1:ℝ)|) hε
    zero_le_one zero_le_one hA.le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ, fun a g m V f _ hf L hL hM hM' b hb => ?_⟩
  refine H true a g b (hb.trans (le_max_left _ _)) (by simp) m V L hL hM hM'
    (levels_rat_at hf (hL)) (fun i ζ => pD (ends true a g) id
      (fun _ => 1) Complex.I 1 0 (M+2) L (f L i) ζ - 1) ?_ ?_
  · intro i
    exact (((prodRat_hol true M L a g ((hf L).analytic i)).congr fun ζ _ =>
      (quot_wron_rat true M L a g (f L i) ζ).1).sub_const 1).mono (interior_subset.trans hs)
  intro ζ hζ
  have hv := Twisted.Linear.start_re M (hd (interior_subset hζ)).1
  refine decomp_trace (V:=fun i => Product.Rational.entry (M+1) Complex.I
      (Twisted.Linear.start M ζ) (1 : Equiv.Perm (Fin L)) i i)
    (norm_coeff a (M+1)) ?_ ?_
  · intro i t
    rw [Twisted.Linear.start_pt]
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (hd' ⟨ζ,interior_subset hζ⟩ t L false i i)
  intro i
  have he := Twisted.Linear.p_eigen hv (JointZ.lin hf L i).1 (M+1)
  unfold pD
  rw [(quot_wron_rat true M L a g (f L i) ζ).1,← Twisted.Linear.trace_error _ hv]
  unfold op lifted at he
  rw [op,map_sub,_root_.sub_apply,map_one,one_apply_eq_self,he,sub_smul,one_smul]
  rfl

include hε hK hD in
theorem mean_sup_twist_easyAxis_all_lengths {Δ : ℝ} (hΔ : 1 < Δ) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧  ∀ a g : ℝ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ true L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends true a g) Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (Real.arcosh Δ) 0 D L (f L i) ζ - 1‖ₑ) ∂gibbsD Δ true a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨W, hw, hk, hs⟩ := exists_compact_between hK (offLines_open _ closed_sin) hKU
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let R := max β |Δ|
  obtain ⟨_,hρ⟩ := boxFree Δ R ε
  have ht := Real.arcosh_pos hΔ
  have hz : Continuous fun t : W => t.val := continuous_subtype_val
  have hd := hs.trans (domain_trig (Real.arcosh Δ))
  obtain ⟨A,γ,hA,hγ,hd'⟩ := Product.Sine.compact_decay (M:=M)
    (continuous_const (y:=Real.arcosh Δ)) (Complex.continuous_re.comp hz)
    (Complex.continuous_im.comp hz) (fun t => (hd t.property).2) (fun t => (hd t.property).1) hρ
  obtain ⟨C,κ,hC,hκ,N,rfl,H⟩ := sup_box_two (Coord (M+1)) (le_max_right β |Δ|) hε
    zero_le_one zero_le_one hA.le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ, fun a g m V f _ hf L hL hM hM' b hb => ?_⟩
  have he := levels_easyAxis ht hf (hL)
  rw [Real.cosh_arcosh hΔ.le] at he
  refine H true a g b (hb.trans (le_max_left _ _)) (by simp) m V L hL hM hM' he
    (fun i ζ => pD (ends true a g) Complex.sin Complex.cos (Real.arcosh Δ * Complex.I)
      (Real.arcosh Δ) 0 (M+2) L (f L i) ζ - 1) ?_ ?_
  · intro i
    exact (((prodSin_hol true M L (Real.arcosh Δ) a g ((hf L).analytic i)).congr fun ζ _ =>
      (quot_wron_sin true M L (Real.arcosh Δ) a g (f L i) ζ).1).sub_const 1).mono (interior_subset.trans hs)
  intro ζ hζ
  have hv := hd (interior_subset hζ)
  refine decomp_trace (V:=Twisted.Trig.remainder M (Real.arcosh Δ) L ζ)
    (norm_coeff a (M+1)) (fun i t => (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (hd' ⟨ζ,interior_subset hζ⟩ t L false i i)) ?_
  intro i
  have hp := (JointZ.trig ht hf).2.2 L i (Twisted.start M (Real.arcosh Δ) ζ)
    (by rw [Twisted.Trig.start_re]; exact hv.1) (M+1)
  unfold pD
  rw [(quot_wron_sin true M L (Real.arcosh Δ) a g (f L i) ζ).1,← Twisted.Trig.trace_error hv]
  unfold op lifted at hp
  rw [op,map_sub,_root_.sub_apply,map_one,one_apply_eq_self,hp,sub_smul,one_smul]
  rfl

#print axioms levels_rat_at
#print axioms mean_sup_twist_isotropic_all_lengths
#print axioms mean_sup_twist_easyAxis_all_lengths
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

-- Adapted from AFRURat.lean
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 650000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Lim Seg Plane Ang Inv
open Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion
open Product.ScalarQuotient
open Twisted

variable {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K) {D : ℕ} (hD : 2 ≤ D)

include hε hK hD in
theorem mean_sup_ends_isotropic_all_lengths (hKU : K ⊆ offLines 1 {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧  ∀ a g : ℝ, |a| ≤ β → |g| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ false L (m L) 0 1 a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends false a g) id (fun _ => 1) Complex.I 1 0 D L (f L i) ζ - 1‖ₑ) ∂gibbsD 1 false a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨W, hw, hk, hs⟩ := exists_compact_between hK (offLines_open _ isClosed_singleton) hKU
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let R := max β |(1:ℝ)|
  obtain ⟨_,hρ⟩ := boxFree (1:ℝ) R ε
  let l : Boxes β W → ℝ := fun s => s.2.1.val
  let r : Boxes β W → ℝ := fun s => s.2.2.val
  let x : Boxes β W → ℝ := fun s => s.1.val.re
  let y : Boxes β W → ℝ := fun s => s.1.val.im
  have hl : Continuous l := by unfold l; fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  have hx : Continuous x := by unfold x; fun_prop
  have hy : Continuous y := by unfold y; fun_prop

  let v (t : Boxes β W) := Twisted.Linear.start M t.1.val
  have hv : Continuous v := by unfold v Twisted.Linear.start; fun_prop
  have hd := hs.trans domain_rat.le
  have hne (s : Boxes β W) : x s ≠ 0 := (hd s.1.property).1
  have hy' (s : Boxes β W) : |y s| < 1 := (hd s.1.property).2
  have hn (s : Boxes β W) : (v s).re ≠ 0 := Twisted.Linear.start_re M (hne s)
  obtain ⟨F,hF,hf⟩ := EndWeights.rat_factor hl hr hv hn M (M+2) (M+1)
  have hp := Product.Rational.regular_at_zero (M+1)
  have hcost := Product.Rational.trCost_pos hp
  obtain ⟨A,hA,hleft⟩ := Product.Rational.compact_operator (M:=M) hx hy hy' hne
  obtain ⟨B,γ,hB,hγ,hright⟩ := Product.Rational.compact_decay (M:=M) hx hy hy' hne hρ
  obtain ⟨C,κ,hC,hκ,N,rfl,H⟩ := sup_box_two (Terms M (M+2)) (le_max_right β |(1:ℝ)|) hε
    hF (mul_pos hcost hA).le (mul_pos hcost hB).le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ, fun a g ha hg m V f _ hj L hL hM hM' b hb => ?_⟩
  refine H false a g b (hb.trans (le_max_left _ _))
    (fun _ => ⟨ha.trans (le_max_left _ _), hg.trans (le_max_left _ _)⟩)
    m V L hL hM hM' (levels_rat_at hj (hL))
    (fun i ζ => pD (ends false a g) id (fun _ => 1) Complex.I 1 0 (M+2) L (f L i) ζ - 1) ?_ ?_
  · intro i
    exact (((prodRat_hol false M L a g ((hj L).analytic i)).congr fun ζ _ =>
      (quot_wron_rat false M L a g (f L i) ζ).1).sub_const 1).mono (interior_subset.trans hs)
  intro ζ hζ
  let s : Boxes β W := (⟨ζ,interior_subset hζ⟩,⟨a,abs_le.mp ha⟩,⟨g,abs_le.mp hg⟩)
  have hpt : v s = Product.Rational.pt (M+1) (x s) (y s) := Twisted.Linear.start_pt M ζ
  have hl' (i j : Product.Index M) :
      ‖op (Product.Rational.pairZ M (M+2) (M+1) 0 (v s) (Fin.revPerm (n:=L)) i j)‖ ≤
        Product.Rational.trCost hp * A := by
    rw [norm_op]
    apply Product.Rational.transport_norm hp (hn s) _ hA.le
    intro k l
    rw [hpt]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hleft s L Fin.revPerm 0 0 0 0 k l)
  have hr' (i j : Product.Index M) (t : FieldBox R ε) :
      Product.freeNorm (boxRoot 1 R ε t) (Product.Rational.pairZ M (M+2) (M+1) 0 (v s)
        (1 : Equiv.Perm (Fin L)) i j) ≤ Product.Rational.trCost hp * B * Real.exp (-γ*L) := by
    rw [mul_assoc]
    refine Product.Rational.transport_free hp (hn s) _ _ (by positivity) ?_ i j
    intro k l
    rw [hpt]
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hright s t L false k l)
  let e := RatEnds.mk a g
  refine ⟨e.factor (M+1) (v s),fun t => op (RatEnds.left (M+1) L (v s) t),
    RatEnds.right (M+1) L (v s),hf s,fun _ => hl' _ _,fun _ => hr' _ _,?_⟩
  rw [← e.operator_sum (hn s) M (M+2) (M+1) L]
  intro i
  simp only [pD]
  rw [(quot_wron_rat false M L a g (f L i) ζ).1]
  exact e.remainder_action (hn s) ((JointZ.rat hj).1 L i).1

#print axioms mean_sup_ends_isotropic_all_lengths
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

-- Adapted from AFRUSine.lean
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 650000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Lim Seg Plane Ang Inv
open Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion
open Product.ScalarQuotient
open Twisted

variable {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K) {D : ℕ} (hD : 2 ≤ D)

include hε hK hD in
theorem mean_sup_ends_easyAxis_all_lengths {Δ : ℝ} (hΔ : 1 < Δ) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧  ∀ a g : ℝ, |a| ≤ β → |g| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ false L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends false a g) Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (Real.arcosh Δ) 0 D L (f L i) ζ - 1‖ₑ) ∂gibbsD Δ false a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨W, hw, hk, hs⟩ := exists_compact_between hK (offLines_open _ closed_sin) hKU
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let R := max β |Δ|
  obtain ⟨_,hρ⟩ := boxFree Δ R ε
  let l : Boxes β W → ℝ := fun s => s.2.1.val
  let r : Boxes β W → ℝ := fun s => s.2.2.val
  let x : Boxes β W → ℝ := fun s => s.1.val.re
  let y : Boxes β W → ℝ := fun s => s.1.val.im
  have hl : Continuous l := by unfold l; fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  have hx : Continuous x := by unfold x; fun_prop
  have hy : Continuous y := by unfold y; fun_prop

  let t := Real.arcosh Δ
  have ht : 0 < t := Real.arcosh_pos hΔ
  let v (s : Boxes β W) := Product.Sine.pt (M+1) t (x s) (y s)
  have hv : Continuous v := by unfold v Product.Sine.pt; fun_prop
  have hd := hs.trans (domain_sin t 0 0).le
  have hne (s : Boxes β W) : Real.sin (x s) ≠ 0 := (hd s.1.property).1
  have hh (s : Boxes β W) : Real.sin (x s/2) ≠ 0 :=
    Inversion.Reorder.Sine.sin_half (by rw [show 2*(x s /2) = x s by ring]; exact hne s)
  have hy' (s : Boxes β W) : |y s| < t := (hd s.1.property).2
  have hn (s : Boxes β W) : Real.sin (2*(v s).im) ≠ 0 :=
    (SineEnds.mk t 0 0).point_ne (M+1) (y s) (hne s)
  have hfamily := EndWeights.sine_family ht hl hr hv hn M (M+2) (M+2)
  obtain ⟨F,hF,hf⟩ := hfamily.bound
  have hp := Product.Sine.reg (M+1) ht
  have hcost := Product.trCost_pos hp
  obtain ⟨A,hA,hleft⟩ := Product.Sine.compact_operator (M:=M) continuous_const hx hy hy' hh
  obtain ⟨B,γ,hB,hγ,hright⟩ := Product.Sine.compact_decay (M:=M) continuous_const hx hy hy' hh hρ
  obtain ⟨C,κ,hC,hκ,N,rfl,H⟩ := sup_box_two (Terms M (M+2)) (le_max_right β |Δ|) hε
    hF (mul_pos hcost hA).le (mul_pos hcost hB).le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ, fun a g ha hg m V f _ hj L hL hM hM' b hb => ?_⟩
  have he := levels_easyAxis ht hj (hL)
  unfold t at he
  rw [Real.cosh_arcosh hΔ.le] at he
  refine H false a g b (hb.trans (le_max_left _ _))
    (fun _ => ⟨ha.trans (le_max_left _ _), hg.trans (le_max_left _ _)⟩) m V L hL hM hM' he
    (fun i ζ => pD (ends false a g) Complex.sin Complex.cos (t * Complex.I)
      t 0 (M+2) L (f L i) ζ - 1) ?_ ?_
  · intro i
    exact (((prodSin_hol false M L t a g ((hj L).analytic i)).congr fun ζ _ =>
      (quot_wron_sin false M L t a g (f L i) ζ).1).sub_const 1).mono (interior_subset.trans hs)
  intro ζ hζ
  let s : Boxes β W := (⟨ζ,interior_subset hζ⟩,⟨a,abs_le.mp ha⟩,⟨g,abs_le.mp hg⟩)
  let e := SineEnds.mk t a g
  have hpt : v s = e.start M ζ := by
    simp only [v,s,x,y,Product.Sine.pt,e,SineEnds.start]
    push_cast
    apply Complex.ext <;> simp [Complex.div_ofNat_re,Complex.div_ofNat_im]
    ring_nf
    simp
  refine decomp_data (Inversion.Reorder.Sine.operator_sum (hfamily.valid s) L) rfl (hf s)
    ?_ ?_ ?_
  · intro i j
    apply Product.transport_norm hp (Product.Sine.pt_shifts _ _ _ (hh s) _) _ hA.le
    intro k l
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hleft s L Fin.revPerm 0 0 0 0 k l)
  · intro i j u
    rw [mul_assoc]
    refine Product.transport_free hp (Product.Sine.pt_shifts _ _ _ (hh s) _) _ _ (by positivity) ?_ i j
    exact fun k l => (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hright s u L false k l)
  intro i
  simp only [pD]
  rw [(quot_wron_sin false M L t a g (f L i) ζ).1]
  have hact := sine_remainder (M:=M) e (hn s) ((JointZ.sine ht hj).1 L i).1
  rw [hpt] at hact
  rw [hpt]
  exact hact

#print axioms mean_sup_ends_easyAxis_all_lengths
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end

-- Adapted from AFRUPaper.lean
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang _root_.XXZ.AnnalsGibbs.TBA.Inv
open Inversion.Reorder.Fusion.Selection (Frame)
open Inversion.Reorder.Fusion

private theorem uniform_rate_le_all {C D γ δ : ℝ} (hC : 0 < C) (hD : C ≤ D) (hd : δ ≤ γ) (L : ℕ) :
    ENNReal.ofReal (C * Real.exp (-(γ * L))) ≤ ENNReal.ofReal (D * Real.exp (-(δ * L))) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul hD
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))))
    (Real.exp_pos _).le (hC.le.trans hD))


section
variable {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K)
  {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {D : ℕ} (hD : 2 ≤ D)

include hε hK h0 h1 in
theorem mean_sup_uniform_plane_all_lengths {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧  ∀ (per : Bool) (a g : ℝ), (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint per L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α j) (dimR α j) L
          (f L i) ζ - 1‖ₑ) ∂gibbs per (π*α) a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨A,γ,hA,hγ,h₁⟩ := mean_sup_ends_plane_all_lengths hε β hK h0 h1 hj hj2 hKU
  obtain ⟨B,δ,hB,hδ,h₂⟩ := mean_sup_twist_plane_all_lengths hε β hK h0 h1 hj hj2 hKU
  refine ⟨max A B,min γ δ,hA.trans_le (le_max_left _ _),lt_min hγ hδ,
    fun per a g ha m V f _ h L hL hm hm' b hb => ?_⟩
  cases per
  · exact (h₁ a g (ha rfl).1 (ha rfl).2 m V f h L hL hm hm' b hb).trans
      (uniform_rate_le_all hA (le_max_left _ _) (min_le_left _ _) L)
  · exact (h₂ a g m V f h L hL hm hm' b hb).trans
      (uniform_rate_le_all hB (le_max_right _ _) (min_le_right _ _) L)

include hε hK h0 h1 in
theorem mean_sup_uniform_cstar_all_lengths {J : ℕ} (hJ : Complete α J) (hKU : K ⊆ offLines (π * (row α J).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧  ∀ (per : Bool) (a g : ℝ), (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint per L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖cD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α J) (dimR α J) L (f L i) ζ‖ₑ) ∂gibbs per (π*α) a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨A,γ,hA,hγ,h₁⟩ := mean_sup_ends_cstar_all_lengths hε β hK h0 h1 hJ hKU
  obtain ⟨B,δ,hB,hδ,h₂⟩ := mean_sup_twist_cstar_all_lengths hε β hK h0 h1 hJ hKU
  refine ⟨max A B,min γ δ,hA.trans_le (le_max_left _ _),lt_min hγ hδ,
    fun per a g ha m V f _ h L hL hm hm' b hb => ?_⟩
  cases per
  · exact (h₁ a g (ha rfl).1 (ha rfl).2 m V f h L hL hm hm' b hb).trans
      (uniform_rate_le_all hA (le_max_left _ _) (min_le_left _ _) L)
  · exact (h₂ a g m V f h L hL hm hm' b hb).trans
      (uniform_rate_le_all hB (le_max_right _ _) (min_le_right _ _) L)

include hε hK hD in
theorem mean_sup_uniform_isotropic_all_lengths (hKU : K ⊆ offLines 1 {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧  ∀ (per : Bool) (a g : ℝ), (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends per a g) id (fun _ => 1) Complex.I 1 0 D L (f L i) ζ - 1‖ₑ) ∂gibbsD 1 per a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨A,γ,hA,hγ,h₁⟩ := mean_sup_ends_isotropic_all_lengths hε β hK hD hKU
  obtain ⟨B,δ,hB,hδ,h₂⟩ := mean_sup_twist_isotropic_all_lengths hε β hK hD hKU
  refine ⟨max A B,min γ δ,hA.trans_le (le_max_left _ _),lt_min hγ hδ,
    fun per a g ha m V f _ h L hL hm hm' b hb => ?_⟩
  cases per
  · exact (h₁ a g (ha rfl).1 (ha rfl).2 m V f h L hL hm hm' b hb).trans
      (uniform_rate_le_all hA (le_max_left _ _) (min_le_left _ _) L)
  · exact (h₂ a g m V f h L hL hm hm' b hb).trans
      (uniform_rate_le_all hB (le_max_right _ _) (min_le_right _ _) L)

include hε hK hD in
theorem mean_sup_uniform_easyAxis_all_lengths {Δ : ℝ} (hΔ : 1 < Δ) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧  ∀ (per : Bool) (a g : ℝ), (per = false → |a| ≤ β ∧ |g| ≤ β) → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
        (⨆ ζ : K, ‖pD (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (Real.arcosh Δ) 0 D L (f L i) ζ - 1‖ₑ) ∂gibbsD Δ per a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨A,γ,hA,hγ,h₁⟩ := mean_sup_ends_easyAxis_all_lengths hε β hK hD hΔ hKU
  obtain ⟨B,δ,hB,hδ,h₂⟩ := mean_sup_twist_easyAxis_all_lengths hε β hK hD hΔ hKU
  refine ⟨max A B,min γ δ,hA.trans_le (le_max_left _ _),lt_min hγ hδ,
    fun per a g ha m V f _ h L hL hm hm' b hb => ?_⟩
  cases per
  · exact (h₁ a g (ha rfl).1 (ha rfl).2 m V f h L hL hm hm' b hb).trans
      (uniform_rate_le_all hA (le_max_left _ _) (min_le_left _ _) L)
  · exact (h₂ a g m V f h L hL hm hm' b hb).trans
      (uniform_rate_le_all hB (le_max_right _ _) (min_le_right _ _) L)

end

/-- For α = p/s in lowest terms the last row exists. Both estimates
hold on any compact subset of the indicated region |Im ζ| < π/s with Re ζ ≠ 0. -/
theorem mean_sup_uniform_last_row_all_lengths {ε : ℝ} (hε : 0 < ε) (β : ℝ)
    {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {p s : ℕ} (hs : 0 < s)
    (hc : p.Coprime s) (hα : α = p / s)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (π / s) {0}) :
    ∃ J, Complete α J ∧ dimR α J = s ∧ ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ (per : Bool) (a g : ℝ), (per = false → |a| ≤ β ∧ |g| ≤ β) →
      ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint per L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ 2, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β →
        (∫⁻ i, (⨆ ζ : K, ‖pD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I)
            (π*α) (Ang.phD α J) s L (f L i) ζ - 1‖ₑ) ∂gibbs per (π*α) a g V b L ≤
          ENNReal.ofReal (C * Real.exp (-(γ * L)))) ∧
        (∫⁻ i, (⨆ ζ : K, ‖cD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I)
            (π*α) (Ang.phD α J) s L (f L i) ζ‖ₑ) ∂gibbs per (π*α) a g V b L ≤
          ENNReal.ofReal (C * Real.exp (-(γ * L)))) := by
  obtain ⟨J,hJ⟩ := Plane.exists_complete p s hs hα h0 h1
  have hdim : dimR α J = s := by
    subst α
    exact Plane.dim_last hs hc hJ.isLen
  have hU : K ⊆ offLines (π * (row α J).c) {0} := by rwa [Res.last_width hJ, hdim]
  obtain ⟨C,γ,hC,hγ,hP⟩ := mean_sup_uniform_plane_all_lengths hε β hK h0 h1
    (j := J) (by exact_mod_cast hJ.isLen.one_le) hJ.isLen.eq_len.le hU
  obtain ⟨D,δ,hD,hδ,hF⟩ := mean_sup_uniform_cstar_all_lengths hε β hK h0 h1 hJ hU
  rw [hdim] at hP hF
  refine ⟨J,hJ,hdim,max C D,min γ δ,hC.trans_le (le_max_left _ _),lt_min hγ hδ,
    fun per a g ha m V f _ h L hL h₁ h₂ b hb => ?_⟩
  exact ⟨(hP per a g ha m V f h L hL h₁ h₂ b hb).trans
      (uniform_rate_le_all hC (le_max_left _ _) (min_le_left _ _) L),
    (hF per a g ha m V f h L hL h₁ h₂ b hb).trans
      (uniform_rate_le_all hD (le_max_right _ _) (min_le_right _ _) L)⟩


#print axioms mean_sup_uniform_plane_all_lengths
#print axioms mean_sup_uniform_cstar_all_lengths
#print axioms mean_sup_uniform_isotropic_all_lengths
#print axioms mean_sup_uniform_easyAxis_all_lengths
#print axioms mean_sup_uniform_last_row_all_lengths
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
