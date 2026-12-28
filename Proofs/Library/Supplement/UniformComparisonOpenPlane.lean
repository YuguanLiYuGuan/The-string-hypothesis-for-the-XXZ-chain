import AFRUPlane
import AFRURemainder
/-! Ordinary and terminal open-chain estimates with varying fields. -/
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
theorem mean_sup_ends_short {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) {q : ℕ} (hcyc : (dimR α j:ℝ)*(π*α) = q*π) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ a g : ℝ, |a| ≤ β → |g| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint false L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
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
  obtain ⟨C,κ,hC,hκ,N,hN,H⟩ := sup_box (Fin (M+1) × Fin (M+1)) (le_max_right β |Real.cos (π*α)|) hε
    hF hA.le hB.le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ,N, fun a g ha hg m V f _ hf L hL hM₁ hM₂ b hb => ?_⟩
  rw [← gibbsD_cos]
  refine H false a g b (hb.trans (le_max_left _ _)) (fun _ =>
    ⟨ha.trans (le_max_left _ _), hg.trans (le_max_left _ _)⟩) m V L hL hM₁ hM₂
    (levels_plane_at (t:=π*α) hη (hN.trans hL) (hf L))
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
theorem mean_sup_ends_ordinary {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) (hnr : Real.sin ((dimR α j:ℝ)*(π*α)) ≠ 0) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ a g : ℝ, |a| ≤ β → |g| ≤ β → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint false L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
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
  obtain ⟨C,κ,hC,hκ,N,hN,H⟩ := sup_box (Terms M (M+2)) (le_max_right β |Real.cos (π*α)|) hε
    hF hA.le hB.le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ,N, fun a g ha hg m V f _ hf L hL hM₁ hM₂ b hb => ?_⟩
  rw [← gibbsD_cos]
  refine H false a g b (hb.trans (le_max_left _ _)) (fun _ =>
    ⟨ha.trans (le_max_left _ _), hg.trans (le_max_left _ _)⟩) m V L hL hM₁ hM₂
    (levels_plane_at (t:=π*α) hη (hN.trans hL) (hf L))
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

#print axioms mean_sup_ends_short
#print axioms mean_sup_ends_ordinary
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
