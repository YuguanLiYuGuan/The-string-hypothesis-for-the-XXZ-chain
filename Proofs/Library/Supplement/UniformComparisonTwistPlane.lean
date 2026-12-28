import AFRUPlane
/-! Proposition 3.6, uniform in the twist in every easy plane row. -/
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
theorem mean_sup_twist_plane {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ a g : ℝ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint true L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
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
  obtain ⟨C,κ,hC,hκ,N,hN,H⟩ := sup_box (Coord (M+1)) (le_max_right β |Real.cos (π*α)|) hε
    zero_le_one zero_le_one hA.le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ,N, fun a g m V f _ hf L hL hM₁ hM₂ b hb => ?_⟩
  rw [← gibbsD_cos]
  refine H true a g b (hb.trans (le_max_left _ _)) (by simp) m V L hL hM₁ hM₂
    (levels_plane_at (Twisted.sinh_ne hp) (hN.trans hL) (hf L))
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
theorem mean_sup_twist_cstar {J : ℕ} (hJ : Complete α J) (hKU : K ⊆ offLines (π * (row α J).c) {0}) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ a g : ℝ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint true L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → ∫⁻ i,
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
  obtain ⟨C,κ,hC,hκ,N,hN,H⟩ := sup_box (Fin (M+1)) (le_max_right β |Real.cos (π*α)|) hε
    zero_le_one zero_le_one hA.le hγ hK isOpen_interior hk
  refine ⟨C,κ,hC,hκ,N, fun a g m V f _ hf L hL hM₁ hM₂ b hb => ?_⟩
  rw [← gibbsD_cos]
  refine H true a g b (hb.trans (le_max_left _ _)) (by simp) m V L hL hM₁ hM₂
    (levels_plane_at (Twisted.sinh_ne hp) (hN.trans hL) (hf L))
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

#print axioms mean_sup_twist_plane
#print axioms mean_sup_twist_cstar
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
