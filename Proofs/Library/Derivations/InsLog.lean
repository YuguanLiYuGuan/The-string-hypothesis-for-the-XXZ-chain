import AFOInsVariance

/-! The precise logarithmic window and a logarithmic distance sufficient for
both the one-point and the connected two-point estimates. -/
set_option maxHeartbeats 1400000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
open XXZ.AnnalsGibbs.TBA.Bridge.Steps
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Gibbs Gibbs.Centered Gibbs.Bond Gibbs.Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (Both Aux diffF diffF_preserves atLength atLength_succ firstF prependId transport)
open AxPass

variable {n L k m : ℕ} {δ C γ P B D : ℝ}

def width (δ : ℝ) (L : ℕ) := ⌈(2/δ)*Real.log L⌉₊
def radius (C γ δ : ℝ) (L : ℕ) := Gibbs.Centered.gap C γ (2/δ + 2) L
def factor (C γ δ : ℝ) := 2/δ + 2 + 3 * (gapCoeff C γ (2/δ + 2) + 1)
def sizeR (P : ℝ) (L : ℕ) := P * Real.sqrt ((L:ℝ) * Real.log L)
def normCost (P B D : ℝ) := Real.sqrt ((8*P+6)*B^2) + (6*B+D)

theorem factor_ge (hc : 1 ≤ C) (hg : 0 < γ) (hd : 0 < δ) :
    2 ≤ factor C γ δ := by
  have := gapCoeff_pos hc hg (show 0 ≤ 2/δ + 2 by positivity)
  unfold factor
  linarith [show 0 < 2/δ by positivity]

theorem log_lower (hL : 2 ≤ L) : 1 ≤ 2*Real.log L := by
  have := Real.log_le_log two_pos (show (2:ℝ) ≤ L by exact_mod_cast hL)
  linarith [Real.log_two_gt_d9]

theorem size_bound (hL : 2 ≤ L) (hP : 2 ≤ P) :
    1 ≤ P * Real.log L ∧ P * Real.log L ≤ sizeR P L ∧
    Real.sqrt ((L:ℝ)*Real.log L) ≤ sizeR P L := by
  have hl := log_lower hL
  have hpos : 0 < Real.log L := by linarith
  have h₀ : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hu := Real.log_le_sub_one_of_pos h₀
  refine ⟨hl.trans (by gcongr), mul_le_mul_of_nonneg_left ?_ (by linarith),
    le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)⟩
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by linarith) hpos.le

theorem width_decay (hL : 2 ≤ L) (hd : 0 < δ) :
    (L:ℝ)^2 * Real.exp (-δ * width δ L) ≤ 1 := by
  have h₀ : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h : 2 * Real.log L ≤ δ * width δ L := by
    have hh := mul_le_mul_of_nonneg_left (Nat.le_ceil ((2/δ)*Real.log L)) hd.le
    rwa [← mul_assoc,mul_div_cancel₀ _ hd.ne'] at hh
  rw [← Real.exp_log (pow_pos h₀ 2),Real.log_pow,← Real.exp_add,Real.exp_le_one_iff]
  norm_num
  linarith

theorem width_scaled (hL : 2 ≤ L) (hn : n ≤ L) (hd : 0 < δ) :
    (n:ℝ) * Real.exp (-δ * width δ L) ≤ 1 := by
  have h₀ : (2:ℝ) ≤ L := by exact_mod_cast hL
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (width_decay hL hd)
  exact (Nat.cast_le.mpr hn).trans (by nlinarith)

theorem windows (hL : 2 ≤ L) (hc : 1 ≤ C) (hg : 0 < γ) (hd : 0 < δ) :
    let k := width δ L
    let m := radius C γ δ L
    let P := factor C γ δ
    (k:ℝ) ≤ P * Real.log L ∧ (m:ℝ) ≤ P * Real.log L ∧
    (L:ℝ) * Gibbs.Centered.remainder C γ (k+1) m ≤ 1 := by
  have hl := log_lower hL
  have hpos : 0 < Real.log L := by linarith
  have hd' : 0 < 2/δ := by positivity
  have ha := gapCoeff_pos hc hg (show 0 ≤ 2/δ + 2 by positivity)
  have hk : (width δ L:ℝ) ≤ (2/δ)*Real.log L + 1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ (2/δ)*Real.log L by positivity)).le
  have hL' : 1 ≤ L := by omega
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold factor
    linarith [mul_pos ha hpos]
  · have hm := cutoff_upper hL' ha.le
    unfold radius Gibbs.Centered.gap factor
    unfold Gibbs.Centered.scale at hm
    linarith [mul_le_mul_of_nonneg_left hl ha.le, mul_pos hd' hpos]
  · apply gap_exp hL' hc hg
    rw [Nat.cast_add,Nat.cast_one]
    unfold Gibbs.Centered.scale
    linarith

theorem cost_limit (hL : 2 ≤ L) (hP : 2 ≤ P) (hn : n ≤ L)
    (hk : (k:ℝ) ≤ P*Real.log L) (hm : (m:ℝ) ≤ P*Real.log L)
    (hb : 0 ≤ B) (hd : 0 ≤ D) :
    windowCost n k m B D ≤ normCost P B D * sizeR P L := by
  obtain ⟨h1,h2,h3⟩ := size_bound hL hP
  have hr := h1.trans h2
  have hlog := log_lower hL
  have hp : 0 < P := by linarith
  have hv : Real.sqrt (n * ((4 * ((k+m:ℕ):ℝ) + 3) * B^2)) ≤
      Real.sqrt ((8*P+6)*B^2) * sizeR P L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [show (8*P+6)*B^2 * ((L:ℝ)*Real.log L) = (L:ℝ) * (((8*P+6)*Real.log L) * B^2) by ring]
    exact mul_le_mul (Nat.cast_le.mpr hn) (mul_le_mul_of_nonneg_right (by rw [Nat.cast_add]; linarith)
      (sq_nonneg B)) (by positivity) (Nat.cast_nonneg _)
  unfold windowCost normCost
  rw [add_mul _ _ (sizeR P L)]
  refine add_le_add hv ?_
  have ha : 4*(m:ℝ)+k+1 ≤ 6*sizeR P L := by linarith
  linarith only [mul_le_mul_of_nonneg_right ha hb, mul_le_mul_of_nonneg_left hr hd]

theorem normalize (hL : 2 ≤ L) :
    (L:ℝ)⁻¹ * Real.sqrt ((L:ℝ)*Real.log L) = Real.sqrt (Real.log L / L) := by
  have h : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  rw [← Real.sqrt_sq (show 0 ≤ (L:ℝ)⁻¹ by positivity),← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

#print axioms width_decay
#print axioms width_scaled
#print axioms windows
#print axioms cost_limit
#print axioms normalize
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
end

