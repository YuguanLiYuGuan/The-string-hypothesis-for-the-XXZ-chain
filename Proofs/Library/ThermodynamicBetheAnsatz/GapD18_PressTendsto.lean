import AnnalsGibbs.ClaudeTBAGapD17
import AnnalsGibbs.ClaudeTBAGapD4
import Mathlib.Analysis.Subadditive

/-!
Existence of the pressure p(b,z) = lim L⁻¹ log Z_L of (1.2) for all real Δ, b, z (01_statement.tex, l. 19-26).

For free ends log Z_L + C is subadditive and log Z_L - C is superadditive in L, with C = 2|b|(1+|Δ|/2).  So the limit exists and
|log Z_L - Lp| ≤ C for every L.  Every other choice of J ≠ 0, of h, of the end fields, of the twist and of the kind of ends
changes log Z_L by a bounded amount.  Hence p depends only on Δ, b and z.  It is even in z, does not change if (Δ,b) is replaced
by (-Δ,-b), and is Lipschitz in Δ with the constant |b|.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Chain

/-- **Free ends**: there is a number p with |log Z_L - Lp| ≤ 2|b|(1+|Δ|/2) for every L ≥ 0. -/
theorem logZ_limit (Δ b z : ℝ) : ∃ p : ℝ, ∀ L : ℕ, |logZ Δ b z L - L * p| ≤ 2 * |b| * cb Δ := by
  have cut := logZ_cut Δ b z
  have hC0 : 0 ≤ 2 * |b| * cb Δ := by have := cb_nonneg Δ; positivity
  generalize 2 * |b| * cb Δ = C at cut hC0 ⊢
  generalize logZ Δ b z = Z at cut ⊢
  have z0 : |Z 0| ≤ C := by
    have h := cut 0 0
    rwa [add_zero, show Z 0 - (Z 0 + Z 0) = -Z 0 by ring, abs_neg] at h
  have growth : ∀ N : ℕ, |Z N| ≤ N * (|Z 1| + C) + C := fun N => by
    induction N with
    | zero => simpa using z0
    | succ N ih =>
      have h1 := abs_add_le (Z (N+1) - (Z N + Z 1)) (Z N + Z 1)
      rw [sub_add_cancel] at h1
      have h2 := abs_add_le (Z N) (Z 1)
      have h3 := cut N 1
      push_cast
      linarith
  have hu : Subadditive fun N => Z N + C := fun m n => by
    have h := (abs_le.1 (cut m n)).2
    linarith
  have hv : Subadditive fun N => -Z N + C := fun m n => by
    have h := (abs_le.1 (cut m n)).1
    linarith
  have bd : ∀ w : ℕ → ℝ, (∀ N : ℕ, -(N * (|Z 1| + C) + C) ≤ w N) → BddBelow (range fun N : ℕ => w N / N) := fun w hw => by
    refine ⟨-(|Z 1| + C + C), ?_⟩
    rintro _ ⟨N, rfl⟩
    have h0 := abs_nonneg (Z 1)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.cast_zero, div_zero]
      linarith
    · have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      change _ ≤ w N / N
      rw [le_div_iff₀ (by linarith)]
      nlinarith [hw N]
  have bu := bd (fun N => Z N + C) fun N => by linarith [(abs_le.1 (growth N)).1]
  have bv := bd (fun N => -Z N + C) fun N => by linarith [(abs_le.1 (growth N)).2]
  have h0 : hu.lim + hv.lim = 0 := by
    refine tendsto_nhds_unique ((hu.tendsto_lim bu).add (hv.tendsto_lim bv))
      ((tendsto_const_div_atTop_nhds_zero_nat (2*C)).congr fun N => ?_)
    rw [← add_div]
    congr 1
    ring
  refine ⟨hu.lim, fun L => ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simpa using z0
  · have hL' : (0:ℝ) < L := by exact_mod_cast hL
    have h1 := hu.lim_le_div bu hL.ne'
    have h2 := hv.lim_le_div bv hL.ne'
    rw [le_div_iff₀ hL'] at h1 h2
    rw [show hv.lim = -hu.lim by linarith] at h2
    rw [abs_le]
    constructor <;> linarith

/-- **The pressure p(b,z)** of (1.2) at the anisotropy Δ. -/
def press (Δ b z : ℝ) : ℝ := (logZ_limit Δ b z).choose

theorem press_spec (Δ b z : ℝ) (L : ℕ) : |logZ Δ b z L - L * press Δ b z| ≤ 2 * |b| * cb Δ :=
  (logZ_limit Δ b z).choose_spec L

/-- **The pressure exists and does not depend on the boundary terms** (01_statement.tex, (1.2) and l. 26): |log Z_L - Lp| is at
most |b|(c + 4(1+|Δ|/2)) for every L ≥ 2, where c depends on J, h_±, Δ and not on the twist, on h, on z or on L. -/
theorem press_bound {J : ℝ} (hJ : J ≠ 0) (h hL hR φ : ℝ) (per : Bool) (Δ b z : ℝ) (n : ℕ) :
    |Real.log (Zp J h hL hR φ per Δ b z n) - (n+2 : ℕ) * press Δ b z| ≤ |b| * (cB J hL hR Δ + 4 * cb Δ) := by
  have h1 := log_Z_boundary hJ one_ne_zero h hL hR φ 0 0 0 0 per false Δ b z n
  have h2 := press_spec Δ b z (n+2)
  have h3 : logZ Δ b z (n+2) = Real.log (Zp 1 0 0 0 0 false Δ b z n) := by
    unfold logZ Zp
    rw [freeX_expo]
    rfl
  rw [h3] at h2
  have h4 : cB 1 0 0 Δ = 2 * cb Δ := by simp [cB]
  rw [h4] at h1
  have h5 := abs_sub_le (Real.log (Zp J h hL hR φ per Δ b z n)) (Real.log (Zp 1 0 0 0 0 false Δ b z n))
    ((n+2 : ℕ) * press Δ b z)
  linarith

/-- **p = lim L⁻¹ log Z_L** for all real Δ, b, z, every J ≠ 0, all fields, both kinds of ends and all twists, also twists that
depend on L. -/
theorem press_tendsto {J : ℝ} (hJ : J ≠ 0) (h hL hR : ℝ) (φ : ℕ → ℝ) (per : Bool) (Δ b z : ℝ) :
    Tendsto (fun n => freeE J h hL hR (φ n) per Δ b z n) atTop (𝓝 (press Δ b z)) := by
  have h1 : Tendsto (fun n : ℕ => |b| * (cB J hL hR Δ + 4 * cb Δ) / ((n+2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => |b| * (cB J hL hR Δ + 4 * cb Δ) / (n : ℝ)) 2).2
      (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h1
  have hn : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
  rw [Real.dist_eq, le_div_iff₀ hn, ← abs_of_pos hn, ← abs_mul]
  refine le_trans (le_of_eq (congrArg abs ?_)) (press_bound hJ h hL hR (φ n) per Δ b z n)
  unfold freeE
  field_simp

/-- **Two forms of the premise p = P**: L⁻¹ log Z_L tends to P for one choice of the boundary terms if and only if the pressure
is the function P. -/
theorem press_iff {J : ℝ} (hJ : J ≠ 0) (h hL hR φ : ℝ) (per : Bool) (Δ : ℝ) (P : ℝ → ℝ → ℝ) :
    (∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (P b z))) ↔ ∀ b z, press Δ b z = P b z :=
  ⟨fun H b z => tendsto_nhds_unique (press_tendsto hJ h hL hR (fun _ => φ) per Δ b z) (H b z),
    fun H b z => H b z ▸ press_tendsto hJ h hL hR (fun _ => φ) per Δ b z⟩

/-- **p is even in z** (spin reversal). -/
theorem press_even (Δ b z : ℝ) : press Δ b (-z) = press Δ b z :=
  pressure_even_eq one_ne_zero (fun b z => press_tendsto one_ne_zero 0 0 0 (fun _ => 0) false Δ b z) b z

/-- **The other sign of Δ** (01_statement.tex, l. 32-38): the pressure at (-Δ,-b,z) is the one at (Δ,b,z). -/
theorem press_neg (Δ b z : ℝ) : press (-Δ) (-b) z = press Δ b z :=
  tendsto_nhds_unique
    (pressure_neg (P := press (-Δ)) one_ne_zero (fun b z => press_tendsto one_ne_zero 0 0 0 (fun _ => 0) false (-Δ) b z) b z)
    (press_tendsto one_ne_zero 0 0 0 (fun _ => 0) false Δ b z)

/-- |p(Δ) - p(Δ')| ≤ |b||Δ - Δ'|. -/
theorem press_lip (Δ Δ' b z : ℝ) : |press Δ b z - press Δ' b z| ≤ |b| * |Δ - Δ'| :=
  pressure_lip one_ne_zero 0 0 0 0 false (press_tendsto one_ne_zero 0 0 0 (fun _ => 0) false Δ b z)
    (press_tendsto one_ne_zero 0 0 0 (fun _ => 0) false Δ' b z)

#print axioms logZ_limit
#print axioms press_bound
#print axioms press_tendsto
#print axioms press_iff
#print axioms press_even
#print axioms press_neg
#print axioms press_lip

end XXZ.AnnalsGibbs.TBA.Chain
end
