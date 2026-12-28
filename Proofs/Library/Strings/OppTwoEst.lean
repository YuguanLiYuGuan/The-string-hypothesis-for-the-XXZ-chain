import StringsIX.OppIncrBounds

/-! Two cuts reduce a centred derivative to a scalar sum and errors from
two boundary segments. The estimate is uniform in all three lengths. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open scoped Matrix.Norms.L2Operator
open Gibbs.Centered
open Filter hiding join
open scoped Topology
set_option maxHeartbeats 740000

variable {M n : ℕ} {η u : ℂ}


variable {b z w Δ B K δ : ℝ} {hp : Interior M η}

variable {d : ℂ} {m k : ℕ} {R H T : ℝ}

def outCost (M : ℕ) (B K H T : ℝ) : ℝ :=
  size M * (Real.sqrt K * (B*H) * B) +
    Real.sqrt K * (B*H + B*(B*H)) + B*T

theorem Caps.output (h : Caps hp u b w Δ B K δ) (hg : Spin.scalar M η u ≠ 0)
    (hd : 1+‖d‖ ≤ H) (hm : (m:ℝ) ≤ R) (hk : k * Real.exp (-δ*m) ≤ R)
    (ht : Both (rootAt b w Δ) (traceD hp u d (k+m)) (T * R)) (i : Aux M) :
    Both (rootAt b w Δ) (columnD M η u d (k+m) i) (outCost M B K H T * R) := by
  have hH : 0 < H := (by positivity : 0 < 1+‖d‖).trans_le hd
  have hB := h.pos
  have hS := size_pos M
  have hK := h.kg
  have hcm : Both (rootAt b w Δ) (columnD M η u d m i) (B*H*R) :=
    Both.of_norm ((h.col m d i).trans (by gcongr))
  have htm : Both (rootAt b w Δ) (traceD hp u d m) (B*H*R) :=
    Both.of_norm ((h.tr m d).trans (by gcongr))
  have hck (j : Aux M) : Both (rootAt b w Δ) (columnD M η u d k j) (B*H*k) :=
    Both.of_norm ((h.col k d j).trans (by gcongr))
  have hid : Both (rootAt b w Δ) (1:Physical k) 1 := Both.of_norm (by simp)
  rw [cut_output hp hg]
  refine (((Both.sum fun j => (hck j).attach (h.res m i j) hK.le h.cut).plus
    (hid.attach (hcm.minus (htm.scale (h.unit i))) hK.le h.cut)).plus
    (ht.scale (h.unit i))).le ?_
  have he := mul_le_mul_of_nonneg_left hk (show 0 ≤ size M * (Real.sqrt K*(B*H)*B)
    by positivity)
  unfold outCost
  unfold size at he ⊢
  linarith only [he]

def twoCost (M : ℕ) (B K H T : ℝ) : ℝ :=
  size M * (Real.sqrt K * (B*H) * B) +
  size M * (Real.sqrt K * B * (B*H)) +
  Real.sqrt K * B * outCost M B K H T

theorem Caps.two (h : Caps hp u b w Δ B K δ) (hg : Spin.scalar M η u ≠ 0)
    (hd : 1+‖d‖ ≤ H) (hm : (m:ℝ) ≤ R) (hk : ((k+m:ℕ):ℝ) * Real.exp (-δ*m) ≤ R)
    (ht : Both (rootAt b w Δ) (traceD hp u d (k+m)) (T * R)) (i j : Aux M) :
    Both (rootAt b w Δ) (derivPass M η u d (m+(k+m)) i j) (twoCost M B K H T * R) := by
  have hH : 0 < H := (by positivity : 0 < 1+‖d‖).trans_le hd
  have hB := h.pos
  have hS := size_pos M
  have hK := h.kg
  have h₀ : k * Real.exp (-δ*m) ≤ R :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right k m)
      (Real.exp_pos _).le) hk
  have hc := h.output hg hd hm h₀ ht i
  have hdm (a : Aux M) : Both (rootAt b w Δ) (derivPass M η u d m a j) (B*H*R) :=
    Both.of_norm ((h.der m d a j).trans (by gcongr))
  have hdn (a : Aux M) : Both (rootAt b w Δ) (derivPass M η u d (k+m) i a)
      (B*H*((k+m:ℕ):ℝ)) := Both.of_norm ((h.der (k+m) d i a).trans (by gcongr))
  rw [cut_input hp]
  refine (((Both.sum fun a => (hdm a).attach (Both.of_norm (h.norm _ _ _)) hK.le h.cut).plus
    (Both.sum fun a => (h.res m a j).attach (hdn a) hK.le h.cut)).plus
    ((Both.of_norm (h.row m j)).attach hc hK.le h.cut)).le ?_
  have he := mul_le_mul_of_nonneg_left hk (show 0 ≤ size M * (Real.sqrt K*B*(B*H))
    by positivity)
  unfold twoCost
  unfold size at he ⊢
  linarith only [he]

#print axioms Caps.two
end XXZ.StringsIX.Resonance.Opp
end
