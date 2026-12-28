import XXZ.PhaseFourFusionEstimates
import XXZ.PhaseFourFusionSelect

/-! Taking logarithms after removing the exceptional set. The orders of
the approximating chains need not be the same for the two sequences. -/
noncomputable section
open Filter Real
open scoped Topology
namespace XXZ.Step70.Fusion
variable {x H : ℤ → ℝ} {F : ℕ → Data} {φ : ℕ → ℕ} {i j : ℤ}

def rlog (n : ℕ) (z : ℂ) := log ‖z‖/(2*n)

lemma good_zero (hφ : Tendsto φ atTop atTop)
    (h : ∀ᶠ n in atTop, (F (φ n)).Good (1/64) i j) :
    Tendsto (fun n => rlog (φ n) ((F (φ n)).Z i j)) atTop (𝓝 0) := by
  have hv : Tendsto (fun n => (2:ℝ)*φ n) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds.div_atTop hv (a:=log (1/2)))
    (tendsto_const_nhds.div_atTop hv (a:=log 2))
  · filter_upwards [h] with n hn
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply log_le_log (by norm_num)
    unfold Data.Good at hn
    linarith [norm_sub_norm_le ((F (φ n)).Z i j) 1,
      norm_sub_norm_le (1:ℂ) ((F (φ n)).Z i j),norm_sub_rev (1:ℂ) ((F (φ n)).Z i j),
      norm_one (α:=ℂ),norm_nonneg ((F (φ n)).W i j-1)]
  · filter_upwards [h] with n hn
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hl := norm_sub_norm_le ((F (φ n)).Z i j) 1
    have hu := norm_sub_norm_le (1:ℂ) ((F (φ n)).Z i j)
    rw [norm_sub_rev] at hu
    rw [norm_one] at hl hu
    unfold Data.Good at hn
    have h₀ := norm_nonneg ((F (φ n)).W i j-1)
    exact log_le_log (by linarith) (by linarith)

def Relations (x H : ℤ → ℝ) (l r : ℕ → ℤ → ℝ) :=
  ∀ i j, Allowed x i j →
    Tendsto (fun n => l n j-r n i) atTop (𝓝 (mainA H i j-H i))

def L (F : ℕ → Data) (φ : ℕ → ℕ) (n : ℕ) (i : ℤ) := rlog (φ n) ((F (φ n)).l i)
def R (F : ℕ → Data) (φ : ℕ → ℕ) (n : ℕ) (i : ℤ) := rlog (φ n) ((F (φ n)).r i)

lemma relations (h : Rates F x H) (hφ : Tendsto φ atTop atTop)
    (hg : ∀ i j, Allowed x i j → ∀ᶠ n in atTop, (F (φ n)).Good (1/64) i j) :
    Relations x H (L F φ) (R F φ) := by
  intro i j ha
  have hv := (((h.left i j ha).2.sub (h.source i).2).comp hφ).sub
    (good_zero hφ (hg i j ha))
  rw [sub_zero] at hv
  apply hv.congr'
  filter_upwards [hφ.eventually (h.regular i),hφ.eventually (h.regular j),
    hφ.eventually (h.left i j ha).1] with n hi hj hA
  dsimp only [Function.comp_apply, L, R, rlog, Data.Z]
  rw [norm_div,norm_mul,norm_mul,
    log_div (by exact mul_ne_zero (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hi.2.1))
      (by exact mul_ne_zero (norm_ne_zero_iff.mpr hi.2.2) (norm_ne_zero_iff.mpr hj.1)),
    log_mul (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hi.2.1),
    log_mul (norm_ne_zero_iff.mpr hi.2.2) (norm_ne_zero_iff.mpr hj.1)]
  ring

theorem difference {l r l' r' : ℕ → ℤ → ℝ} (hx : Geometry x)
    (h : Relations x H l r) (h' : Relations x H l' r') :
    Tendsto (fun n => (r n 0-l n 0)-(r' n 0-l' n 0)) atTop (𝓝 0) := by
  obtain ⟨i,j,hl,hr,h₀⟩ := hx.around
  have hh := (((h i j h₀).sub (h i 0 hl)).sub (h 0 j hr)).sub
    (((h' i j h₀).sub (h' i 0 hl)).sub (h' 0 j hr))
  rw [sub_self] at hh
  exact hh.congr (fun _ => by ring)

end XXZ.Step70.Fusion
end
