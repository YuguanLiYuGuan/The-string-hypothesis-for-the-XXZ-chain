import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Analytic.Constructions

/-! Step 70, step70_fusion.md §§2,7. Pass a local uniform error
bound to one radius on a compact interval. The product estimate
also controls the two individual nonzero factors when each factor
has a separate exponential upper bound. -/
noncomputable section
open Real Set Metric Filter
open scoped Topology
namespace XXZ.Step70.Angles.Potential

theorem compact_tube {I : Set ℝ} (hI : IsCompact I) {P : ℕ → ℂ → Prop}
    (h : ∀ x ∈ I, ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ z ∈ ball (x:ℂ) r, P n z) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ x ∈ I, ∀ z ∈ ball (x:ℂ) r, P n z := by
  choose r hr hp using (fun x : I => h x x.2)
  obtain ⟨S,hS⟩ := hI.elim_finite_subcover (fun x : I => ball (x:ℝ) (r x/2))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr
      ⟨⟨x,hx⟩,mem_ball_self (half_pos (hr ⟨x,hx⟩))⟩)
  have hh : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ S, δ < r x/2 :=
    S.finite_toSet.eventually_all.mpr fun x _ =>
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos (hr x)))
  have hh' : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδ'⟩ := (hh'.and hh).exists
  have hP : ∀ᶠ n in atTop, ∀ x ∈ S, ∀ z ∈ ball ((x:ℝ):ℂ) (r x), P n z :=
    S.finite_toSet.eventually_all.mpr fun x _ => hp x
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hP] with n hn x hx z hz
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hS hx)
  apply hn y hy
  apply mem_ball.mpr
  apply (dist_triangle z (x:ℂ) _).trans_lt
  rw [dist_eq_norm (x:ℂ),←Complex.ofReal_sub,Complex.norm_real,←dist_eq_norm]
  linarith [mem_ball.mp hd,mem_ball.mp hz,hδ' y hy]

theorem exp_le_fusionError {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, exp (-c*n) ≤ exp (-((n:ℝ)^((3:ℝ)/4))) := by
  have ht := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_le_const hc,eventually_gt_atTop 0] with n hn hn'
  have h0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have he : (n:ℝ)^((3:ℝ)/4) = (n:ℝ)^(-(1/4:ℝ))*n := by
    rw [show (3:ℝ)/4 = -(1/4:ℝ)+1 by norm_num,rpow_add h0,rpow_one]
  rw [exp_le_exp,he,neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hn h0.le)

variable {n : ℕ} {x : ℂ} {K H : ℝ} {f g h : ℂ → ℂ}

/-- Both upper and lower estimates at the specified point. -/
structure LogBound (n : ℕ) (K : ℝ) (f : ℂ → ℂ) (x : ℂ) : Prop where
  analytic : AnalyticAt ℂ f x
  ne : f x ≠ 0
  bound : |log ‖f x‖| ≤ K*n

theorem LogBound.mono (hf : LogBound n K f x) (h : K ≤ H) : LogBound n H f x :=
  ⟨hf.analytic,hf.ne,hf.bound.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))⟩

theorem LogBound.mul (hf : LogBound n K f x) (hg : LogBound n H g x) :
    LogBound n (K+H) (f*g) x := by
  refine ⟨hf.analytic.mul hg.analytic,mul_ne_zero hf.ne hg.ne,?_⟩
  rw [Pi.mul_apply,norm_mul,log_mul (norm_ne_zero_iff.mpr hf.ne)
    (norm_ne_zero_iff.mpr hg.ne),add_mul]
  exact (abs_add_le _ _).trans (add_le_add hf.bound hg.bound)

theorem LogBound.div (hf : LogBound n K f x) (hg : LogBound n H g x) :
    LogBound n (K+H) (f/g) x := by
  refine ⟨hf.analytic.div hg.analytic hg.ne,div_ne_zero hf.ne hg.ne,?_⟩
  rw [Pi.div_apply,norm_div,log_div (norm_ne_zero_iff.mpr hf.ne)
    (norm_ne_zero_iff.mpr hg.ne),add_mul]
  exact (abs_sub _ _).trans (add_le_add hf.bound hg.bound)

theorem norm_ratio_log {u : ℂ} (h : ‖u-1‖ ≤ 1/2) :
    u ≠ 0 ∧ |log ‖u‖| ≤ 1 := by
  have hv := (abs_norm_sub_norm_le u 1).trans h
  rw [norm_one,abs_le] at hv
  have hu : 0 < ‖u‖ := by linarith
  have hi : ‖u‖⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hu).mpr (by linarith)
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [log_inv] at hl
  refine ⟨norm_pos_iff.mp hu,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith
  linarith [log_le_sub_one_of_pos hu]

theorem logBound_of_product (hn : 0 < n) (ha : AnalyticAt ℂ f x)
    (hf : ‖f x‖ ≤ exp (K*n)) (hg : ‖g x‖ ≤ exp (K*n)) (hh : LogBound n H h x)
    (he : ‖f x*g x/h x-1‖ ≤ 1/2) :
    LogBound n (K+|H|+1) f x := by
  obtain ⟨hne,hlog⟩ := norm_ratio_log he
  have hfn : f x ≠ 0 := fun hz => hne (by rw [hz,zero_mul,zero_div])
  have hgn : g x ≠ 0 := fun hz => hne (by rw [hz,mul_zero,zero_div])
  have hfp := norm_pos_iff.mpr hfn
  have hgp := norm_pos_iff.mpr hgn
  rw [norm_div,norm_mul,log_div (mul_pos hfp hgp).ne' (norm_ne_zero_iff.mpr hh.ne),
    log_mul hfp.ne' hgp.ne',abs_le] at hlog
  have hb := (hh.mono (le_abs_self H)).bound
  rw [abs_le] at hb
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 := mul_nonneg (abs_nonneg H) (Nat.cast_nonneg n)
  refine ⟨ha,hfn,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [(log_le_iff_le_exp hgp).mpr hg]
  linarith [(log_le_iff_le_exp hfp).mpr hf]

end XXZ.Step70.Angles.Potential
end
