import StringsIX.XiProbability
import StringsIX.OpSegControl

/-! Strict comparisons, Lemma 5.1. Estimate the logarithms of the
two factors by induction, allowing the sampling law to change along
the path. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open Filter
open scoped Topology

def weight (d : ℕ) : ℝ := (d-1:ℝ)/(2*d)
def origin (d : ℕ) (a b : ℝ) := (1-weight d)*a + weight d*b

private theorem wt {d : ℕ} (hd : 0 < d) : weight d < 1/2 := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [weight,div_lt_iff₀ (by positivity)]
  linarith

private theorem mono_wt {d D : ℕ} (hd : 0 < d) (h : d ≤ D) :
    weight d ≤ weight D := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hq : (d:ℝ) ≤ D := by exact_mod_cast h
  have ht := hp.trans_le hq
  rw [weight,weight,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem gains {u v D : ℕ} (hu : 0 < u) (hv : 0 < v) (hd : D = u+v)
    {a b e : ℝ} (ha : e < a) (hb : e < b) :
    origin u e a + origin v e b - e < origin D a b ∧
    origin u e a + origin v e b - e < origin D b a := by
  have hw := wt (d:=D) (by omega)
  have h₁ := mul_pos (show 0 < 1-weight D-weight u by linarith [wt hu]) (sub_pos.mpr ha)
  have h₂ := mul_pos (show 0 < 1-weight D-weight v by linarith [wt hv]) (sub_pos.mpr hb)
  have h₃ := mul_nonneg (sub_nonneg.mpr (mono_wt (D:=D) hu (by omega))) (sub_nonneg.mpr ha.le)
  have h₄ := mul_nonneg (sub_nonneg.mpr (mono_wt (D:=D) hv (by omega))) (sub_nonneg.mpr hb.le)
  unfold origin
  constructor <;> linarith

variable {α : Type*} {l : Filter α} {s : α → ℝ} {q h : α → ℕ → ℂ}
  {i k j : ℕ}

def Rate (l : Filter α) (s : α → ℝ) (f : α → ℂ) (x : ℝ) : Prop :=
  Tendsto (fun n => Real.log ‖f n‖ / s n) l (𝓝 x)

theorem xi_rate {c d a b : ℝ}
    (hc : Rate l s (fun n => C (q n) (h n) i k) c)
    (hd : Rate l s (fun n => C (q n) (h n) k j) d)
    (hb : Rate l s (fun n => B (q n) (h n) i k) b)
    (ha : Rate l s (fun n => A (q n) (h n) k j) a)
    (hn : ∀ᶠ n in l, C (q n) (h n) i k ≠ 0 ∧ C (q n) (h n) k j ≠ 0 ∧
      p (q n) (h n) i k ≠ 0 ∧ p (q n) (h n) k j ≠ 0) :
    Rate l s (fun n => xi (q n) (h n) i k j) (c + d - (b + a)) := by
  unfold Rate at *
  apply ((hc.add hd).sub (hb.add ha)).congr'
  filter_upwards [hn] with n hn
  obtain ⟨h1,h2,h3,h4⟩ := hn
  have h5 := (factors_ne h3).1.2
  have h6 := (factors_ne h4).1.1
  dsimp only [xi]
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr (mul_ne_zero h1 h2))
    (norm_ne_zero_iff.mpr (mul_ne_zero h5 h6)),norm_mul,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2),
    Real.log_mul (norm_ne_zero_iff.mpr h5) (norm_ne_zero_iff.mpr h6),
    sub_div,add_div,add_div]

theorem parent_rate (hs : Tendsto s l atTop)
    {a b e : ℝ}
    (hb : Rate l s (fun n => B (q n) (h n) i k) b)
    (ha : Rate l s (fun n => A (q n) (h n) k j) a)
    (he : Rate l s (fun n => h n k) e)
    (hn : ∀ᶠ n in l, Conditions (q n) (h n) i k j)
    (hx : Tendsto (fun n => xi (q n) (h n) i k j) l (𝓝 0)) :
    Rate l s (fun n => C (q n) (h n) i j) (b + a - e) ∧
    ∀ᶠ n in l, C (q n) (h n) i j ≠ 0 := by
  have hp : Tendsto (fun n => 1-xi (q n) (h n) i k j) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℂ))).sub hx
  have H := hn.and (hp.eventually_ne one_ne_zero)
  refine ⟨?_,H.mono fun n hh => C_ne hh.1 hh.2⟩
  unfold Rate at *
  have hh := ((hb.add ha).sub he).add ((hp.norm.log (by simp)).div_atTop hs)
  rw [add_zero] at hh
  exact hh.congr' (H.mono fun n h' => (log_C h'.1 h'.2 _).symm)

#print axioms gains
#print axioms xi_rate
#print axioms parent_rate
end XXZ.StringsIX.Segment
end
