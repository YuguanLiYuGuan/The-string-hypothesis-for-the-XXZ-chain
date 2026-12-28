import XXZ.PhaseFourSiteLightFixed
import Mathlib.Data.Rat.Encodable

/-! Step 70 fusion, §1.1. Combine the countably many upper
estimates for a single entry with the normalized product. The
selection uses the original exceptional budget only once. -/
noncomputable section
open Real Metric Filter Finset
open scoped Topology
namespace XXZ.Step70.Fusion.Band
variable {W : ℕ → Type} [∀ n, Fintype (W n)]

def Geometric {ι : Type} (A : ℕ → ι → ℂ → Prop)
    (F : ∀ n, ℕ → ι → ℂ → W n → ℂ) : Prop :=
  ∀ (z : ℂ) (i : ι) (M : ℕ), A M i z → ∃ C r R : ℝ,
    0≤C ∧ 0≤r ∧ r<1 ∧ 0<R ∧ ∀ᶠ n in atTop,
      (∀ l, DifferentiableOn ℂ (fun w => F n M i w l) (closedBall z R)) ∧
      ∀ w ∈ sphere z R, (∑ l, ‖F n M i w l‖) ≤ C*r^(2*n/(3*(M+1)))*2^(2*n)

def Retained {ι : Type} (A : ℕ → ι → ℂ → Prop)
    (F : ∀ n, ℕ → ι → ℂ → W n → ℂ) (v : ∀ n, W n) : Prop :=
  ∀ (z : ℂ) (i : ι) (M : ℕ), A M i z →
    ∃ R c : ℝ, 0<R ∧ 0<c ∧ ∀ᶠ n in atTop, ∀ w ∈ closedBall z R,
      ‖F n M i w (v n)‖ ≤ exp (-c*n)

theorem select_all {ι : Type} [Countable ι] [Nonempty ι]
    {A : ℕ → ι → ℂ → Prop} {F : ∀ n, ℕ → ι → ℂ → W n → ℂ}
    (h : Geometric A F) (hD : ∀ n, Fintype.card (W n)=n.centralBinom) :
    ∃ E : ∀ n, Finset (W n),
      (∀ n, ((E n).card:ℝ) ≤ (Fintype.card (W n):ℝ)*exp (-√(n:ℝ))) ∧
      ∀ v : ∀ n, W n, (∀ᶠ n in atTop, v n ∉ E n) → Retained A F v := by
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat ι
  let f := fun i : ℤ => Function.invFun g i.toNat
  have he (i : ι) : f (g i) = i := by simp [f,Function.leftInverse_invFun hg i]
  have hf : LocalEstimate (fun M i z => A M (f i) z) (fun n M i => F n M (f i)) :=
    fun z i M hz => h z (f i) M hz
  obtain ⟨E,h₁,h₂⟩ := hf.select hD
  refine ⟨E,h₁,fun v hv z i M hz => ?_⟩
  simpa only [he] using h₂ v hv z (g i) M (by simpa only [he] using hz)

def SingleEstimate (A : ℕ → ℚ → ℂ → Prop)
    (F : ∀ n, ℕ → ℂ → W n → ℂ) : Prop :=
  ∀ (z : ℂ) (q : ℚ) (M : ℕ), A M q z → ∃ C r R : ℝ,
    0≤C ∧ 0≤r ∧ r<q ∧ 0<R ∧ ∀ᶠ n in atTop,
      (∀ l, DifferentiableOn ℂ (fun w => F n M w l) (closedBall z R)) ∧
      ∀ w ∈ sphere z R, (∑ l, ‖F n M w l‖) ≤ C*r^(2*n)*2^(2*n)

def SingleRetained (A : ℕ → ℚ → ℂ → Prop)
    (F : ∀ n, ℕ → ℂ → W n → ℂ) (v : ∀ n, W n) : Prop :=
  ∀ (z : ℂ) (q : ℚ) (M : ℕ), A M q z →
    ∃ R : ℝ, 0<R ∧ ∀ᶠ n in atTop, ∀ w ∈ closedBall z R, ‖F n M w (v n)‖ ≤ (q:ℝ)^(2*n)

def divided (F : ∀ n, ℕ → ℂ → W n → ℂ) (n M : ℕ) (q : ℚ) (z : ℂ) (v : W n) :=
  F n M z v / (q:ℂ)^(2*n)

variable {A : ℕ → ℚ → ℂ → Prop} {F : ∀ n, ℕ → ℂ → W n → ℂ}

theorem SingleEstimate.geometric (h : SingleEstimate A F) : Geometric A (divided F) := by
  intro z q M hz
  obtain ⟨C,r,R,hC,hr,hq,hR,he⟩ := h z q M hz
  have hp := lt_of_le_of_lt hr hq
  have hl := (div_lt_one hp).mpr hq
  refine ⟨C,r/q,R,hC,div_nonneg hr hp.le,hl,hR,?_⟩
  filter_upwards [he] with n hn
  refine ⟨fun l => (hn.1 l).div_const _,fun w hw => ?_⟩
  have hnq : ‖(q:ℂ)‖ = (q:ℝ) := by rw [←Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  simp only [divided,norm_div,norm_pow,hnq,←Finset.sum_div]
  have ht : (r/(q:ℝ))^(2*n) ≤ (r/(q:ℝ))^(2*n/(3*(M+1))) :=
    pow_le_pow_of_le_one (div_nonneg hr hp.le) hl.le (Nat.div_le_self _ _)
  refine (div_le_div_of_nonneg_right (hn.2 w hw) (by positivity : 0≤(q:ℝ)^(2*n))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht hC) (by positivity : 0≤(2:ℝ)^(2*n)))
  rw [div_pow]
  ring

theorem SingleEstimate.of_retained (h : SingleEstimate A F) {v : ∀ n, W n}
    (hv : Retained A (divided F) v) : SingleRetained A F v := by
  intro z q M hz
  obtain ⟨_,r,_,_,hr,hq,_⟩ := h z q M hz
  obtain ⟨R,c,hR,hc,he⟩ := hv z q M hz
  have hp := lt_of_le_of_lt hr hq
  refine ⟨R,hR,?_⟩
  filter_upwards [he] with n hn
  intro w hw
  have ht := (hn w hw).trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _)))
  rw [divided,norm_div,norm_pow,←Complex.ofReal_ratCast,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ (by positivity),one_mul] at ht
  exact ht

theorem joint {P : ℕ → ℤ → ℂ → Prop} {G : ∀ n, ℕ → ℤ → ℂ → W n → ℂ}
    (hg : LocalEstimate P G) (hf : SingleEstimate A F)
    (hD : ∀ n, Fintype.card (W n)=n.centralBinom) :
    ∃ E : ∀ n, Finset (W n),
      (∀ n, ((E n).card:ℝ) ≤ (Fintype.card (W n):ℝ)*exp (-√(n:ℝ))) ∧
      ∀ v : ∀ n, W n, (∀ᶠ n in atTop, v n ∉ E n) →
        Retained P G v ∧ SingleRetained A F v := by
  let B := fun M (i : ℤ ⊕ ℚ) => Sum.elim (P M) (A M) i
  let H := fun n M (i : ℤ ⊕ ℚ) => Sum.elim (G n M) (divided F n M) i
  have hb : Geometric B H := by
    rintro z (i|q) M hz
    · exact hg z i M hz
    exact hf.geometric z q M hz
  obtain ⟨E,h₁,h₂⟩ := select_all hb hD
  exact ⟨E,h₁,fun v hv => ⟨fun z i => h₂ v hv z (.inl i),
    hf.of_retained (fun z q => h₂ v hv z (.inr q))⟩⟩

end XXZ.Step70.Fusion.Band
end
