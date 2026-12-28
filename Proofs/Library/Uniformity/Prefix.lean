import AnnalsGibbs.ClaudeTBACheckE
import AFQWeak
import Bridge.SixState
import StringsIX.GridIXLimit

/-! Theorem 6.3(3). Take the subintervals closed at both endpoints, as in HasDensity. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory XXZ.StringsIX.GridIX
open scoped Topology
set_option autoImplicit false
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
 {R : Regime} {e : Bdry} {A : ∀ n, Ω n → Set ℝ} {T : ℝ → ℝ} {a b : ℝ}

def positionMeasure (e : Bdry) (A : ∀ n, Ω n → Set ℝ) (a b : ℝ) (p : Sigma Ω) :=
  counting (A p.1 p.2 ∩ Icc a b) ((e.r * (p.1+2) : ℕ):ℝ)

theorem HasDensity.subcount (h : HasDensity R P e A T)
    (hk : Icc a b ⊆ R.inner e) {d : ℝ} (hd : d ≤ b) :
    Tendsto (fun p : Sigma Ω => ((A p.1 p.2 ∩ Icc a d).ncard : ℝ) / ((e.r * (p.1+2) : ℕ):ℝ))
      (Raw.likely P) (𝓝 (∫ x in Ioc a d, T x)) := by
  rcases le_or_gt a d with had|hda
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hv : ∀ᶠ p : Sigma Ω in Raw.likely P, (A p.1 p.2 ∩ Icc a d).Finite ∧
        |((A p.1 p.2 ∩ Icc a d).ncard : ℝ) / ((e.r * (p.1+2) : ℕ):ℝ) -
          ∫ x in a..d, T x| ≤ ε/2 :=
      h a d had ((Icc_subset_Icc le_rfl hd).trans hk) _ (half_pos hε)
    filter_upwards [hv] with p hp
    rw [Real.dist_eq, ← intervalIntegral.integral_of_le had]
    exact hp.2.trans_lt (half_lt_self hε)
  · simp only [Icc_eq_empty_of_lt hda, inter_empty, ncard_empty, Nat.cast_zero, zero_div,
      Ioc_eq_empty_of_le hda.le, setIntegral_empty]
    exact tendsto_const_nhds

theorem HasDensity.finite (h : HasDensity R P e A T)
    (hab : a ≤ b) (hk : Icc a b ⊆ R.inner e) :
    ∀ᶠ p : Sigma Ω in Raw.likely P, (A p.1 p.2 ∩ Icc a b).Finite := by
  have hv : ∀ᶠ p : Sigma Ω in Raw.likely P, (A p.1 p.2 ∩ Icc a b).Finite ∧
      |((A p.1 p.2 ∩ Icc a b).ncard : ℝ) / ((e.r * (p.1+2) : ℕ):ℝ) - ∫ x in a..b, T x| ≤ 1 :=
    h a b hab hk 1 one_pos
  exact hv.mono fun _ hp => hp.1

theorem HasDensity.prefix (h : HasDensity R P e A T)
    (hab : a ≤ b) (hk : Icc a b ⊆ R.inner e) (hi : IntegrableOn T (Ioc a b))
    (hp : 0 ≤ᵐ[volume.restrict (Ioc a b)] T) (x : ℝ) :
    Tendsto (fun p : Sigma Ω => (positionMeasure e A a b p (Iic x) : ℝ))
      (Raw.likely P) (𝓝 (target T a b hi hp (Iic x) : ℝ)) := by
  have hn (p : Sigma Ω) : 0 < ((e.r * (p.1+2) : ℕ):ℝ) := by
    cases e <;> simp only [Bdry.r] <;> positivity
  rw [target_apply hi hp measurableSet_Iic,show Iic x ∩ Ioc a b = Ioc a (min x b) by
    ext z; simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]; tauto]
  apply (h.subcount hk (min_le_right x b)).congr'
  filter_upwards [h.finite hab hk] with p hq
  rw [positionMeasure,counting_apply hq (hn p),show Iic x ∩ (A p.1 p.2 ∩ Icc a b) =
    A p.1 p.2 ∩ Icc a (min x b) by
      ext z; simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]; tauto]

#print axioms HasDensity.prefix
end XXZ.AnnalsGibbs.TBA.Bridge.Six
