import XXZ.PhaseFourSpecialStatistic

/-! Step 61, limiting law on actual joint eigenspaces, with each
eigenvector of the analytic frame counted once. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}
open Step33 Step34 UnitCount Step64.Angles Finset
variable {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

open PhaseThreeCount MeasureTheory ProbabilityTheory Measure
open scoped ENNReal

theorem sum_fibre {E : Type} [AddCommMonoid E] (D : Fibres n m) (w : ℕ → E) :
    ∑ b : D.branch 0, w (D.level b) =
      ∑ k ∈ range (n / m + 1), D.count k • ((2*k).choose k • w k) := by
  rw [← Equiv.sum_comp (D.index 0 (Nat.zero_le _)) (fun b => w (D.level b)),
    Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sigma]
  simp only [Fibres.level, Equiv.symm_apply_apply, sum_const, card_univ, 
    D.localDegree 0 (Nat.zero_le _) k.val (Nat.le_of_lt_succ k.isLt), Nat.add_zero,
    Fibres.count]

def law (O : Mat n) (m d : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(Fintype.card (Word n) : ℝ≥0∞)⁻¹ •
      ∑ i, Measure.dirac (((level O m d i : ℝ) - n/(m:ℝ)^2) / Real.sqrt n), ⟨by
    rw [smul_apply,sum_apply]
    simp only [measure_univ, sum_const,card_univ,nsmul_eq_mul,mul_one,smul_eq_mul]
    have h : 0 < Fintype.card (Word n) := by rw [sector_card];exact Nat.choose_pos (by omega)
    exact ENNReal.inv_mul_cancel (by exact_mod_cast h.ne') (by simp)⟩⟩

theorem law_eq (h : Homogeneous n m d O H A B τ) (hn : 0 < n)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hv : ∀ i, SiteVariation n m d (A i) (B i))
    (D : Fibres n m) : law O m d = D.centeredLaw := by
  obtain ⟨y,hy,_,he⟩ := statistic h hn hm hd hv
  let w := fun k : ℕ => Measure.dirac (((k:ℝ) - n/(m:ℝ)^2) / Real.sqrt n)
  apply Subtype.ext
  change (Fintype.card (Word n) : ℝ≥0∞)⁻¹ • ∑ i, w (level O m d i) =
    (Fintype.card (D.branch 0) : ℝ≥0∞)⁻¹ • ∑ b, w (D.level b)
  rw [sector_card,D.degree 0 (Nat.zero_le _),zero_mul,tsub_zero,
    he (Measure ℝ) w,sum_fibre D w]
  congr 1
  exact sum_congr rfl fun k hk => by rw [hy.rows.unique D.rows k (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem level_limit (hm : 2 ≤ m) (hd : d.Coprime m) (O : ∀ n, Mat n)
    (h : ∀ᶠ n in atTop, ∃ H A B τ, Homogeneous n m d (O n) H A B τ ∧
      ∀ i, SiteVariation n m d (A i) (B i)) :
    Tendsto (fun n => law (O n) m d) atTop
      (𝓝 (⟨gaussianReal 0 (Fibres.variance m),inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  obtain ⟨S,_,_,_,_,_,ht⟩ := UnitCount.limits hm hd
  apply ht.congr'
  filter_upwards [h,eventually_gt_atTop 0] with n he hn
  obtain ⟨_,_,_,_,g,hv⟩ := he
  exact (law_eq g hn hm hd hv (S n).fibres).symm

end XXZ.Step61.Specialize

