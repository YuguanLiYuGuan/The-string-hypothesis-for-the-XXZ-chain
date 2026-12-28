import Mathlib
import Mathlib.Analysis.Analytic.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Order of an analytic determinant when the central matrix factors through
fewer coordinates. All determinants can vanish identically. -/

open Matrix Filter Topology
noncomputable section
namespace XXZ.Step22
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A block determinant identity valid even at h = 0. -/
theorem scaled_det (h : ℂ) (R : Matrix ι ι ℂ) (X : Matrix ι κ ℂ) (Y : Matrix κ ι ℂ) :
    h ^ Fintype.card κ * det (h • R + X * Y) =
      h ^ Fintype.card ι * det (fromBlocks R X (-Y) (h • 1)) := by
  let I := (1 : Matrix ι ι ℂ)
  let J := (1 : Matrix κ κ ℂ)
  have hb : fromBlocks I 0 0 (h • J) * fromBlocks (h • R) X (-Y) J =
      fromBlocks R X (-Y) (h • J) * fromBlocks (h • I) 0 0 J := by
    simp [fromBlocks_multiply, I, J, Matrix.smul_mul, Matrix.mul_smul]
  have hd := congrArg Matrix.det hb
  dsimp only [I, J] at hd
  rw [det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
      det_fromBlocks_one₂₂, Matrix.mul_neg, sub_neg_eq_add, det_smul, det_smul,
      det_one, det_one, one_mul, mul_one, mul_one, mul_one, mul_comm _ (h ^ Fintype.card ι)] at hd
  exact hd

theorem analytic_det {a : ℂ} {M : ℂ → Matrix ι ι ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) a) :
    AnalyticAt ℂ (fun z => (M z).det) a := by
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ (fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _ => hM (σ i) i)))

theorem analytic_sub_factor {a : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f a) :
    ∃ g, AnalyticAt ℂ g a ∧ ∀ᶠ z in 𝓝 a, f z = (z-a) * g z + f a := by
  have hs : AnalyticAt ℂ (fun z => f z - f a) a := hf.sub analyticAt_const
  have hn : analyticOrderAt (fun z => f z - f a) a ≠ 0 :=
    fun hz => ((hs.analyticOrderAt_eq_zero).mp hz) (sub_self _)
  obtain ⟨g,hg,he⟩ := (natCast_le_analyticOrderAt hs (n := 1)).mp (by
    simpa using Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hn))
  refine ⟨g,hg,?_⟩
  filter_upwards [he] with z hz
  exact sub_eq_iff_eq_add.mp (by simpa using hz)

theorem order_ge_card_sub_of_factor {a : ℂ} {M : ℂ → Matrix ι ι ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) a)
    (X : Matrix ι κ ℂ) (Y : Matrix κ ι ℂ) (ha : M a = X * Y) :
    ((Fintype.card ι - Fintype.card κ : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => (M z).det) a := by
  choose g hg he using fun i j => analytic_sub_factor (hM i j)
  let R := fun z => Matrix.of (fun i j => g i j z)
  let B := fun z => fromBlocks (R z) X (-Y) ((z-a) • (1 : Matrix κ κ ℂ))
  have hB : AnalyticAt ℂ (fun z => (B z).det) a := by
    apply analytic_det
    rintro (i | i) (j | j)
    · exact hg i j
    · exact analyticAt_const
    · exact analyticAt_const
    · exact (analyticAt_id.sub analyticAt_const).mul analyticAt_const
  have hE : ∀ᶠ z in 𝓝 a, M z = (z-a) • R z + X * Y := by
    filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (he i))] with z hz
    rw [← ha]
    exact Matrix.ext (hz)
  have hdet : ((· - a) ^ Fintype.card κ) * (fun z => (M z).det) =ᶠ[𝓝 a]
      ((· - a) ^ Fintype.card ι) * (fun z => (B z).det) := by
    filter_upwards [hE] with z hz
    rw [Pi.mul_apply, Pi.mul_apply, hz]
    exact scaled_det (z-a) (R z) X Y
  have hc (k : ℕ) : AnalyticAt ℂ ((· - a) ^ k : ℂ → ℂ) a :=
    (analyticAt_id.sub analyticAt_const).pow k
  have ho := analyticOrderAt_congr hdet
  rw [analyticOrderAt_mul (hc _) hB, analyticOrderAt_mul (hc _) (analytic_det hM),
    analyticOrderAt_centeredMonomial, analyticOrderAt_centeredMonomial] at ho
  rcases le_total (Fintype.card ι) (Fintype.card κ) with h | h
  · simp [Nat.sub_eq_zero_of_le h]
  have hle : ((Fintype.card ι : ℕ) : ℕ∞) ≤
      (Fintype.card κ : ℕ) + analyticOrderAt (fun z => (M z).det) a := by
    rw [ho]
    exact le_self_add
  generalize analyticOrderAt (fun z => (M z).det) a = o at hle ⊢
  induction o using ENat.recTopCoe with
  | top => exact le_top
  | coe m =>
    have hm : Fintype.card ι ≤ Fintype.card κ + m := by exact_mod_cast hle
    exact_mod_cast (show Fintype.card ι - Fintype.card κ ≤ m by omega)

end XXZ.Step22

