import XXZ.PhaseFourFusionArea
import XXZ.PhaseFourGAngleLineMeasure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Dynamics.Ergodic.AddCircle

/-! Step 70, fusion §§2,3.2. Existence of arbitrarily close returns
in each tail and almost-everywhere absence of angular ties. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace XXZ.Step70.Fusion
open Angles
local instance period : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

def turn (a : ℝ) : CircleAngle := ((2*π*a:ℝ) : CircleAngle)
def score (a : ℝ) (θ : CircleAngle) (k : ℤ) : ℝ :=
  ‖(θ - (π:CircleAngle)) + k • turn a‖

lemma dense_irr {a : ℝ} (ha : Irrational a) :
    DenseRange (· • turn a : ℤ → CircleAngle) := by
  apply AddCircle.denseRange_zsmul_coe_iff.mpr
  rwa [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

lemma return_right {a : ℝ} (ha : Irrational a) (θ : CircleAngle)
    {ε : ℝ} (hε : 0 < ε) (j : ℤ) : ∃ i > j, score a θ i < ε := by
  have h : DenseRange (· • turn a : ℕ → CircleAngle) :=
    denseRange_zsmul_iff_nsmul.mp (dense_irr ha)
  obtain ⟨m,hm⟩ := h.exists_dist_lt (-((θ-(π:CircleAngle))+(j+1) • turn a)) hε
  refine ⟨j+1+(m:ℤ),by omega,?_⟩
  rw [dist_comm,dist_eq_norm,sub_neg_eq_add,add_comm] at hm
  rwa [score,add_smul,←add_assoc,natCast_zsmul]

lemma return_left {a : ℝ} (ha : Irrational a) (θ : CircleAngle)
    {ε : ℝ} (hε : 0 < ε) : ∃ i < (0:ℤ), score a θ i < ε := by
  obtain ⟨i,hi,hh⟩ := return_right ha.neg θ hε 0
  refine ⟨-i,by omega,?_⟩
  have he : turn (-a) = -turn a := by rw [turn,turn,mul_neg,AddCircle.coe_neg]
  simpa only [score,he,neg_smul,smul_neg] using hh

lemma norm_or_opposite (x y : CircleAngle) (h : ‖x‖ = ‖y‖) : x = y ∨ x = -y := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective y
  change ‖(r:CircleAngle)‖ = ‖(s:CircleAngle)‖ at h
  rw [AddCircle.norm_eq,AddCircle.norm_eq,abs_eq_abs] at h
  have he (x : ℝ) (k : ℤ) : ((x-(k:ℝ)*(2*π):ℝ):CircleAngle) = (x:CircleAngle) := by
    rw [← zsmul_eq_mul, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, sub_zero]
  rcases h with h|h
  · left
    simpa only [he] using congrArg (fun x : ℝ => (x:CircleAngle)) h
  · right
    simpa only [AddCircle.coe_neg,he] using congrArg (fun x : ℝ => (x:CircleAngle)) h

theorem score_generic {a : ℝ} (ha : Irrational a) :
    ∀ᵐ θ ∂(volume : Measure CircleAngle), Geometry (score a θ) := by
  have h0 := AddCircle.denseRange_zsmul_iff.mp (dense_irr ha)
  have hinj : Function.Injective (· • turn a : ℤ → CircleAngle) := by
    intro m n he
    have hh : (m-n) • turn a = 0 := by rw [sub_smul,sub_eq_zero]; exact he
    simpa [h0,sub_eq_zero] using (addOrderOf_dvd_iff_zsmul_eq_zero.mpr hh)
  have hn : ∀ᵐ θ ∂(volume : Measure CircleAngle), ∀ k : ℤ,
      (2:ℤ) • θ ≠ (2:ℤ) • (π:CircleAngle)-k • turn a := by
    rw [ae_all_iff]
    intro k
    have hp := Measure.measurePreserving_zsmul (volume : Measure CircleAngle)
      (show (2:ℤ) ≠ 0 by norm_num)
    have hu : ∀ᵐ x ∂(volume : Measure CircleAngle), x ≠ (2:ℤ) • (π:CircleAngle)-k • turn a := by
      rw [ae_iff]
      simp
    apply hp.quasiMeasurePreserving.ae hu
  filter_upwards [hn] with θ hθ
  refine ⟨?_,?_,fun _ he => return_left ha θ he,fun _ he => return_right ha θ he⟩
  · intro m n he
    rcases norm_or_opposite _ _ he with hh|hh
    · exact hinj (add_left_cancel hh)
    · exfalso
      apply hθ (m+n)
      rw [add_smul]
      change θ- (π:CircleAngle) + m • turn a = -(θ- (π:CircleAngle) + n • turn a) at hh
      rw [two_zsmul,two_zsmul,←sub_eq_zero]
      calc
        _ = (θ- (π:CircleAngle) + m • turn a) + (θ- (π:CircleAngle) + n • turn a) := by abel
        _ = 0 := by rw [hh,neg_add_cancel]
  · intro k
    apply norm_pos_iff.mpr
    intro hk
    apply hθ (2*k)
    rw [mul_smul]
    rw [add_eq_zero_iff_eq_neg] at hk
    have hm : θ = -(k • turn a)+(π:CircleAngle) := sub_eq_iff_eq_add.mp hk
    rw [hm,smul_add,smul_neg]; abel

end XXZ.Step70.Fusion
end

/-! Step 70 §7.2. The limiting angle determines a finite enclosing
interval, but the exceptional sets use the actual angle for each n. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology Classical
namespace XXZ.Step70.Fusion
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

lemma allowed_stable {x : ℕ → ℤ → ℝ} {y : ℤ → ℝ}
    (h : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (y i))) {i j : ℤ} (ha : Allowed y i j) :
    ∀ᶠ n in atTop, Allowed (x n) i j := by
  have he : ∀ᶠ n in atTop, ∀ k ∈ Finset.Ioo i j, x n i < x n k ∧ x n j < x n k := by
    rw [Filter.eventually_all_finset]
    intro k hk
    obtain ⟨hi,hj⟩ := Finset.mem_Ioo.mp hk
    obtain ⟨hl,hr⟩ := ha.2 k hi hj
    exact (Filter.Tendsto.eventually_lt (h i) (h k) hl).and
      (Filter.Tendsto.eventually_lt (h j) (h k) hr)
  filter_upwards [he] with n hn using
    ⟨ha.1,fun k hi hj => hn k (Finset.mem_Ioo.mpr ⟨hi,hj⟩)⟩

def failures (F : ℕ → α → Data) (x : ℕ → α → ℤ → ℝ) (δ : ℕ → ℝ)
    (d : ℤ) (n b : ℕ) := {a | Bad (F n a) (x n a) (δ n) d b}

theorem moving_area {x : ℕ → α → ℤ → ℝ} {y : α → ℤ → ℝ}
    {F : ℕ → α → Data} {δ : ℕ → ℝ} {d : ℤ} (hd : 0 < d)
    (hm : ∀ n b, MeasurableSet (failures F x δ d n b))
    (he : ∀ n b, μ (failures F x δ d n b) = μ (failures F x δ d n 0))
    (hg : ∀ᵐ a ∂μ, Geometry (y a))
    (hlim : ∀ᵐ a ∂μ, ∀ i, Tendsto (fun n => x n a i) atTop (𝓝 (y a i)))
    (hu : ∀ᵐ a ∂μ, ∀ᶠ n in atTop, Function.Injective (x n a))
    (hs : ∀ᵐ a ∂μ, ∀ i j, Allowed (y a) i j →
      ∀ᶠ n in atTop, Strip (F n a) (x n a) (δ n) i j) :
    Tendsto (fun n => μ.real (failures F x δ d n 0)) atTop (𝓝 0) := by
  let f (n b : ℕ) := (failures F x δ d n b).indicator (fun _ => (1:ℝ))
  have hme (n b : ℕ) : Integrable (f n b) μ :=
    (integrable_const (1:ℝ)).indicator (hm n b)
  have hi (n b : ℕ) : (∫ a, f n b a ∂μ) = μ.real (failures F x δ d n b) := by
    unfold f
    rw [integral_indicator (hm n b)]
    simp
  simp_rw [←hi]
  apply average_zero (F:=f) hme
  · intro n b a
    unfold f
    rw [Set.indicator_apply]
    split <;> simp
  · intro n b
    rw [hi,hi,Measure.real,Measure.real,he n b]
  intro N
  filter_upwards [hg,hs,hlim,hu] with a ha hb hci heu
  obtain ⟨inj,hp,hl,hr⟩ := ha
  obtain ⟨i,j,hi,hj,hij⟩ := enclose (y a) hp hl hr (b:=N+d) (by omega)
  filter_upwards [hb i j hij, heu, allowed_stable hci hij] with n hn hen han
  have h := count_le_one hen han hn (N:=N) (d:=d) hi (by omega)
  have hh : ∑ b ∈ Finset.range N, f n b a =
      (((Finset.range N).filter fun b : ℕ => Bad (F n a) (x n a) (δ n) d b).card:ℝ) := by
    simp only [f,Set.indicator_apply,failures,Set.mem_ofPred_eq,←Finset.sum_filter]
    simp
  rw [hh]
  exact_mod_cast h

end XXZ.Step70.Fusion
