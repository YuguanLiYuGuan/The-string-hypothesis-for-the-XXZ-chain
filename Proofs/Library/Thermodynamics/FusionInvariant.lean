import XXZ.PhaseFourFusionAe
import XXZ.PhaseFourSiteStripData

/-! The actual finite shift sums have equal exceptional measures, also
for negative initial indices. No uniform distribution of the Q roots
enters this argument. -/
noncomputable section
open Filter MeasureTheory Real Polynomial
namespace XXZ.Step70.Fusion
open Angles
attribute [local instance] period

lemma measurable_wave (x : ℝ) : Measurable (wave x) := by
  unfold wave
  exact (continuous_const.mul (continuous_induced_dom.comp AddCircle.continuous_toCircle)).measurable

lemma measurable_cylinder (x : ℝ) : Measurable (cylinder x) :=
  (((measurable_wave x).add (measurable_wave x).inv).sub_const _).div_const _

lemma measurable_single (P : ℂ[X]) (x : ℝ) : Measurable (single P x) :=
  (P.continuous.measurable.comp (measurable_cylinder x))

lemma measurable_source (n : ℕ) (x : ℝ) : Measurable (source n x) :=
  (((measurable_wave x).sub_const _).div ((measurable_wave x).add_const _)).mul
    ((measurable_cylinder x).pow_const _)

lemma allowed_measurable (a : ℝ) (i j : ℤ) :
    MeasurableSet {θ | Allowed (score a θ) i j} := by
  by_cases hh : i < j
  swap
  · simp [Allowed,hh]
  have h (k : ℤ) : Measurable (fun θ => score a θ k) :=
    (show Continuous (fun θ => score a θ k) by unfold score;fun_prop).measurable
  have he : {θ | Allowed (score a θ) i j} =
      ⋂ k ∈ Finset.Ioo i j, {θ | score a θ i < score a θ k} ∩
        {θ | score a θ j < score a θ k} := by
    ext w
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Finset.mem_Ioo,Set.mem_inter_iff,Allowed,hh,true_and]
    exact forall_congr' fun _ => ⟨fun h' hh => h' hh.1 hh.2,fun h' h₁ h₂ => h' ⟨h₁,h₂⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    (measurableSet_lt (h _) (h _)).inter (measurableSet_lt (h _) (h _))

lemma measured (P : ℕ → ℂ[X]) (x : ℝ) (u : ℕ → ℝ) (n : ℕ) (i j : ℤ) :
    MeasurableSet (blown (fun b => physical b (P b) x (u b)) u n i j) := by
  let F := physical n (P n) x (u n)
  have hl (b : ℤ) : Measurable fun θ => (F θ).l b :=
    (measurable_single _ _).comp ((measurable_id.add_const _).sub_const _)
  have hr (b : ℤ) : Measurable fun θ => (F θ).r b :=
    (measurable_single _ _).comp ((measurable_id.add_const _).add_const _)
  have hh (b : ℤ) : Measurable fun θ => (F θ).h b :=
    (measurable_source _ _).comp (measurable_id.add_const _)
  have hy (b : ℤ) : Measurable fun θ => (F θ).Y b := (hh _).div ((hl _).mul (hr _))
  have hi : Measurable fun θ => (F θ).inside i j :=
    Finset.measurable_fun_sum _ (fun b _ => hy b)
  have hA : Measurable fun θ => (F θ).A i j := ((hl _).mul (hl _)).mul ((hy _).add hi)
  have hB : Measurable fun θ => (F θ).B i j := ((hr _).mul (hr _)).mul (hi.add (hy _))
  have hZ : Measurable fun θ => (F θ).Z i j := (hA.mul (hr _)).div ((hh _).mul (hl _))
  have hW : Measurable fun θ => (F θ).W i j := (hB.mul (hl _)).div ((hh _).mul (hr _))
  exact (allowed_measurable _ _ _).inter
    (measurableSet_le (((hZ.sub_const 1).norm).add ((hW.sub_const 1).norm))
      measurable_const).compl

lemma transported {f g : Data} {i j : ℤ}
    (hl : ∀ k, f.l (i+k) = g.l k) (hr : ∀ k, f.r (i+k) = g.r k)
    (hh : ∀ k, f.h (i+k) = g.h k) :
    f.Good (1/64) i j ↔ g.Good (1/64) 0 (j-i) := by
  have hy (k) : f.Y (i+k) = g.Y k := by rw [Data.Y,Data.Y,hl,hr,hh]
  have he : f.inside i j = g.inside 0 (j-i) := by
    unfold Data.inside
    symm
    exact Finset.sum_bij' (fun k _ => i+k) (fun k _ => k-i)
      (by intro k hk;rw [Finset.mem_Ioo] at *;omega)
      (by intro k hk;rw [Finset.mem_Ioo] at *;omega)
      (fun _ _ => by omega) (fun _ _ => by omega) (fun k _ => (hy k).symm)
  simp only [Data.Good,Data.Z,Data.W,Data.A,Data.B,he,← hl,← hr,← hh,← hy,
    add_zero,add_sub_cancel]

theorem physical_invariant (P : ℕ → ℂ[X]) (x : ℝ) (u : ℕ → ℝ) :
    Invariant (fun b => physical b (P b) x (u b)) u := by
  refine ⟨measured P x u,?_⟩
  intro n i j
  let a := u n
  let F := physical n (P n) x a
  let s := i • turn a
  refine Eq.trans ?_ ((measurePreserving_add_right volume s).measure_preimage
    (measured P x u n 0 (j-i)).nullMeasurableSet)
  congr 1
  ext θ
  change (Allowed (score a θ) i j ∧ ¬(F θ).Good (1/64) i j) ↔
    (Allowed (score a (θ+s)) 0 (j-i) ∧ ¬(F (θ+s)).Good (1/64) 0 (j-i))
  have hs (k : ℤ) : score a (θ+s) k = score a θ (i+k) := by
    rw [score,score,add_smul];unfold s;congr 1;abel
  have hd (k : ℤ) : θ+(i+k) • turn a = θ+s+k • turn a := by
    rw [add_smul,←add_assoc]
  rw [transported (g:=F (θ+s)) (by intro k;unfold F;rw [physical_l,hd,physical_l])
    (by intro k;unfold F;rw [physical_r,hd,physical_r])
    (by intro k;unfold F;rw [physical_h,hd,physical_h])]
  refine and_congr_left' ?_
  simp only [Allowed,hs,add_zero,add_sub_cancel]
  constructor
  · exact fun h => ⟨by have := h.1;omega,fun k h₁ h₂ => h.2 _ (by omega) (by omega)⟩
  intro h
  refine ⟨by have := h.1;omega,fun k h₁ h₂ => ?_⟩
  simpa using h.2 (k-i) (by omega) (by omega)

end XXZ.Step70.Fusion
end
