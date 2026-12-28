import XXZ.PhaseFourGAngleWeakRead
import XXZ.PhaseFourSiteJacModel
import XXZ.PhaseFourSiteJacBound
import XXZ.PhaseFourStationEntry

/-! The coefficient and Jacobian costs are fixed before the row cutoff
and before the choice of inner and outer radii (step 70, §4.1). -/
noncomputable section
open Real Filter Set Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Step65.Ray Assignment Volume Volume.Window
variable {a l M K : ℝ} {n q b p f k : ℕ} {w : Window n q b p f}
  {R : ℕ → DetRow} {Z : ℕ → Finset ℝ}
  {s : Step65.Physical.Data n a} {u : Word n}
  {A : Arranged w R k Z} {z : Member R k Z → ℂ}

theorem Actual.homogeneous (h : Actual s u A z) :
    Step37.FcWronskian.site n (Complex.cosh w.η) (s.w u) = X^(2*n) := by
  rw [h.angle]
  exact Step65.Det.EvalAt.homogeneous (s.coordinates u)
    ((Step65.Det.real_frame s.frame (parameter a).symm).2 u).ne

theorem Actual.nonzero_gap (h : Actual s u A z) (r : w.Regular l M K) (j : Fin p) :
    w.γ j ≠ 0 := by
  obtain ⟨g,rfl⟩ := A.edge.surjective j
  have hn := (Arrangement.site_rows r h.factor h.transfer.symm h.homogeneous).2.1
  have he := A.nonzero_gap g (hn _ _)
  intro hh
  simp [hh] at he

end XXZ.Step70.Angles.Potential

namespace XXZ.Step70.Smooth
open Step65 Step65.Station Step33 Step37 Step37.FcWronskian Det Orbits
open Arithmetic.Near Termwise Shift Physical Harmonic Volume Angles.Potential
variable {n m : ℕ} {a b c B : ℝ} {u : ℕ → ℝ}

def JacobianBounds (s : Physical.Data n a) (i : Word n) (B : ℝ) : Prop :=
  Entry (J (Complex.cosh (Ray.atAngle a)) (s.w i)) (exp (B*n)) ∧
    ∃ Y : Isotropic.Square n, J (Complex.cosh (Ray.atAngle a)) (s.w i) * Y = 1 ∧
      Entry Y (exp (B*n))

theorem jacobian_bounds (hn : 0 < n) (ha : a ∈ Ioo (0:ℝ) 1) (hd : 0 < c)
    (hg : Avoids n (exp (-(c*n))) (2*point a)) (hb : 0 ≤ b) (hu : Uniform n m b)
    (hB : (5*b+1)*Orbits.cost (2*point a) + m*c ≤ B) (s : Physical.Data n a) (i : Word n) :
    JacobianBounds s i (640+2*B) := by
  have hx : 2*point a ∈ Ioo (-2:ℝ) 2 :=
    ⟨by linarith [(point_mem ha).1],by linarith [(point_mem ha).2]⟩
  have hp := exp_pos (-(c*n))
  obtain ⟨R,K,hh,hr,hR,hk,hK⟩ :=
    hu _ hx _ ⟨hp, exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩ hg
  have hl : Station.control n m (2*point a) (5*b+1) (exp (-(c*n))) ≤ exp (B*n) := by
    rw [Station.control,←exp_nat_mul,←exp_sub,exp_le_exp]
    convert mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α:=ℝ) n) using 1
    ring
  have he : param (2*point a) = Ray.atAngle a := by
    rw [param,show 2*point a/2=point a by ring,angleOf_point (Ioo_subset_Icc_self ha)]
  rw [he] at hh
  have hc := hh.coordinate s.frame (Ray.parameter a).symm s.coordinates
  have hnB : 0 ≤ B := by
    have ht : 0 ≤ Orbits.cost (2*point a) := zero_le_one.trans (one_cost hx)
    exact le_trans (by positivity) hB
  have he' : 1 ≤ exp (B*n) := one_le_exp_iff.mpr (by positivity)
  have hw (j) := (hc i j).trans ((hK.trans (control_le hx hb hp)).trans hl)
  obtain ⟨Y,hY,hy⟩ := hh.inverse s.frame (Ray.parameter a).symm s.coordinates hr hk i
  refine ⟨?_,Y,hY,fun j k => (hy j k).trans (((enlarge hn hx hp hR hK).trans hl).trans ?_)⟩
  · have hn' : ‖((2*point a:ℝ):ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact abs_le.mpr ⟨hx.1.le,hx.2.le⟩
    have heq : Complex.cosh (Ray.atAngle a) = ((2*point a:ℝ):ℂ)/2 := by
      rw [←Ray.parameter]
      ring
    rw [heq]
    exact fun j k => (Station.entries hn' he' hw j k).trans (max_cost hn)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem sample_jacobian (ha : a ∈ Ioo (0:ℝ) 1)
    (hu : Tendsto u atTop (𝓝 a)) (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, admissible c n (u n)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (s : Physical.Data n (u n)) i, JacobianBounds s i B := by
  obtain ⟨b,hb,m,hb'⟩ := system
  have hx : 2*point a ∈ Ioo (-2:ℝ) 2 :=
    ⟨by linarith [(point_mem ha).1],by linarith [(point_mem ha).2]⟩
  have hm : Tendsto (fun n => 2*point (u n)) atTop (𝓝 (2*point a)) :=
    (show Continuous (fun t => 2*point t) by unfold point;fun_prop).continuousAt.tendsto.comp hu
  have hp := Orbits.pos hx
  have hs := (hm.const_sub (2*point a)).abs.const_mul 2
  rw [sub_self,abs_zero,mul_zero] at hs
  have hx₀ : 0 ≤ Orbits.cost (2*point a) := le_trans zero_le_one (one_cost hx)
  refine ⟨640 + 2*((5*b+1)*(2*Orbits.cost (2*point a))+m*c),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hb',ht,hm.eventually (isOpen_Ioo.mem_nhds hx),
    hs.eventually (Iio_mem_nhds (by positivity : 0 < sigma (2*point a)^2))]
    with n hn hn' ha' hm' hs'
  have ha₁ : u n ∈ Ioo (0:ℝ) 1 := ⟨ha'.1.1,by linarith [ha'.1.2]⟩
  have h₁ := cost_near hx hm' (le_of_lt hs')
  exact fun s i => jacobian_bounds hn ha₁ hc ha'.2.2 hb hn'
    (add_le_add_left (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 5*b+1)) _) s i

structure Global (n : ℕ) (a D R : ℝ) : Prop where
  large : 66 ≤ R
  denom : D ≤ R
  jacobian : ∀ (s : Physical.Data n a) i, JacobianBounds s i R
  source : ∀ (s : Physical.Data n a) i, euclid (Q n (s.w i)) ≤ exp ((R-1)*n)
  transfer : ∀ (s : Physical.Data n a) i k,
    ‖(Step37.FcWronskian.T n (s.w i)).coeff k‖ ≤ exp (R*n)

theorem global_bounds (ha : a ∈ Ioo (0:ℝ) 1)
    (hu : Tendsto u atTop (𝓝 a)) (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, admissible c n (u n)) (D : ℝ) :
    ∃ R : ℝ, 66 ≤ R ∧ ∀ᶠ n in atTop, Global n (u n) D R := by
  obtain ⟨B,hB,hj⟩ := sample_jacobian ha hu hc ht
  obtain ⟨P,hP,hq⟩ := Station.sample_bound ha hu hc ht
  obtain ⟨T,hT,ht⟩ := sample_transfer_bound ha hu hc ht
  let R := 66+|D|+B+P+T
  have hr : 66 ≤ R := by dsimp [R]; linarith [abs_nonneg D]
  refine ⟨R,hr,?_⟩
  filter_upwards [hj,hq,ht] with n hj hq ht
  have hle {A C : ℝ} (h : A ≤ C) : exp (A*n) ≤ exp (C*n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity))
  refine ⟨hr,by dsimp [R];linarith [le_abs_self D],?_,?_,?_⟩
  · intro s i
    have hBR : B ≤ R := by dsimp [R];linarith [abs_nonneg D]
    obtain ⟨hJ,Y,hY,hy⟩ := hj s i
    exact ⟨fun j k => (hJ j k).trans (hle hBR),Y,hY,fun j k => (hy j k).trans (hle hBR)⟩
  · intro s i
    exact (euclid_coeff (Q_leading _ _).2.le (hq s i)).trans
      (hle (by dsimp [R];linarith [abs_nonneg D]))
  exact fun s i k => (ht s i k).trans (hle (by dsimp [R];linarith [abs_nonneg D]))

end XXZ.Step70.Smooth
end

/-! Eventual finite-window statement for step 70, §4.1.
The constant C is chosen before fixing any window. -/
noncomputable section
open Real Filter Set
open scoped Topology Classical
namespace XXZ.Step70.Smooth
open Angles Angles.Potential Angles.Contour Angles.Contour.Extension Angles.Assignment Volume Step33 Step37.FcWronskian

def WindowConclusion {α a : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (n k : ℕ) (D C B E c l M L : ℝ) : Prop :=
  ∀ {q b p f : ℕ} {Z : ℕ → Finset ℝ} {s : Step65.Physical.Data n a} {u : Word n}
    {w : Window n q b p f} {A : Arranged w (ordinaryRow α) k Z}
    {z : Member (ordinaryRow α) k Z → ℂ},
    Actual s u A z → Witness hα hi s u l E c z →
    (∀ i : StringIndex k Z, i.2.val ≤ M) →
    (∀ i : StringIndex k Z, ‖logDeriv (fun y => (-1:ℂ) /
      quotient hα hi n (Q n (s.w u)) a z i y) i.2.val -
      Smooth.ideal A i (atRow hα hi i.1) a i.2.val‖ ≤ L) →
    (∀ j, ‖(Volume.denominator w.root j)⁻¹‖ ≤ exp (D*n)) →
    B*(log n)^2 ≤ 2*q →
    Conditions n b C B (w.weight (endpointWeight ∘ (arrangedLayout A).x))
      (Step65.Det.J (Complex.cosh (Step65.Ray.atAngle a)) (s.w u)) w.sourceMatrix w.targetMatrix ∧
    w.Geometry C B ∧ ∀ j, w.γ j ≠ 0

def WindowTheorem {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (β : ℕ → ℝ) (D : ℝ) : Prop :=
  ∃ C : ℝ, 2 ≤ C ∧ ∀ (k : ℕ) (l M L : ℝ), 0 < l → 0 ≤ M →
    ∃ B E : ℝ, C ≤ B ∧ 4*(∑ j ∈ Finset.range k, ((ordinaryRow α j).len:ℝ))+3 ≤ B ∧ ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop,
      WindowConclusion (a:=β n) hα hi n k D C B E c l M L

end XXZ.Step70.Smooth
end

