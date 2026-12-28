import XXZ.PhaseFourSmoothFactors

/-! Compare the true centre diagonal with the true smoothed quotient
on every member of the retained prefix. No varying lower threshold. -/
noncomputable section
open Filter Set Complex
open scoped Topology
namespace XXZ.Step70.Smooth
open Angles.Phase

open Finset Angles Angles.Assignment Angles.Potential Step65.Ray
variable {α a x : ℝ} {t : Contour.Extension α} {n i : ℕ} 
open Volume Volume.Window
variable {q b p f : ℕ} {w : Window n q b p f}
  {ι : Type} [DecidableEq ι] {d : ι → ℕ}
open Harmonic Angles.Contour
attribute [local instance] XXZ.Step70.Harmonic.period
open Angles.Contour.Extension Step33 Step37.FcWronskian
open scoped Classical
variable {k : ℕ} {Z : ℕ → Finset ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α}
  {s : Step65.Physical.Data n a} {u : Word n} {z : Member (ordinaryRow α) k Z → ℂ}
  {A : Arranged w (ordinaryRow α) k Z} {l M C E c : ℝ}


theorem root_slot (h : Actual s u A z) (m : StringIndex k Z) (hl : stringSize (ordinaryRow α) m=t.u)
    (j : Fin t.u) :
    w.root (A.member (slot m hl j)) = X (z (slot m hl j)) := by
  change Step68.Shift.base (w.v _) = _
  rw [h.coordinate]
  rfl

theorem active_close (h : Actual s u A z) (hw : Witness hα hi s u l E c z)
    (m : StringIndex k Z) :
    Close (atRow hα hi m.1) a m.2.val
      (fun j => w.root (A.member (slot m (correct_size hα hi m) j)))
      (displaced a z (lastMark hα hi m)) (displaced a z (firstMark hα hi m))
      (assignmentError n) := by
  let t := atRow hα hi m.1
  have hx (j : Fin t.u) :
      X (displaced a z (slot m (correct_size hα hi m) j) + offset t a (j.val+1)) =
        w.root (A.member (slot m (correct_size hα hi m) j)) := by
    rw [root_slot h,offset_row]
    simp only [displaced]
    exact congrArg X (sub_add_cancel _ (((ordinaryRow α m.1).member a j.val:ℂ)*Complex.I))
  refine ⟨hw.lifted.displaced (lastMark hα hi m),hw.lifted.displaced (firstMark hα hi m),
    ?_,?_,hx (start t)⟩
  · intro j
    refine ⟨z (slot m (correct_size hα hi m) j),?_,root_slot h _ _ _⟩
    rw [pos_row,←dist_eq_norm]
    exact (hw.lifted _).2
  have hv := hx (stop t)
  have he : slot m (correct_size hα hi m) (stop t) = lastMark hα hi m := by
    refine mark_ext rfl ?_
    change t.u-1=stringSize (ordinaryRow α) m-1
    rw [correct_size hα hi]
  rw [he,show (stop t).val+1=t.u from Nat.sub_add_cancel t.hu] at hv
  change _ = w.root (A.member (slot m (correct_size hα hi m) (stop t)))
  rw [he]
  exact hv

def UniformRows (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (k : ℕ) (l M a C : ℝ) (n : ℕ) :=
  ∀ j < k, Uniform (atRow hα hi j) a l M (assignmentError n) C

theorem difference (hl : 0 < l) (h : Actual s u A z) (hw : Witness hα hi s u l E c z)
    (hc : UniformRows hα hi k l M a C n)
    (hm : ∀ i : StringIndex k Z, i.2.val ≤ M) (i : StringIndex k Z) :
    ‖logDeriv (fun y => (-1:ℂ)/quotient hα hi n (Q n (s.w u)) a z i y) i.2.val -
        ideal A i (atRow hα hi i.1) a i.2.val‖ ≤ C :=
  core_estimate hl (hc _ i.1.isLt) ⟨hw.separated.lower i,hm i⟩ (active_close h hw i)
    (split_factors A i (correct_size hα hi i) h.factor) (hw.discs i)

theorem bound (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (hl : 0 < l) (M : ℝ) (k : ℕ)
    {β : ℕ → ℝ} (hb : Tendsto β atTop (𝓝 α)) :
    ∃ C : ℝ, ∀ᶠ i in atTop, UniformRows hα hi k l M (β i) C i := by
  have hd : Tendsto (fun n : ℕ => assignmentError n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using assignmentError_limit 0
  choose F hF using fun j => uniform_cost hi hl M (atRow hα hi j) hb hd
  obtain ⟨C,hC⟩ := ((finite_Iio k).image F).bddAbove
  have hh := (finite_Iio k).eventually_all.mpr (fun j _ => hF j)
  refine ⟨C,?_⟩
  filter_upwards [hh] with i hi'
  intro j hj x hx r H B h
  obtain ⟨ha,hb'⟩ := hi' j hj x hx r H B h
  exact ⟨ha,hb'.trans (hC (Set.mem_image_of_mem _ (show j ∈ Set.Iio k from hj)))⟩

end XXZ.Step70.Smooth
end
