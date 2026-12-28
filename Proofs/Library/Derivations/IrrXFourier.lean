import AFOIrrMain
import AnnalsGibbs.ClaudeTBAMainF2

/-! Proposition 4.11, Step 4. Use the L¹ convergence of the actual holes.
The finite sum and the sign cases follow ClaudeTBALimRes.tendsto_prefix.
Only the L¹ norm is needed to pass the Fourier transforms to the limit. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA
open Plane Plane.IrrCompact Smooth
namespace Main

variable {α b z : ℝ} {a : ℕ → ℝ}

theorem trP_error {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (κ : ℝ) :
    ‖trP f κ - trP g κ‖ ≤ ∫ x, |f x - g x| := by
  have e : (fun x => f x - g x) = fun x => f x + (-1) * g x := by funext x; ring
  have h := ft_norm (f:=fun x => f x - g x) (hf.sub hg) κ
  conv_lhs at h => rw [e, ft_add hf (hg.const_mul (-1)), ft_smul]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at h
  exact h

theorem trP_uniform {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ n in atTop, Integrable (f n)) (hg : Integrable g)
    (ht : Tendsto (fun n => ∫ x, |f n x - g x|) atTop (𝓝 0)) :
    TendstoUniformly (fun n => trP (f n)) (trP g) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hf,ht.eventually (Iio_mem_nhds hε)] with n hn he κ
  rw [dist_comm,dist_eq_norm]
  exact (trP_error hn hg κ).trans_lt he

variable (h0 : 0 < α) (h : α < 1/2) (hi : Irrational α)
  (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a atTop (𝓝 α))
include h0 h hi ha0 ha2 ha

theorem hole_ft_uniform (b z : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    TendstoUniformly (fun n => ft (hole (a n) b z j).fn) (ft (hole α b z j).fn) atTop := by
  obtain ⟨_,_,_,_,_,_,_,hh,_⟩ := irrational_compactness h0 h hi ha0 ha2 ha
    (fun n => equil_lib (ha0 n) (ha2 n) b z) (equil_lib h0 h.le b z) hj
  exact trP_uniform (.of_forall fun n => (hole (a n) b z j).integrable)
    (hole α b z j).integrable hh

theorem multipliers_limit (b z κ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun n => ft (hole (a n) b z j).fn κ) atTop (𝓝 (ft (hole α b z j).fn κ)) ∧
    Tendsto (fun n => Rb (a n) κ (fun i => ft (hole (a n) b z i).fn κ) j) atTop
      (𝓝 (Rb α κ (fun i => ft (hole α b z i).fn κ) j)) ∧
    Tendsto (fun n => fS (a n) b z j κ) atTop (𝓝 (fS α b z j κ)) ∧
    Tendsto (fun n => XS (a n) b z j κ) atTop (𝓝 (XS α b z j κ)) := by
  have hI := (inf_of_irrational h0 h.le hi).isInf
  have hF (i : ℕ) (hi' : 1 ≤ i) :=
    (hole_ft_uniform h0 h hi ha0 ha2 ha b z hi').tendsto_at κ
  have hc : ∀ i, Tendsto (fun n => ((Ch (row (a n) i).c κ : ℝ) : ℂ)) atTop (𝓝 (Ch (row α i).c κ : ℝ)) := fun i =>
    ((Ch_cont κ).tendsto _).comp (hI.row_stable h.le ha ha2 i).2.2
  have hd : ∀ i, Tendsto (fun n => ((Ch (row (a n) i).d κ : ℝ) : ℂ)) atTop (𝓝 (Ch (row α i).d κ : ℝ)) := fun i =>
    ((Ch_cont κ).tendsto _).comp (hI.d_tendsto h.le ha ha2 i)
  have hσ : ∀ i, Tendsto (fun n => (((row (a n) i).σ : ℝ) : ℂ)) atTop (𝓝 ((row α i).σ : ℝ)) := fun i =>
    tendsto_const_nhds.congr' ((hI.agree h.le ha ha2 i).mono fun n h1 => congrArg (fun s : ℝ => (s : ℂ)) h1.σ.symm)
  have hR : Tendsto (fun n => Rb (a n) κ (fun i => ft (hole (a n) b z i).fn κ) j) atTop
      (𝓝 (Rb α κ (fun i => ft (hole α b z i).fn κ) j)) := by
    unfold Rb
    refine ((((Sh_cont κ).tendsto α).comp ha).div (((Ch_cont κ).tendsto α).comp ha) (Ch_ne α κ)).sub
      (tendsto_finsetSum _ fun i _ => ?_)
    by_cases hs : 1 ≤ i ∧ (row α i).sw
    · rw [ite_eq_left hs]
      refine (((hσ i).mul (hF i hs.1)).div ((hc i).mul (hd i)) (mul_ne_zero (Ch_ne _ _) (Ch_ne _ _))).congr' ?_
      filter_upwards [hI.agree h.le ha ha2 i] with n h1
      exact (ite_eq_left ⟨hs.1, h1.sw.2 hs.2⟩).symm
    · rw [ite_eq_right hs]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hI.agree h.le ha ha2 i] with n h1
      exact (ite_eq_right fun h2 => hs ⟨h2.1, h1.sw.1 h2.2⟩).symm
  have hf : Tendsto (fun n => fS (a n) b z j κ) atTop (𝓝 (fS α b z j κ)) :=
    ((hd j).mul hR).sub (((hσ j).mul (hF j hj)).div (hc j) (Ch_ne _ _))
  exact ⟨hF j hj, hR, hf, hf.add ((hσ j).mul (((Sh_cont κ).tendsto _).comp (hI.d_tendsto h.le ha ha2 j)))⟩


#print axioms trP_error
#print axioms trP_uniform
#print axioms hole_ft_uniform
#print axioms multipliers_limit
end Main
end XXZ.AnnalsGibbs.TBA
end
