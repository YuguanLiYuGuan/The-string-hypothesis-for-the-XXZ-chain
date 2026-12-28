import ProofAttainActual
import ProofSelectedUnique

/-! Keep the limiting frame in the angle selection. Use the Wronskian
to identify the projective limit with the analytic section. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex Filter
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Frame Values Coeff normalize)
open scoped Topology ComplexConjugate
set_option maxHeartbeats 950000

variable {L M : ℕ} {l : List (Fin L)} {hl : l.Nodup} {hall : ∀ i, i ∈ l}
  {per : Bool} {z : ℂ} {t b d : ℝ} {V : Frame L M} {q : Coeff L M}

open AnnalsGibbs.Inversion.Reorder.Fusion
open WithLp
variable {p s : ℕ}

theorem pass_angle (hM : M ≤ L) (hs : 1 < s) (hp : p.Coprime s)
    (ht : I * (t:ℂ) = StringsIX.Terminal.angle p s)
    (hn : sinh (I*t) ≠ 0) (hr : Selection.Nonresonant per L p s t b d)
    {x : ℕ → ℝ} {F : ℕ → Frame L M} {w : ℕ → Values L M} {c : ℕ → Coeff L M}
    (hx : Tendsto x atTop (𝓝[≠] t))
    (hv : ∀ j, Tendsto (fun n => F n j) atTop (𝓝 (V j)))
    (hq : ∀ i, Tendsto (fun n => normalize (c n i)) atTop (𝓝 (q i)) ∧ ‖q i‖ = 1)
    (hf : ∀ n, Selection.Fixed per L M (x n) b d (F n) (w n) (c n))
    (ha : Achieved per t b d V q) :
    ∃ f r, Selection.AtAngle per L M t b d V f r ∧ Achieved per t b d V r := by
  obtain ⟨f,r,h⟩ := RegularLimit.select_limit_frame (w:=w) hn hx hv
    (fun n j => (hf n j).1)
  have h' := h.fixed
  have hx' := hx.mono_right nhdsWithin_le_nhds
  have hz : Limit.s 1 (I*t) ≠ 0 := by rwa [s_one]
  have hw (i u) : Tendsto (fun n => w n i u) atTop (𝓝 (f i u)) := by
    have hT (j k) : Tendsto (fun n => Selection.transfer per L M (x n) b d u j k) atTop
        (𝓝 (Selection.transfer per L M t b d u j k)) := by
      have hh := transfer_entry_tendsto per M (order per L) tendsto_const_nhds
        tendsto_const_nhds hx' (b:=b) (d:=d) tendsto_const_nhds tendsto_const_nhds hz u j k
      simpa only [transfer_one] using hh
    have hh := Selection.eigen_limit hT (v:=fun n => F n i) (w:=V i) (f:=fun n => w n i u)
      (fun j => ((show Continuous (fun y : EuclideanSpace ℂ (Sector L M) => y j) by
        fun_prop).tendsto _).comp (hv i))
      (fun n => (F n).orthonormal.1 i) (fun n => (hf n i).1 u)
    rw [Selection.expectation_eq (V.orthonormal.1 i) ((h' i).1 u)] at hh
    exact hh.1
  have hTQ (i) : (Selection.equation per L M t b d (f i)).TQ
      ((Selection.equation per L M t b d (f i)).eval (q i)) := by
    rw [← equation_one]
    apply TQ_limit per M (W:=fun n => w n i) tendsto_const_nhds tendsto_const_nhds
      hx' tendsto_const_nhds tendsto_const_nhds hz (hq i).1 (hw i)
    intro n
    rw [equation_one]
    exact (Selection.normalized_solution (hf n i).2).1.2.1
  have hne (i) : q i ≠ 0 := norm_ne_zero_iff.mp (by rw [(hq i).2]; exact one_ne_zero)
  obtain ⟨a,h₁,h₂⟩ := unique_columns_tq hM hs hp ht hr h' hne hTQ
  refine ⟨f,r,h,?_⟩
  rw [funext h₂]
  exact PaperAttain.rescale ha a h₁

#print axioms pass_angle
end XXZ.Annals55.BetheFrame
end
