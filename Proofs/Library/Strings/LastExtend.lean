import StringsIX.LastVariation
import StringsIX.LastTable
import StringsIX.LastLine
import StringsIX.LastCompact

/-! Build the approximating sequence of actual analytic transfer functions,
only using regularity of the original vertices on the chosen contour.
The scalar identities are used on that contour, never at a zero of Q. -/
noncomputable section
namespace XXZ.StringsIX.LastPair
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open Complex Set Filter Finset Selection
open scoped Topology
variable {M L s p : ℕ} {v : ℂ} {per : Bool} {t b d : ℝ} {K : Set ℂ}
    {x : Param M} {w : ℕ → Param M}
set_option maxHeartbeats 1300000

theorem safe_near (hK : IsCompact K) (hw : Tendsto w atTop (𝓝 x))
    (hn : safe per t s x K) :
    ∀ᶠ n in atTop, safe per t s (w n) K := by
  have he : ∀ᶠ n in atTop, ∀ i ∈ range (s+2), ∀ z ∈ K, vertex per t (w n) z i ≠ 0 := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have h := mem_range.mp hi
    exact regular hK hw (fun y z => vertex per t y z i)
      (fun _ _ => (vertex_cont per t i).continuousAt) (fun z hz => hn z hz i (by omega))
  filter_upwards [he] with n he z hz i hi using he i (mem_range.mpr (by omega)) z hz

theorem approximates (D : XXZ.Step70.Angles.Contour.Segment K 0 s)
    (hs : 1 < s) (ht : (s:ℝ)*t=p*Real.pi) (hv : ∀ z ∈ K, z.re ≠ 0)
    (hQ : ∀ j z, D.Q j z = vertex per t x z j)
    (hT : ∀ z ∈ frontier K, D.T 0 s z = scalar per L t d s x z)
    {f : ℕ → ℂ → ℂ} (hw : Tendsto w atTop (𝓝 x))
    (he : ∀ n, RegularLine per L t d (w n) (f n)) :
    Approximable D := by
  classical
  have hk : IsCompact (frontier K) := D.compact.of_isClosed_subset isClosed_frontier
    D.compact.isClosed.frontier_subset
  have hn : safe per t s x (frontier K) := fun z hz j hj =>
    by rw [← hQ]; exact D.vertex_ne j (by omega) hj z hz
  have hn' := safe_near hk hw hn
  let E (i : ℕ) := if h : safe per t s (w i) (frontier K)
    then table D.compact hv (he i).1 (he i).2.1 h else D
  refine ⟨E,?_,?_,?_⟩
  · refine replace_uniform (uniform hk hw (fun a z => vertex per t a z 0)
      (fun _ _ => (vertex_cont per t 0).continuousAt)) ?_ (fun z _ => (hQ 0 z).symm)
    filter_upwards [hn'] with i hi
    rw [show E i = table D.compact hv (he i).1 (he i).2.1 hi from dif_pos hi]
    exact fun _ _ => rfl
  · refine replace_uniform (uniform hk hw (scalar per L t d s)
      (fun z hz => scalar_cont per L t d (hv z (D.compact.isClosed.frontier_subset hz))
        (hn z hz))) ?_ (fun z hz => (hT z hz).symm)
    filter_upwards [hn'] with i hi
    rw [show E i = table D.compact hv (he i).1 (he i).2.1 hi from dif_pos hi]
    intro z hz
    exact (transfer_eq (he i).2.1 (hv z (D.compact.isClosed.frontier_subset hz))
      (hi z hz) 0 s (by omega) (by omega)).symm
  · filter_upwards [hn'] with i hi
    rw [show E i = table D.compact hv (he i).1 (he i).2.1 hi from dif_pos hi]
    obtain ⟨ω,hω⟩ := period per t (w i) ht
    exact ⟨⟨ω,fun z _ => hω z⟩,fun z hz => (he i).2.2 z (hv z hz)⟩

#print axioms safe_near
#print axioms approximates
end XXZ.StringsIX.LastPair
end
