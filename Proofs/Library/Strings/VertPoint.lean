import StringsIX.VertResult

/-! Pointwise strict comparisons of Lemma 5.1. Regularity need
only be checked for the original starting observation. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs.Inversion.Reorder.Fusion MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
set_option maxHeartbeats 490000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

variable {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
  {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  {J : ℕ → T → Point → ℝ}

namespace Family
variable {f : Family T ι} {S R : Sigma ι → ℂ → ℕ → ℂ}

variable {z : Point}

omit [TopologicalSpace T] [PreconnectedSpace T] in
theorem Shifts.regular (hs : f.Shifts) (hz : z.1 ≠ 0) (hq : f.Regular z)
    (n : ℤ) : f.Regular (slide f.e.α n z) := by
  intro r y b j
  let i := n.toNat
  let a := (-n).toNat
  have he : (i:ℤ)-a = n := by unfold i a; omega
  obtain ⟨k,hk⟩ := slide_initial f.e z a i
  rw [he] at hk
  have hi : f.e.u (initial f.e.α z (a+b)) i =
      initial f.e.α (slide f.e.α n z) b + k*(Real.pi:ℂ)*Complex.I := by
    rw [u_initial] at hk ⊢
    unfold initial
    rw [← sub_eq_of_eq_add hk]
    push_cast
    ring
  obtain ⟨c,d,_,_,h⟩ := (hs r y _ _ i j k (start_regular hz) hi).coefficients
  have hne := hq r y (a+b) (i+j)
  rw [(h j (by omega)).1] at hne
  exact right_ne_zero_of_mul hne

omit [PreconnectedSpace T] in
theorem single_point (hS : f.Represents S) (hR : f.RepresentsRight R)
    (hs : f.Strips) (hz : z.1 ≠ 0) (hq : f.Regular z)
    (hv : ∀ M, test f.e.α (M+2) z → f.Vertical S R J z M) :
    f.Single (normalized J) z := by
  have hi := hs.inversion hz hq
  have hl : f.LeftLimit S J z := by
    refine left_of_integral (fun M ht => (hv M ht).integral) ?_
    intro D hd ht u
    obtain ⟨M,rfl⟩ : ∃ M, D = M+2 := ⟨D-2,by omega⟩
    exact (hv M ht).rate hi hz hq hS hR ht u
  refine ⟨fun _ => ite_eq_left rfl,?_⟩
  intro D hD hh
  have hd : D ≠ 1 := by omega
  simp only [normalized,ite_eq_right hd]
  obtain ⟨hc,h0,h⟩ := hl D hD hh
  refine ⟨hc,h0,fun u => hi.divide hz hh ?_⟩
  unfold Rate at h ⊢
  refine (h u).congr' ?_
  filter_upwards with y
  rw [hS z hz hq u y D]


theorem xi_point (hS : f.Represents S) (hR : f.RepresentsRight R)
    (hs : f.Strips) (hz : z.1 ≠ 0) (hq : f.Regular z) {s : ℤ}
    (he : ∀ i j : ℤ, H f.e.α z i = H f.e.α z j ↔ s ∣ i-j)
    (hv : ∀ x : Point, x.1 ≠ 0 → ∀ M, test f.e.α (M+2) x → f.Vertical S R J x M) :
    f.Xi z := by
  have hf (n : ℤ) : f.Single (normalized J) (slide f.e.α n z) :=
    single_point hS hR hs hz (hs.move.regular hz hq n) (hv _ hz)
  exact (hs.move.forward hz hf f.start 1).xi hz (hs.inversion hz hq) he

#print axioms Shifts.regular
#print axioms single_point
#print axioms xi_point
end Family
end XXZ.StringsIX.Segment.Plane
end
