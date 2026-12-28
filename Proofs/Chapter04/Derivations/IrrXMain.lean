import AFOIrrXStrip

/-! Real axis and closed substrips for any representatives in the equilibrium class. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA
open Plane Plane.IrrCompact Smooth
namespace Main

variable {α b z : ℝ} {a : ℕ → ℝ}

variable (h0 : 0 < α) (h : α < 1/2) (hi : Irrational α)
  (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a atTop (𝓝 α))
include h0 h hi ha0 ha2 ha

theorem axis_convergence (b z : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    TendstoUniformly (fun n => fDf (a n) (fun j => (hole (a n) b z j).fn) k)
        (fDf α (fun j => (hole α b z j).fn) k) atTop ∧
      TendstoUniformly (fun n => XDf (a n) (fun j => (hole (a n) b z j).fn) k)
        (XDf α (fun j => (hole α b z j).fn) k) atTop := by
  have hL := inf_of_irrational h0 h.le hi
  have hlen : (k:ℕ∞) ≤ len α := by rw [(len_eq_top_iff h0 h.le).2 hi]; exact le_top
  have hc := mul_pos Real.pi_pos (hL.c_pos hk le_top)
  obtain ⟨u1, _, u2⟩ := strip_convergence h0 h hi ha0 ha2 ha b z hk le_rfl hc
  have hs := hL.same ha (fun n => isLen_len (ha0 n) (ha2 n)) k
  have h00 : ∀ x : ℝ, (x, (0:ℝ)) ∈ {p : ℝ × ℝ | |p.2| ≤ 0} := fun x => by simp
  rw [Metric.tendstoUniformlyOn_iff] at u1 u2
  constructor
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [u1 ε hε, hs] with n h1 h2 x
    have h3 := h1 (x, 0) (h00 x)
    rw [(fX_axis h0 h.le b z hk hlen x).1, (fX_axis (ha0 n) (ha2 n) b z hk h2.1.le x).1, Complex.dist_eq,
      ← Complex.ofReal_sub, Complex.norm_real] at h3
    exact h3
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [u2 ε hε, hs] with n h1 h2 x
    have h3 := h1 (x, 0) (h00 x)
    rw [(fX_axis h0 h.le b z hk hlen x).2, (fX_axis (ha0 n) (ha2 n) b z hk h2.1.le x).2, Complex.dist_eq,
      ← Complex.ofReal_sub, Complex.norm_real] at h3
    exact h3

variable {l T H : ℕ → ℕ → ℝ → ℝ} (hS : ∀ n, Equil (a n) b z (l n) (T n) (H n))
  {l₀ T₀ H₀ : ℕ → ℝ → ℝ} (hS₀ : Equil α b z l₀ T₀ H₀)
include hS hS₀

theorem irrational_X_by_compactness {j : ℕ} (hj : 1 ≤ j) :
    (∀ (X : ℕ → ℝ → ℝ) (X₀ : ℝ → ℝ), (∀ᶠ n in atTop, IsXP (a n) (H n) j (X n)) → IsXP α H₀ j X₀ →
      TendstoUniformly X X₀ atTop) ∧
    ∀ y₀ : ℝ, 0 ≤ y₀ → y₀ < π * (pair α j).B → TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) => mulP (fun κ => XDP (a n) κ (fun i => trP (H n i) κ) j) p.2 p.1)
      (fun p => mulP (fun κ => XDP α κ (fun i => trP (H₀ i) κ) j) p.2 p.1) atTop {p | |p.2| ≤ y₀} := by
  have hN := (len_eq_top_iff h0 h.le).2 hi
  have hj0 : (j:ℕ∞) ≤ len α := by rw [hN]; exact le_top
  have hr : ∀ᶠ n in atTop, (j:ℕ∞) ≤ len (a n) :=
    (row_reached (inf_of_irrational h0 h.le hi) ha0 ha2 ha j).mono fun n hn => hn.le
  refine ⟨fun X X₀ hX hX₀ => ?_, fun y₀ h1 h2 => ?_⟩
  · rw [(isXP_lib h0 h.le hS₀ hj hj0).2 X₀ hX₀]
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [hr,hX,Metric.tendstoUniformly_iff.1
      (axis_convergence h0 h hi ha0 ha2 ha b z hj).2 ε hε] with n h3 h4 h5 x
    rw [(isXP_lib (ha0 n) (ha2 n) (hS n) hj h3).2 (X n) h4]
    exact h5 x
  · rw [(pair_eq α j hj).2.2.2.2] at h2
    have h3 := (strip_convergence h0 h hi ha0 ha2 ha b z hj h1 h2).2.2
    have e1 : (fun κ => XDP α κ (fun i => trP (H₀ i) κ) j) = XS α b z j :=
      funext fun κ => XDP_lib h0 h.le hS₀ hj hj0 κ
    rw [e1]
    refine h3.congr ?_
    filter_upwards [hr] with n h4 p _
    have e2 : (fun κ => XDP (a n) κ (fun i => trP (H n i) κ) j) = XS (a n) b z j :=
      funext fun κ => XDP_lib (ha0 n) (ha2 n) (hS n) hj h4 κ
    rw [e2]; rfl

#print axioms axis_convergence
#print axioms irrational_X_by_compactness
end Main
end XXZ.AnnalsGibbs.TBA
end
