import AFOIrrXFourier

/-! Strip convergence via ClaudeTBALimRes.fX_bound and tendsto_mulC.
The common bound is obtained before taking any limit in the row space. -/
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

theorem strip_bound (b z : ℝ) {k : ℕ} (hk : 1 ≤ k) {y₀ : ℝ} (hy0 : 0 ≤ y₀)
    (hy : y₀ < π * (row α k).c) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (k:ℕ∞) ≤ len (a n) ∧ ∀ κ,
      Real.cosh (y₀ * κ) * ‖fS (a n) b z k κ‖ ≤ M * sech δ κ ∧
      Real.cosh (y₀ * κ) * ‖XS (a n) b z k κ‖ ≤ M * sech δ κ := by
  have hπ := Real.pi_pos
  have hL := inf_of_irrational h0 h.le hi
  have hI := hL.isInf
  have hN := fun n => isLen_len (ha0 n) (ha2 n)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (π * (row α k).c - y₀) / 2 := ⟨_, rfl⟩
  obtain ⟨C,hC⟩ := bd_seq h0 ha b
  have hC0 : 0 ≤ C := (bdD_nonneg (a 0) b).trans (hC 0)
  obtain ⟨M, hM⟩ : ∃ M, M = 2 + 2 * ∑ _i ∈ Finset.range k, C := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine ⟨δ, M, hδ0, ?_⟩
  have e1 : ∀ᶠ n in atTop, y₀ + δ < π * (row (a n) k).c :=
    ((hI.row_stable h.le ha ha2 k).2.2.const_mul π).eventually (lt_mem_nhds (by rw [hδ]; linarith))
  filter_upwards [e1, hL.same ha hN k] with n h1 h3
  refine ⟨h3.1.le, fun κ => ?_⟩
  have hb1 := fX_bound ((hN n).adm hk h3.1.le) hk (fun j => ft (hole (a n) b z j).fn κ) κ
  have hs : ∑ i ∈ Finset.range k, ‖ft (hole (a n) b z (i+1)).fn κ‖ ≤ ∑ _i ∈ Finset.range k, C :=
    Finset.sum_le_sum fun i _ => (ft_le _ κ).trans (((norm_bounds (ha0 n) (ha2 n) b z _).2.2).trans (hC n))
  have pC := Ch_pos (row (a n) k).c κ
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hr : Real.cosh (y₀ * κ) / Ch (row (a n) k).c κ ≤ sech δ κ := by
    have h4 := Ch_ratio (x := y₀/π) (y := (row (a n) k).c) (by positivity) (by
      rw [div_le_iff₀ hπ]; linarith) κ
    have h5 : Ch (y₀/π) κ = Real.cosh (y₀ * κ) := by unfold Ch; rw [mul_div_cancel₀ _ hπ.ne']
    have h6 : π * ((row (a n) k).c - y₀/π) = π * (row (a n) k).c - y₀ := by field_simp
    rw [h5, h6] at h4
    exact h4.trans (sech_anti hδ0.le (by linarith) κ)
  have key : ∀ w : ℂ, Ch (row (a n) k).c κ * ‖w‖ ≤ M → Real.cosh (y₀ * κ) * ‖w‖ ≤ M * sech δ κ := by
    intro w hw
    calc Real.cosh (y₀ * κ) * ‖w‖ = Real.cosh (y₀ * κ) / Ch (row (a n) k).c κ * (Ch (row (a n) k).c κ * ‖w‖) := by
          field_simp
      _ ≤ sech δ κ * M := mul_le_mul hr hw (mul_nonneg pC.le (norm_nonneg _)) (sech_pos _ _).le
      _ = _ := mul_comm _ _
  exact ⟨key _ (hb1.1.trans (by rw [hM]; linarith)), key _ (hb1.2.trans (by rw [hM]; linarith))⟩


theorem strip_convergence (b z : ℝ) {k : ℕ} (hk : 1 ≤ k) {y₀ : ℝ} (hy0 : 0 ≤ y₀)
    (hy : y₀ < π * (row α k).c) :
    TendstoUniformlyOn (fun n (p : ℝ × ℝ) => mulC (fS (a n) b z k) p.2 p.1)
        (fun p => mulC (fS α b z k) p.2 p.1) atTop {p | |p.2| ≤ y₀} ∧
    Tendsto (fun n => ∫ κ, Real.cosh (y₀ * κ) * ‖XS (a n) b z k κ - XS α b z k κ‖)
      atTop (𝓝 0) ∧
    TendstoUniformlyOn (fun n (p : ℝ × ℝ) => mulC (XS (a n) b z k) p.2 p.1)
        (fun p => mulC (XS α b z k) p.2 p.1) atTop {p | |p.2| ≤ y₀} := by
  obtain ⟨δ,M,hδ,hB⟩ := strip_bound h0 h hi ha0 ha2 ha b z hk hy0 hy
  have hlen : (k:ℕ∞) ≤ len α := by rw [(len_eq_top_iff h0 h.le).2 hi]; exact le_top
  have hT := fun κ => multipliers_limit h0 h hi ha0 ha2 ha b z κ hk
  have c₀ := fX_ft h0 h.le b z hk hlen
  have hc : ∀ᶠ n in atTop, Continuous (fS (a n) b z k) ∧ Continuous (XS (a n) b z k) :=
    hB.mono fun n h1 => by
      have c := fX_ft (ha0 n) (ha2 n) b z hk h1.1
      exact ⟨c.1.2 ▸ ft_cont c.1.1.int, c.2.2 ▸ ft_cont c.2.1.int⟩
  exact ⟨(tendsto_mulC hδ (hc.mono fun n h1 => h1.1) (c₀.1.2 ▸ ft_cont c₀.1.1.int)
      (hB.mono fun n h1 κ => (h1.2 κ).1) fun κ => (hT κ).2.2.1).2,
    tendsto_mulC hδ (hc.mono fun n h1 => h1.2) (c₀.2.2 ▸ ft_cont c₀.2.1.int)
      (hB.mono fun n h1 κ => (h1.2 κ).2) fun κ => (hT κ).2.2.2⟩

#print axioms strip_bound
#print axioms strip_convergence
end Main
end XXZ.AnnalsGibbs.TBA
end
