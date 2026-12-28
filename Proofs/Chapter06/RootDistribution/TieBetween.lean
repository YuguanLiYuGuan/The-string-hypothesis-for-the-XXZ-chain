import Original56.TiePlane
import Original56.ArcArith

/-!
The intervening edges for Δ = cos πα, 0 < α ≤ 1/2 (13b_precision.tex:168-184).

For v_r > 1 the edges strictly between the stronger interior edge t' and the end edge g' of row r have the heights π+πX with
X = -σA_r+2kα, 0 < k < v_r.  By `between_row` each of them is off all recorded end edges, so (5.28) holds there.

* `flat_edge`: at such an edge 𝒟 is harmonic near the real line (no jump).
* `between_jump`: D_b = 𝓛_{t'+y} - 𝓛_{b+y} has [∂_yD_b]/2π = -ρ_r.
* `between_pos`: D_b > 0 for small y ≠ 0 implies D_b > 0 at y = 0, by Hopf's lemma.
* `masses_between`: M_{b-a} = M_{b+a} = M_{t'+a} = M_{g'-a} and M_{t'-a} = M_{t'+a} + ρ_r for every measure with the jumps
  (5.28)-(5.29).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Ang.Tie Har
open Axis (Cyl VC mC)
open Smooth (mulS mulC Decay)

variable {α : ℝ} {Λ : ℕ∞}

/-- Reflection of the second coordinate keeps the null sets. -/
theorem ae_reflect {P : ℝ × ℝ → Prop} (h : ∀ᵐ p, P p) : ∀ᵐ p : ℝ × ℝ, P (p.1, -p.2) := by
  rw [Measure.volume_eq_prod] at h ⊢
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))).quasiMeasurePreserving.ae h

theorem DP_off (μ : Measure Cyl) {q X : ℝ} {m : ℤ} (h : q = X + 2 * m) (y x : ℝ) :
    DP α μ (π * q + y) x = DP α μ (π * X + y) x := by
  subst h
  unfold DP
  exact congrArg₂ (· - ·) (VP_per μ m (by ring) x) (VP_per μ m (by ring) x)

theorem DP_neg {μ : Measure Cyl} (hμ : μ.map reflCyl = μ) (s x : ℝ) : DP α μ (-s) x = -DP α μ s x := by
  unfold DP
  rw [show -s - π*α = -(s + π*α) by ring, show -s + π*α = -(s - π*α) by ring, VP_neg hμ, VP_neg hμ]; ring

section Jump
variable (hL : IsLen α Λ) (b z : ℝ) {μ : Measure Cyl} (hμ : μ.map reflCyl = μ)
  (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Ang.hE Λ α b z) μ r)
include hL hμ hR

/-- 13b_precision.tex:174-176: at an edge strictly between the end edges A_q and A_q+c_q, 𝒟 is harmonic near the real line. -/
theorem flat_edge {q : ℕ} (h1 : 1 ≤ q) (h2 : (q:ℕ∞) ≤ Λ) {X : ℝ} (hX : (row α q).A < nd X)
    (hX' : nd X < (row α q).A + (row α q).c) (x₀ : ℝ) : KinkAt α μ X x₀ 0 := by
  obtain ⟨w, m, hw, rfl⟩ := nd_rep X
  rw [nd_of hw] at hX hX'
  obtain ⟨q, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by omega⟩
  have hπ := Real.pi_pos
  obtain ⟨c0, c1, c2, -⟩ := row_data hL h1 h2
  have uv := harm_UV hL b z h1 h2
  have hd := (exists_I hL b z h1 h2).1
  have key : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → KinkAt α μ (ε * |w|) x₀ 0 := fun ε hε => by
    have hε' : ∀ t : ℝ, |ε * t| = |t| := fun t => by rcases hε with rfl | rfl <;> simp
    have k1 := harm_height_at uv.1 (C := ε * (π * (|w| - (row α (q+1)).A)))
      (by rw [hε', abs_mul, abs_of_pos hπ, abs_of_pos (by linarith)]; exact mul_lt_mul_of_pos_left (by linarith) hπ) x₀
    have k2 := harm_height_at uv.2 (C := ε * (π * (|w| - (row α (q+1)).c)))
      (by rw [hε', abs_mul, abs_of_pos hπ, abs_of_pos (by linarith)]; exact mul_lt_mul_of_pos_left (by linarith) hπ) x₀
    have k3 := harm_height_at hd (C := ε * (π * (|w| - ((row α (q+1)).A + (row α (q+1)).c))))
      (by rw [hε', abs_mul, abs_of_pos hπ, abs_of_neg (by linarith)]; exact mul_lt_mul_of_pos_left (by linarith) hπ) x₀
    obtain ⟨e, c⟩ := Corner.of_harmonic ((k1.add k2).add k3.neg)
    have hδ : 0 < π * min (|w| - (row α (q+1)).A) ((row α (q+1)).A + (row α (q+1)).c - |w|) :=
      mul_pos hπ (lt_min (by linarith) (by linarith))
    refine ⟨_, e, e, _, hδ, c, by ring, ?_⟩
    have base : ∀ᵐ p : ℝ × ℝ, |p.2| < π * min (|w| - (row α (q+1)).A) ((row α (q+1)).A + (row α (q+1)).c - |w|) →
        DP α μ (π * |w| + p.2) p.1 = JU α (Ang.hE Λ α b z) (q+1) p.1 (p.2 + π * (|w| - (row α (q+1)).A)) +
          JV α (Ang.hE Λ α b z) (q+1) p.1 (p.2 + π * (|w| - (row α (q+1)).c)) -
            JD α (Ang.hE Λ α b z) (q+1) p.1 (p.2 + π * (|w| - ((row α (q+1)).A + (row α (q+1)).c))) := by
      filter_upwards [ae_shift2 (-(π * |w|)) (off_eq hL hR)] with p hp hy
      obtain ⟨a1, a2⟩ := abs_lt.1 hy
      have b1 := mul_le_mul_of_nonneg_left (min_le_left (|w| - (row α (q+1)).A) ((row α (q+1)).A + (row α (q+1)).c - |w|)) hπ.le
      have b2 := mul_le_mul_of_nonneg_left (min_le_right (|w| - (row α (q+1)).A) ((row α (q+1)).A + (row α (q+1)).c - |w|)) hπ.le
      have h := congrArg Complex.re (hp q h2 (by linarith) (by linarith))
      simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re] at h
      unfold DP JU JV JD Jf
      rw [show π * |w| + p.2 - π*α = p.2 - -(π * |w|) - π*α by ring,
        show π * |w| + p.2 + π*α = p.2 - -(π * |w|) + π*α by ring, h]
      congr 4 <;> ring
    rcases hε with rfl | rfl
    · filter_upwards [base] with p hp _ hy
      rw [one_mul, hp hy]
      simp only [Pi.add_apply, Pi.neg_apply, pt_re, pt_im, one_mul]; ring
    · filter_upwards [ae_reflect base] with p hp _ hy
      have h := hp (by rwa [abs_neg])
      rw [show π * (-1 * |w|) + p.2 = -(π * |w| + -p.2) by ring, DP_neg hμ, h]
      simp only [Pi.add_apply, Pi.neg_apply, pt_re, pt_im]
      have o : ∀ (Φ : ℝ → ℂ) (C : ℝ), Jf Φ p.1 (-p.2 + π * C) = -Jf Φ p.1 (p.2 + -1 * (π * C)) := fun Φ C => by
        rw [← Jf_odd]; congr 1; ring
      unfold JU JV JD
      rw [o, o, o]; ring
  have hs : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ w = ε * |w| := by
    rcases abs_cases w with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨1, .inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [h]; ring⟩
  obtain ⟨ε, hε, e⟩ := hs
  obtain ⟨f, P, M, δ, hδ, c, hj, h⟩ := key ε hε
  refine ⟨f, P, M, δ, hδ, c, hj, ?_⟩
  filter_upwards [h] with p hp h3 h4
  rw [DP_off μ (m := m) rfl, ← hp h3 h4, ← e]

/-- 𝓛 at t'+y minus 𝓛 at the edge after k shifts, 0 ≤ k < v_r: only 𝒟 at t' itself has a jump, and it enters once. -/
theorem between_diff {r : ℕ} (h1 : 1 ≤ r) (h : ((r+1:ℕ):ℕ∞) ≤ Λ) {x₀ : ℝ} (hx : x₀ ≠ 0) : ∀ k : ℕ, k < (row α r).v →
    ∃ (f : ℂ → ℝ) (P M δ : ℝ), 0 < δ ∧ Corner f x₀ P M ∧ P - M = 2 * π * (if k = 0 then 0 else -rhoE Λ α b z r x₀) ∧
      ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 → |p.2| < δ →
        LP α μ (π * (-((row α r).σ * (row α r).A) + 2 * (0:ℕ) * α) + p.2) p.1 -
          LP α μ (π * (-((row α r).σ * (row α r).A) + 2 * k * α) + p.2) p.1 = f (pt p.1 p.2)
  | 0 => fun _ => by
    obtain ⟨e, c⟩ := Corner.of_harmonic (harmonicAt_const (0:ℝ) (x := (x₀:ℂ)))
    refine ⟨_, e, e, 1, one_pos, c, by simp, Eventually.of_forall fun p _ _ => by rw [sub_self]⟩
  | k+1 => fun hk => by
    obtain ⟨f, P, M, δ, hδ, c, hj, he⟩ := between_diff h1 h hx k (by omega)
    have K : ∀ i : ℕ, i < (row α r).v →
        KinkAt α μ (-((row α r).σ * (row α r).A) + 2 * i * α) x₀ (if i = 0 then rhoE Λ α b z r x₀ else 0) := fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simpa using exit_corner hL b z hR h1 (lt_of_succ h) x₀
      · obtain ⟨q, a1, a2, a3, a4⟩ := between_row hL h1 h h0 hi
        rw [ite_eq_right h0.ne']
        exact flat_edge hL b z hμ hR a1 a2 a3 a4 x₀
    obtain ⟨f₁, P₁, M₁, δ₁, hδ₁, c₁, hj₁, he₁⟩ := K k (by omega)
    obtain ⟨f₂, P₂, M₂, δ₂, hδ₂, c₂, hj₂, he₂⟩ := K (k+1) hk
    obtain ⟨e₃, c₃⟩ := Corner.of_harmonic (harm_Th_at hx (π * (-((row α r).σ * (row α r).A) + 2 * k * α)))
    obtain ⟨e₄, c₄⟩ := Corner.of_harmonic (harm_Th_at hx (π * (-((row α r).σ * (row α r).A) + 2 * (k+1:ℕ) * α)))
    refine ⟨_, _, _, min δ (min δ₁ δ₂), lt_min hδ (lt_min hδ₁ hδ₂),
      (c.add ((c₁.add c₂).const_mul (-1))).add (c₃.add (c₄.const_mul (-1))), ?_, ?_⟩
    · rw [ite_eq_right (Nat.succ_ne_zero k)] at hj₂ ⊢
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · simp only [ite_true] at hj hj₁
        linear_combination hj - hj₁ - hj₂
      · rw [ite_eq_right h0.ne'] at hj hj₁
        linear_combination hj - hj₁ - hj₂
    · filter_upwards [he, he₁, he₂] with p g g₁ g₂ h3 h4
      have h5 := h4.trans_le (min_le_right _ _)
      rw [← g h3 (h4.trans_le (min_le_left _ _)), ← g₁ h3 (h5.trans_le (min_le_left _ _)),
        ← g₂ h3 (h5.trans_le (min_le_right _ _)), pt_re, pt_im]
      unfold LP DP
      rw [show π * (-((row α r).σ * (row α r).A) + 2 * (k+1:ℕ) * α) + p.2 - π*α =
        π * (-((row α r).σ * (row α r).A) + 2 * k * α) + p.2 + π*α by push_cast; ring,
        add_comm p.2 (π * (-((row α r).σ * (row α r).A) + 2 * k * α)),
        add_comm p.2 (π * (-((row α r).σ * (row α r).A) + 2 * (k+1:ℕ) * α))]
      ring

variable {U : Set ℝ} {G : ℝ → ℝ → Prop} {n : ℕ} {D : ℝ → ℕ → ℝ → ℝ} (hD : DV α μ U G n D)
include hD

/-- **The jump of ∂_yD_b** (13b_precision.tex:176-182). -/
theorem between_jump {r k : ℕ} (h1 : 1 ≤ r) (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (hk : 0 < k) (hkv : k < (row α r).v) (hn : k ≤ n)
    (hU : -((row α r).σ * (row α r).A) ∈ U) {x₀ : ℝ} (hx : x₀ ≠ 0) :
    ∃ P M : ℝ, Corner (fun w => edgeW D (-((row α r).σ * (row α r).A)) 0 w - edgeW D (-((row α r).σ * (row α r).A)) k w) x₀ P M ∧
      (P - M) / (2*π) = -rhoE Λ α b z r x₀ := by
  obtain ⟨f, P, M, δ, hδ, c, hj, he⟩ := between_diff hL b z hμ hR h1 h hx k hkv
  refine ⟨P, M, c.congr (DV_eq hD hU (Nat.zero_le n) hn hx c.cont hδ he), ?_⟩
  rw [hj, ite_eq_right hk.ne']
  have := Real.pi_ne_zero
  field_simp

/-- **D_b > 0 at the tie** (13b_precision.tex:183-184). -/
theorem between_pos {r k : ℕ} (h1 : 1 ≤ r) (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (hk : 0 < k) (hkv : k < (row α r).v) (hn : k ≤ n)
    (hU : -((row α r).σ * (row α r).A) ∈ U) {x₀ : ℝ} (hx : x₀ ≠ 0)
    (hoff : ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 →
      edgeW D (-((row α r).σ * (row α r).A)) k w < edgeW D (-((row α r).σ * (row α r).A)) 0 w) :
    D (-((row α r).σ * (row α r).A)) k x₀ < D (-((row α r).σ * (row α r).A)) 0 x₀ := by
  obtain ⟨P, M, c, hj⟩ := between_jump hL b z hμ hR hD h1 h hk hkv hn hU hx
  have hρ := (eq_pos hL b z r h1 (lt_of_succ h).le x₀).2
  have h2 : (0:ℝ) < 2 * π := by have := Real.pi_pos; positivity
  have hJ : P ≤ M := by
    have := (div_eq_iff h2.ne').1 hj
    nlinarith
  have := c.pos hJ (hoff.mono fun w hw h0 => sub_pos.2 (hw h0))
  simpa [edgeW, sub_pos] using this
end Jump

/-! ### The line densities at the intervening edges -/

section Masses
variable {ρ : ℕ → ℝ → ℝ} {m : Measure (Circ × ℝ)} (hL : IsLen α Λ) (hJ : Jumps α Λ ρ m)
include hL hJ

/-- (5.28) at every edge strictly between A_q and A_q+c_q, on both sides of π. -/
theorem lineM_flat {q : ℕ} (h1 : 1 ≤ q) (h2 : (q:ℕ∞) ≤ Λ) {X : ℝ} (hX : (row α q).A < nd X)
    (hX' : nd X < (row α q).A + (row α q).c) :
    lineM m ((π + π * X - π*α : ℝ) : Circ) = lineM m ((π + π * X + π*α : ℝ) : Circ) := by
  obtain ⟨w, i, hw, rfl⟩ := nd_rep X
  rw [nd_of hw] at hX hX'
  have hπ := Real.pi_pos
  have f := hJ.flat q h1 h2 (π * |w|) (mul_lt_mul_of_pos_left hX hπ) (mul_lt_mul_of_pos_left hX' hπ)
  have per : ∀ {s t : ℝ} (j : ℤ), s = t + j * (2*π) → ((s : ℝ) : Circ) = (t : Circ) := fun {s t} j e =>
    by
    rw [e, AddCircle.coe_add, show (j:ℝ) * (2*π) = j • (2*π) by rw [zsmul_eq_mul], AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, add_zero]
  rcases abs_cases w with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h] at f
    rw [per i (show π + π * (w + 2 * i) - π*α = π + (π * w - π*α) + i * (2*π) by ring),
      per i (show π + π * (w + 2 * i) + π*α = π + (π * w + π*α) + i * (2*π) by ring), f]
  · rw [h] at f
    rw [per (i+1) (show π + π * (w + 2 * i) - π*α = -(π + (π * -w + π*α)) + (i+1:ℤ) * (2*π) by push_cast; ring),
      per (i+1) (show π + π * (w + 2 * i) + π*α = -(π + (π * -w - π*α)) + (i+1:ℤ) * (2*π) by push_cast; ring),
      AddCircle.coe_neg, AddCircle.coe_neg, hJ.refl, hJ.refl, f]

/-- **The densities at the intervening edges** (13b_precision.tex:174-182), with t' = t_r, a = πα, b = t'+2ka and g' = t'+2v_ra:
they agree at b-a, b+a, t'+a and g'-a, and M_{t'-a} = M_{t'+a} + ρ_r. -/
theorem masses_between {r : ℕ} (h1 : 1 ≤ r) (h : ((r+1:ℕ):ℕ∞) ≤ Λ) :
    (∀ k : ℕ, 0 < k → k < (row α r).v →
      lineM m ((tU α r + 2 * k * (π*α) - π*α : ℝ) : Circ) = lineM m ((tU α r + 2 * k * (π*α) + π*α : ℝ) : Circ) ∧
      lineM m ((tU α r + 2 * k * (π*α) + π*α : ℝ) : Circ) = lineM m ((tU α r + π*α : ℝ) : Circ)) ∧
    lineM m ((tU α r + 2 * (row α r).v * (π*α) - π*α : ℝ) : Circ) = lineM m ((tU α r + π*α : ℝ) : Circ) ∧
    lineM m ((tU α r - π*α : ℝ) : Circ) = lineM m ((tU α r + π*α : ℝ) : Circ) + Plane.dens (ρ r) := by
  have s1 : ∀ k : ℕ, 0 < k → k < (row α r).v →
      lineM m ((tU α r + 2 * k * (π*α) - π*α : ℝ) : Circ) = lineM m ((tU α r + 2 * k * (π*α) + π*α : ℝ) : Circ) :=
        fun k h0 hk => by
    obtain ⟨q, a1, a2, a3, a4⟩ := between_row hL h1 h h0 hk
    have e : tU α r + 2 * k * (π*α) = π + π * (-((row α r).σ * (row α r).A) + 2 * k * α) := by unfold tU; ring
    rw [e]; exact lineM_flat hL hJ a1 a2 a3 a4
  have s2 : ∀ k : ℕ, k < (row α r).v →
      lineM m ((tU α r + 2 * k * (π*α) + π*α : ℝ) : Circ) = lineM m ((tU α r + π*α : ℝ) : Circ) := fun k => by
    induction k with
    | zero => intro _; congr 2; push_cast; ring
    | succ k ih =>
      intro hk
      rw [← s1 (k+1) (by omega) hk, ← ih (by omega)]
      congr 2; push_cast; ring
  have hv := (inv_of_le hL (lt_of_succ h).le).v_pos
  refine ⟨fun k h0 hk => ⟨s1 k h0 hk, s2 k hk⟩, ?_, hJ.exit r h1 (lt_of_succ h)⟩
  rw [← s2 ((row α r).v - 1) (by omega)]
  congr 2; push_cast [Nat.cast_sub hv]; ring
end Masses

end XXZ.AnnalsGibbs.TBA.Original

#print axioms XXZ.AnnalsGibbs.TBA.Original.between_jump
#print axioms XXZ.AnnalsGibbs.TBA.Original.between_pos
#print axioms XXZ.AnnalsGibbs.TBA.Original.masses_between
