import Original56.EdgeOffB
import Original56.TieMargin
import Original56.PlaneChain

/-!
The strict comparison and the uniform margin of 13b_precision.tex:91-188 for the finite chains with Δ = cos πα, 0 < α ≤ 1/2,
b real and 0 < ν ≤ 1/2 (z ≤ 0).  V is the potential of a weak limit μ of the root measures (1.3) of the joint eigenvectors with
the Gibbs law in the sectors m_L/L → ν, and 𝓛_θ(x) = log|sinh((x+iθ)/2)| - V(x+i(θ-a)) - V(x+i(θ+a)), a = πα (`edgePl`).

* `TieMasses`, `tieMasses`: the densities M_θ of μ on the lines at the four edges of a tie and at the edges between t' and g'
  (13b_precision.tex:146-160, 172-182), from (5.28)-(5.30); `masses_chain_*` for the chains.
* `margin_pot`, `margin_diff`: the uniform margins without the hypothesis `OffArc`.
* `margin_chain_irrational`: α irrational and z ≠ 0; `margin_chain_zero`: α irrational and every z ≤ 0, for the continuous
  versions of the differences of 𝓛 along a vertical line; `margin_chain_rational`: α rational, all ties of the table, the last
  one is r = J-1 with the full period D_J.

The margin ε does not depend on the subsequence, the sample or the limit μ.  The inputs are (1.6) from the Laplacian
(`PlaneChain`), the insertion for y ≠ 0 (`EdgeOffB`), which uses Lemma 5.1 along the path from b = z = 0, and Hopf's lemma at
the tie (`TiePlane`, `TieBetween`).  No strict bound is assumed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Ang.Tie
open Axis (Cyl VC mC)

variable {α : ℝ} {Λ : ℕ∞} {J : ℕ}

/-! ### The line densities at a tie -/

/-- g' = t_r + 2v_ra is π(1 - σ_{r+1}d_{r+1}) modulo 2π. -/
theorem end_height (α : ℝ) (r : ℕ) : ∃ k : ℤ,
    tU α r + 2 * (row α r).v * (π*α) = π - π * ((row α (r+1)).σ * (row α (r+1)).d) + k * (2*π) := by
  obtain ⟨-, k, hk⟩ := Plane.phase_int α r
  refine ⟨k, ?_⟩
  rw [← dG_next]
  unfold tU dG
  linear_combination (2*π) * hk

theorem circ_shift (x : ℝ) (k : ℤ) : ((x + k * (2*π) : ℝ) : Circ) = (x : Circ) := by
  rw [AddCircle.coe_add, show (k:ℝ) * (2*π) = k • (2*π) by rw [zsmul_eq_mul], AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero, add_zero]

/-- The densities M_θ = μ_θ at the tie of row r, a = πα, t' = t_r, g' = t_r + 2v_ra (13b_precision.tex:146-182). -/
structure TieMasses (α : ℝ) (Λ : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (m : Measure (Circ × ℝ)) (r : ℕ) : Prop where
  /-- M_{t'+a} = M_{g'-a} -/
  across : lineM m ((tU α r + π*α : ℝ) : Circ) = lineM m ((tU α r + 2 * (row α r).v * (π*α) - π*α : ℝ) : Circ)
  /-- M_{b-a} = M_{b+a} = M_{t'+a} for the edges b between t' and g' -/
  mid : ∀ k : ℕ, 0 < k → k < (row α r).v →
    lineM m ((tU α r + 2 * k * (π*α) - π*α : ℝ) : Circ) = lineM m ((tU α r + 2 * k * (π*α) + π*α : ℝ) : Circ) ∧
    lineM m ((tU α r + 2 * k * (π*α) + π*α : ℝ) : Circ) = lineM m ((tU α r + π*α : ℝ) : Circ)
  /-- M_{t'-a} - M_{t'+a} is the particle density ρ_r -/
  exit : 1 ≤ r → lineM m ((tU α r - π*α : ℝ) : Circ) = lineM m ((tU α r + π*α : ℝ) : Circ) + Plane.dens (ρ r)
  /-- and zero for the length two, t' = 0 -/
  exit_two : r = 0 → lineM m ((tU α r - π*α : ℝ) : Circ) = lineM m ((tU α r + π*α : ℝ) : Circ)
  /-- M_{g'-a} - M_{g'+a} is the particle density of the row s in which g' is the exit -/
  outer : ∀ s : ℕ, Run α Λ (r+1) s → (s:ℕ∞) < Λ → lineM m ((tU α r + 2 * (row α r).v * (π*α) - π*α : ℝ) : Circ) =
    lineM m ((tU α r + 2 * (row α r).v * (π*α) + π*α : ℝ) : Circ) + Plane.dens (ρ s)
  /-- or a difference of the two terminal densities -/
  outer_last : ∀ s : ℕ, Run α Λ (r+1) s → Λ = s → (row α s).σ = (row α (r+1)).σ →
    lineM m ((tU α r + 2 * (row α r).v * (π*α) - π*α : ℝ) : Circ) = Plane.dens (ρ s) ∧
    lineM m ((tU α r + 2 * (row α r).v * (π*α) + π*α : ℝ) : Circ) = Plane.dens τ
  outer_flip : ∀ s : ℕ, Run α Λ (r+1) s → Λ = s → (row α s).σ = -(row α (r+1)).σ →
    lineM m ((tU α r + 2 * (row α r).v * (π*α) - π*α : ℝ) : Circ) = Plane.dens τ ∧
    lineM m ((tU α r + 2 * (row α r).v * (π*α) + π*α : ℝ) : Circ) = Plane.dens (ρ s)
  /-- or zero at the last tie, g' = -g' = π modulo 2π -/
  closed : ((r+1:ℕ):ℕ∞) = Λ → lineM m ((tU α r + 2 * (row α r).v * (π*α) - π*α : ℝ) : Circ) = 0 ∧
    lineM m ((tU α r + 2 * (row α r).v * (π*α) + π*α : ℝ) : Circ) = 0

/-- **The densities at a tie** from (5.28)-(5.30). -/
theorem tieMasses {ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {m : Measure (Circ × ℝ)} (hL : IsLen α Λ) (hJ : Jumps α Λ ρ m)
    (he : ∀ J : ℕ, Λ = J → LineEnds α J ρ τ m) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) : TieMasses α Λ ρ τ m r := by
  obtain ⟨k, hk⟩ := end_height α r
  have same : ∀ s : ℕ, Run α Λ (r+1) s → (row α s).σ = (row α (r+1)).σ →
      ((tU α r + 2 * (row α r).v * (π*α) - π*α : ℝ) : Circ) = ((tU α s - π*α : ℝ) : Circ) ∧
      ((tU α r + 2 * (row α r).v * (π*α) + π*α : ℝ) : Circ) = ((tU α s + π*α : ℝ) : Circ) := fun s hs h1 => by
    constructor
    · rw [hk, ← hs.A_eq, ← h1, ← circ_shift (tU α s - π*α) k]; congr 1; unfold tU; ring
    · rw [hk, ← hs.A_eq, ← h1, ← circ_shift (tU α s + π*α) k]; congr 1; unfold tU; ring
  have flip : ∀ s : ℕ, Run α Λ (r+1) s → (row α s).σ = -(row α (r+1)).σ →
      ((tU α r + 2 * (row α r).v * (π*α) - π*α : ℝ) : Circ) = -((tU α s + π*α : ℝ) : Circ) ∧
      ((tU α r + 2 * (row α r).v * (π*α) + π*α : ℝ) : Circ) = -((tU α s - π*α : ℝ) : Circ) := fun s hs h1 => by
    have h2 : (row α (r+1)).σ = -(row α s).σ := by rw [h1, neg_neg]
    constructor
    · rw [hk, ← hs.A_eq, h2, ← AddCircle.coe_neg, ← circ_shift (-(tU α s + π*α)) (k+1)]
      congr 1; unfold tU; push_cast; ring
    · rw [hk, ← hs.A_eq, h2, ← AddCircle.coe_neg, ← circ_shift (-(tU α s - π*α)) (k+1)]
      congr 1; unfold tU; push_cast; ring
  have one : ∀ s : ℕ, Run α Λ (r+1) s → 1 ≤ s := fun s hs => by have := hs.lt; omega
  refine ⟨?_, fun k h0 h1 => ?_, fun h1 => hJ.exit r h1 (lt_of_succ h), fun h1 => ?_, fun s hs h1 => ?_, fun s hs h1 h2 => ?_,
    fun s hs h1 h2 => ?_, fun h1 => ?_⟩
  · rcases Nat.eq_zero_or_pos r with rfl | h1
    · congr 2
      have : ((row α 0).v : ℝ) = 1 := by simp [row]
      rw [this]; ring
    · exact ((masses_between hL hJ h1 h).2.1).symm
  · rcases Nat.eq_zero_or_pos r with rfl | h2
    · have : (row α 0).v = 1 := rfl
      omega
    · exact (masses_between hL hJ h2 h).1 k h0 h1
  · subst h1
    have h2 : tU α 0 = 0 := by simp [tU, row]
    rw [h2, zero_sub, zero_add, AddCircle.coe_neg, hJ.refl]
  · have h3 : (row α s).σ = (row α (r+1)).σ := by
      rcases hs.fin with h3 | h3
      · exact h3.1
      · exact absurd h3.1 h1.ne'
    rw [(same s hs h3).1, (same s hs h3).2]
    exact hJ.exit s (one s hs) h1
  · have h3 := he s h1
    rw [(same s hs h2).1, (same s hs h2).2]
    exact ⟨h3.up, h3.low⟩
  · have h3 := he s h1
    rw [(flip s hs h2).1, (flip s hs h2).2, hJ.refl, hJ.refl]
    exact ⟨h3.low, h3.up⟩
  · have h3 := (he (r+1) h1.symm).pi
    rw [hk, (hL.last (r+1) h1.symm).2, mul_zero, mul_zero, sub_zero]
    constructor
    · rw [show π + k * (2*π) - π*α = π - π*α + k * (2*π) by ring, circ_shift, h3]
    · rw [show π + k * (2*π) + π*α = -(π - π*α) + (k+1 : ℤ) * (2*π) by push_cast; ring, circ_shift, AddCircle.coe_neg,
        hJ.refl, h3]

/-! ### The margins without a hypothesis on the edges for y ≠ 0 -/

/-- **13b_precision.tex:91-188** for the potential of the measure (1.6), α rational or z ≠ 0, z ≤ 0: on a compact set without the
zero of the edge π, all ties r ≤ R and all |y| ≤ ε.  With g' = t_r + 2v_ra: B(x,y) ≥ ε; every edge strictly inside the segment
from -g' to g' is at least ε below both ends; every edge strictly between t' and g' is at least ε below t'. -/
theorem margin_pot (hL : IsLen α Λ) (b : ℝ) {z : ℝ} (z0 : z ≤ 0) (h : Λ ≠ ⊤ ∨ z ≠ 0) {K : Set ℝ} (hK : IsCompact K)
    (h0 : (0:ℝ) ∉ K) {R : ℕ} (hR : ((R+1:ℕ):ℕ∞) ≤ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ≤ R, ∀ g : ℝ, g = tU α r + 2 * (row α r).v * (π*α) → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
      ε ≤ edgeB α (VC (cylE α b z)) r x y ∧ (∀ k : ℕ, 0 < k → k < (row α r).u + 2 * (row α r).v →
        ε ≤ min (edgePl α (VC (cylE α b z)) (g + y) x) (edgePl α (VC (cylE α b z)) (-g + y) x) -
          edgePl α (VC (cylE α b z)) (-g + 2 * k * (π*α) + y) x) ∧ ∀ k : ℕ, 1 ≤ r → 0 < k → k < (row α r).v →
        ε ≤ edgePl α (VC (cylE α b z)) (tU α r + y) x - edgePl α (VC (cylE α b z)) (tU α r + 2 * k * (π*α) + y) x := by
  have hμ : (cylE α b z).map reflCyl = cylE α b z := by rw [cylE_eq hL b z]; exact cylT_refl _ _ _ _
  have _ : IsFiniteMeasure (cylE α b z) := by rw [cylE_eq hL b z]; exact cylT_fin hL (eqComp hL b z)
  obtain ⟨hr, hp⟩ := string_potential hL b z
  exact margin_easyPlane hL b z h hK h0 (fun x₀ hx => offArc_DV hL b z0 hμ hr (dV_pot (hp h).1) (fun _ _ => mem_univ _)
    (fun _ _ _ => mem_univ _) fun e => h0 (e ▸ hx)) hR

/-- **The same for an irrational angle and every z ≤ 0**, also z = 0, for the continuous versions `edgeDiff` of the differences
𝓛_{θ+2ka} - 𝓛_θ.  The edges of these segments avoid the height π (13b_precision.tex:101-102). -/
theorem margin_diff (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) (b : ℝ) {z : ℝ} (z0 : z ≤ 0) {K : Set ℝ} (hK : IsCompact K)
    (hK0 : (0:ℝ) ∉ K) (R : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ≤ R, ∀ g : ℝ, g = tU α r + 2 * (row α r).v * (π*α) → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
      ε ≤ diffB α (edgeDiff α (rhoE ⊤ α b z)) r x y ∧ (∀ k : ℕ, 0 < k → k < (row α r).u + 2 * (row α r).v →
        ε ≤ min 0 (edgeDiff α (rhoE ⊤ α b z) (-g + y) ((row α r).u + 2 * (row α r).v) x) -
          edgeDiff α (rhoE ⊤ α b z) (-g + y) k x) ∧ ∀ k : ℕ, 1 ≤ r → 0 < k → k < (row α r).v →
        ε ≤ -edgeDiff α (rhoE ⊤ α b z) (tU α r + y) k x := by
  have hL : IsLen α ⊤ := inf_of_irrational h0 h1 hi
  have hμ : (cylT α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map reflCyl = cylT α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z) := cylT_refl _ _ _ _
  have _ := cylT_fin hL (eqComp hL b z)
  have hr := (string_potential hL b z).1
  rw [cylE_eq hL b z] at hr
  exact margin_irrational h0 h1 hi b z hK hK0 (fun x₀ hx => offArc_DV hL b z0 hμ hr (dV_irr hL b z)
    (fun _ h => offG_mem hL h) (fun _ h2 h => tU_mem hL h2 h) fun e => hK0 (e ▸ hx)) R

/-! ### The chains -/
section Weak
open Bridge.Steps

theorem weak_mono {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} [∀ L, IsProbabilityMeasure (P L)]
    {M : ∀ L, Ω L → Measure Cyl} [∀ L ω, IsFiniteMeasure (M L ω)] {S S' : Measure Cyl → Prop} (h : WeakLimits P M S)
    (hS : ∀ (μ : Measure Cyl) [IsFiniteMeasure μ], S μ → S' μ) : WeakLimits P M S' := fun φ hφ => by
  obtain ⟨ψ, hψ, h1⟩ := h φ hφ
  exact ⟨ψ, hψ, h1.mono fun ω h2 χ μ _ hχ hμ => hS μ (h2 χ μ hχ hμ)⟩
end Weak

section Chain
open Bridge Bridge.Steps
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed Prescribed)
open Gibbs.Bond (pressure)
open scoped LogQuad

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]
  {ζ : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}

section Irr
variable (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
  (hζ : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (ζ L i) w)
  (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
include hF hζ h0 h1 hi hm hν hν' hn hz

/-- The densities at all ties for the chains at an irrational angle. -/
theorem masses_chain_irrational :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ ζ L i)) fun μ =>
      ∀ r : ℕ, TieMasses α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z) (mC μ) r := by
  have hL := inf_of_irrational h0 h1 hi
  refine weak_mono (linejumps_plane hF hζ h0 h1 hm hν hn hz (by linarith)) fun μ _ hμ r => ?_
  rw [(len_eq_top_iff h0 h1).2 hi] at hμ
  exact tieMasses hL hμ (fun J hJ => absurd hJ (ENat.top_ne_natCast J)) le_top

/-- **The uniform margin at the ties for the chains at an irrational angle, z ≠ 0.** -/
theorem margin_chain_irrational (hz0 : z ≠ 0) {K : Set ℝ} (hK : IsCompact K) (hK0 : (0:ℝ) ∉ K) (R : ℕ) : ∃ ε : ℝ, 0 < ε ∧
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ ζ L i)) fun μ =>
      ∀ r ≤ R, ∀ g' : ℝ, g' = tU α r + 2 * (row α r).v * (π*α) → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
        ε ≤ edgeB α (VC μ) r x y ∧ (∀ k : ℕ, 0 < k → k < (row α r).u + 2 * (row α r).v →
          ε ≤ min (edgePl α (VC μ) (g' + y) x) (edgePl α (VC μ) (-g' + y) x) - edgePl α (VC μ) (-g' + 2 * k * (π*α) + y) x) ∧
        ∀ k : ℕ, 1 ≤ r → 0 < k → k < (row α r).v →
          ε ≤ edgePl α (VC μ) (tU α r + y) x - edgePl α (VC μ) (tU α r + 2 * k * (π*α) + y) x := by
  have hL := inf_of_irrational h0 h1 hi
  obtain ⟨ε, hε, h⟩ := margin_pot hL b (Rows.field_nonpos hν hν' hz) (Or.inr hz0) hK hK0 (R := R) le_top
  refine ⟨ε, hε, weak_mono (strings_lap_irrational hF hζ h0 h1 hm hν hn hz hν' hi) fun μ _ hμ => ?_⟩
  have e : μ = cylE α b z := hμ.2.trans (cylE_eq hL b z).symm
  rw [e]; exact h

/-- **The uniform margin at the ties for the chains at an irrational angle, every z ≤ 0**, also z = 0, where the
continuity of V itself is not proved; only differences of 𝓛 are used (13b_precision.tex:95-98).  First part: at every height θ
and for almost every x, `edgeDiff` is the difference 𝓛_{θ+2ka} - 𝓛_θ of the limit μ. -/
theorem margin_chain_zero {K : Set ℝ} (hK : IsCompact K) (hK0 : (0:ℝ) ∉ K) (R : ℕ) : ∃ ε : ℝ, 0 < ε ∧
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ ζ L i)) fun μ =>
      (∀ θ : ℝ, ∀ᵐ x : ℝ, ∀ k : ℕ, edgeDiff α (rhoE ⊤ α b z) θ k x =
        edgePl α (VC μ) (θ + 2 * k * (π*α)) x - edgePl α (VC μ) θ x) ∧
      ∀ r ≤ R, ∀ g' : ℝ, g' = tU α r + 2 * (row α r).v * (π*α) → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
        ε ≤ diffB α (edgeDiff α (rhoE ⊤ α b z)) r x y ∧ (∀ k : ℕ, 0 < k → k < (row α r).u + 2 * (row α r).v →
          ε ≤ min 0 (edgeDiff α (rhoE ⊤ α b z) (-g' + y) ((row α r).u + 2 * (row α r).v) x) -
            edgeDiff α (rhoE ⊤ α b z) (-g' + y) k x) ∧
        ∀ k : ℕ, 1 ≤ r → 0 < k → k < (row α r).v → ε ≤ -edgeDiff α (rhoE ⊤ α b z) (tU α r + y) k x := by
  have hL := inf_of_irrational h0 h1 hi
  obtain ⟨ε, hε, h⟩ := margin_diff h0 h1 hi b (Rows.field_nonpos hν hν' hz) hK hK0 R
  refine ⟨ε, hε, weak_mono (strings_lap_irrational hF hζ h0 h1 hm hν hn hz hν' hi) fun μ _ hμ => ⟨?_, h⟩⟩
  have e : μ = cylE α b z := hμ.2.trans (cylE_eq hL b z).symm
  rw [e]; exact edgeDiff_ae hL b z
end Irr

section Rational
variable {p s : ℕ} (hps : p.Coprime s) (hα : α = p / s) (h0 : 0 < α) (h1 : α ≤ 1/2) (hJ : Complete α J)
  (hF : ∀ L, Prescribed per L (m L) p s (π*α) a g (V L) (f L) (q L))
  (hζ : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (ζ L i) w)
  (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
  (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
include hps hα h0 h1 hJ hF hζ hm hν hν' hn hz

/-- The densities at all ties for the chains at a rational angle. -/
theorem masses_chain_rational :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ ζ L i)) fun μ =>
      ∀ r < J, TieMasses α J (rhoE J α b z) (tauE J α b z) (mC μ) r :=
  weak_mono (lineends_plane hps hα h0 h1 hJ hF hζ hm hν hν' hn hz) fun μ _ hμ r hr =>
    tieMasses hJ.isLen hμ.1 (fun J' hJ' => by obtain rfl := Nat.cast_injective hJ'; exact hμ.2) (Nat.cast_le.2 hr)

/-- **The uniform margin at the ties for the chains at a rational angle**, every z ≤ 0.  r = J-1 is the last tie, whose segment is
the full period D_J with both ends at the edge π.  The two arcs of the last pair U_J, V_J, with the end edges ±t_J, are the
segments from -g' to g' of the rows q < J with a run from q+1 to J. -/
theorem margin_chain_rational {K : Set ℝ} (hK : IsCompact K) (hK0 : (0:ℝ) ∉ K) : ∃ ε : ℝ, 0 < ε ∧
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ ζ L i)) fun μ =>
      ∀ r < J, ∀ g' : ℝ, g' = tU α r + 2 * (row α r).v * (π*α) → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
        ε ≤ edgeB α (VC μ) r x y ∧ (∀ k : ℕ, 0 < k → k < (row α r).u + 2 * (row α r).v →
          ε ≤ min (edgePl α (VC μ) (g' + y) x) (edgePl α (VC μ) (-g' + y) x) - edgePl α (VC μ) (-g' + 2 * k * (π*α) + y) x) ∧
        ∀ k : ℕ, 1 ≤ r → 0 < k → k < (row α r).v →
          ε ≤ edgePl α (VC μ) (tU α r + y) x - edgePl α (VC μ) (tU α r + 2 * k * (π*α) + y) x := by
  have h2 := hJ.one_le
  obtain ⟨ε, hε, h⟩ := margin_pot hJ.isLen b (Rows.field_nonpos hν hν' hz) (Or.inl (ENat.natCast_ne_top J)) hK hK0 (R := J-1)
    (Nat.cast_le.2 (by omega))
  refine ⟨ε, hε, weak_mono (strings_lap_rational hps hα h0 h1 hJ hF hζ hm hν hν' hn hz) fun μ _ hμ r hr => ?_⟩
  have e : μ = cylE α b z := hμ.2.trans (cylE_eq hJ.isLen b z).symm
  rw [e]; exact h r (by omega)
end Rational
end Chain

end XXZ.AnnalsGibbs.TBA.Original

#print axioms XXZ.AnnalsGibbs.TBA.Original.tieMasses
#print axioms XXZ.AnnalsGibbs.TBA.Original.margin_pot
#print axioms XXZ.AnnalsGibbs.TBA.Original.margin_diff
#print axioms XXZ.AnnalsGibbs.TBA.Original.masses_chain_irrational
#print axioms XXZ.AnnalsGibbs.TBA.Original.margin_chain_irrational
#print axioms XXZ.AnnalsGibbs.TBA.Original.margin_chain_zero
#print axioms XXZ.AnnalsGibbs.TBA.Original.masses_chain_rational
#print axioms XXZ.AnnalsGibbs.TBA.Original.margin_chain_rational
