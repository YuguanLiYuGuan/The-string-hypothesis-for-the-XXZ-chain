import AnnalsGibbs.ClaudeTBAAng
import AnnalsGibbs.ClaudeTBAJumpS
import AnnalsGibbs.ClaudeTBAInvI
import AnnalsGibbs.ClaudeTBAEnergy

/-!
The relations (5.3) for the rows of a table of length Λ ≤ ∞ determine V(θ-a,·) - V(θ+a,·) for almost every phase θ.
By induction on the rows the relations at the lengths u_r, v_r and D_r = u_r + v_r combine, for every offset
s ∈ (πA_r, π(A_r+c_r)) from the phase π, to a formula for V(π+s-a,x) - V(π+s+a,x).  For an infinite table these intervals
cover (0,π) up to a countable set.  If (T,ρ) solves the density equation, the transform in x is
(π/q) (sinh(q(π-s)) X_{D_1} + 2 Σ_{πA_j > s} σ_j ρ̂_j sinh(q(s-πA_j))).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth

variable {α : ℝ} {Λ : ℕ∞} {H T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {μ : Measure Cyl} {I : ℕ → ℝ → ℝ → ℝ}

/-- V at the phase π + s. -/
def VP (μ : Measure Cyl) (s x : ℝ) : ℝ := VC μ ((π + s : ℝ) : Circ) x

theorem VP_per (μ : Measure Cyl) {s s' : ℝ} (m : ℤ) (h : s' = s + m * (2*π)) (x : ℝ) : VP μ s' x = VP μ s x := by
  unfold VP
  congr 1
  rw [← sub_eq_zero, ← AddCircle.coe_sub]
  exact (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨m, by rw [zsmul_eq_mul, h]; ring⟩

/-- The transforms of the holes H_j, with H_0 = δ_0. -/
def hh (H : ℕ → ℝ → ℝ) (k : ℝ) (j : ℕ) : ℂ := if j = 0 then 1 else Plane.ft (H j) k

theorem hh_of (H : ℕ → ℝ → ℝ) (k : ℝ) {j : ℕ} (h : 1 ≤ j) : hh H k j = Plane.ft (H j) k := ite_eq_right (by omega)

/-- X_{u_r}, X_{v_r} and X_{D_r} as functions of the frequency. -/
def XUh (α : ℝ) (H : ℕ → ℝ → ℝ) (r : ℕ) (κ : ℝ) : ℂ := XU α κ (hh H κ) r
def XVh (α : ℝ) (H : ℕ → ℝ → ℝ) (r : ℕ) (κ : ℝ) : ℂ := XV α κ (hh H κ) r
def XDh (α : ℝ) (H : ℕ → ℝ → ℝ) (r : ℕ) (κ : ℝ) : ℂ := XD α κ (hh H κ) r

/-- The phase φ_D of the length D_j = u_j + v_j: φ_D + D a = π(1 - σ_j d_j). -/
def phD (α : ℝ) (j : ℕ) : ℝ := π * (1 - (row α j).σ * (row α j).d) - ((row α j).u + (row α j).v) * (π * α)

theorem phD_int (α : ℝ) (j : ℕ) : ∃ m : ℤ, phD α j = m * π := by
  obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := phase_int α j
  refine ⟨1 - m - k, ?_⟩
  unfold phD Step.d
  push_cast
  rw [← hm, ← hk]; ring

/-- (5.3) for the lengths D_j = u_j + v_j of all rows: V(2u_j-η) - V(2u_i+η) = I_D(x,y) for almost every (x,y) with
|y| < πc_j.  The midpoint is x + i(φ_D + y), and the two points lie at the heights ±(D-1)a from it. -/
def Diff (Λ : ℕ∞) (α : ℝ) (I : ℕ → ℝ → ℝ → ℝ) (μ : Measure Cyl) : Prop :=
  ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α j).c →
    VC μ ((phD α j + p.2 + ((row α j).u + (row α j).v - 1) * (π*α) : ℝ) : Circ) p.1 -
      VC μ ((phD α j + p.2 - ((row α j).u + (row α j).v - 1) * (π*α) : ℝ) : Circ) p.1 = I j p.1 p.2

/-- The functions I_{D_j} of (4.28): zero at y = 0 with ∂_y I_{D_j}(x,y) = π C_{y/π} X_{D_j}(x) for |y| < πc_j. -/
structure Prim (Λ : ℕ∞) (α : ℝ) (H : ℕ → ℝ → ℝ) (I : ℕ → ℝ → ℝ → ℝ) : Prop where
  zero : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ x, I j x 0 = 0
  deriv : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ x y : ℝ, |y| < π * (row α j).c →
    HasDerivAt (I j x) (π * (mulC (XDh α H j) y x).re) y

/-- The hole densities are continuous, bounded and integrable with integrable transforms. -/
structure Reg (Λ : ℕ∞) (H : ℕ → ℝ → ℝ) : Prop where
  ci : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → CI (H j)
  ft : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → Integrable (Plane.ft (H j))

theorem Reg.upto (hr : Reg Λ H) {j : ℕ} (h : (j:ℕ∞) ≤ Λ) : ∀ i : ℕ, 1 ≤ i → i ≤ j → CI (H i) :=
  fun i h1 h2 => hr.ci i h1 (le_trans (by exact_mod_cast h2) h)

theorem XD_congr_le (α k : ℝ) {F G : ℕ → ℂ} {j : ℕ} (h : ∀ i, 1 ≤ i → i ≤ j → F i = G i) (hj : 1 ≤ j) :
    XD α k F j = XD α k G j := by
  have hR : Rb α k F j = Rb α k G j := by
    unfold Rb
    refine congrArg _ (Finset.sum_congr rfl fun i hij => ?_)
    by_cases hi : 1 ≤ i ∧ (row α i).sw
    · rw [ite_eq_left hi, ite_eq_left hi, h i hi.1 (Finset.mem_range.1 hij).le]
    · rw [ite_eq_right hi, ite_eq_right hi]
  unfold XD fD
  rw [h j hj le_rfl, hR]

theorem XD_congr (α k : ℝ) {F G : ℕ → ℂ} (h : ∀ i, 1 ≤ i → F i = G i) {j : ℕ} (hj : 1 ≤ j) :
    XD α k F j = XD α k G j := XD_congr_le α k (fun i hi _ => h i hi) hj

theorem XDh_eq (hL : IsLen α Λ) (hr : Reg Λ H) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ) :
    XDh α H j = ft (XDf α H j) := by
  funext κ
  rw [(ft_XDf hL h1 h2 (hr.upto h2) κ).2]
  exact XD_congr α κ (fun i hi => hh_of _ _ hi) h1

/-- The relation (5.3) at the length D_r in terms of the offset from the phase π. -/
structure DRow (α : ℝ) (H : ℕ → ℝ → ℝ) (μ : Measure Cyl) (r : ℕ) : Prop where
  dD : Decay (π * (row α r).c) (XDh α H r)
  cD : Continuous (XDh α H r)
  eD : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c →
    ((VP μ (p.2 - (row α r).σ * π * (row α r).d - π*α) p.1 - VP μ (p.2 + (row α r).σ * π * (row α r).d + π*α) p.1 : ℝ) : ℂ) =
      mulS (XDh α H r) p.2 p.1

theorem dRow (hL : IsLen α Λ) (hr : Reg Λ H) (hI : Prim Λ α H I) (h : Diff Λ α I μ) {j : ℕ} (h1 : 1 ≤ j)
    (hj : (j:ℕ∞) ≤ Λ) : DRow α H μ j := by
  have e := XDh_eq hL hr h1 hj
  have hX := (ft_XDf hL h1 hj (hr.upto hj) 0).1
  have hd : Decay (π * (row α j).c) (XDh α H j) := by
    rw [e]; exact XD_decay hL h1 hj (hr.upto hj) (hr.ft j h1 hj)
  refine ⟨hd, by rw [e]; exact ft_cont hX.int, ?_⟩
  filter_upwards [h j h1 hj] with p hp hy
  have h2 := prim_eq hd (by rw [e]; exact ft_symm _) (hI.zero j h1 hj p.1) (fun y hy => hI.deriv j h1 hj p.1 y hy) hy
  rw [← h2, ← hp hy]
  congr 2
  · unfold VP
    congr 2
    unfold phD; ring
  · obtain ⟨m, hm⟩ := phD_int α j
    symm
    have := VP_per μ (s := p.2 + (row α j).σ * π * (row α j).d + π*α)
      (s' := phD α j + p.2 - ((row α j).u + (row α j).v - 1) * (π*α) - π) (m - 1) (by
        have h3 : phD α j - ((row α j).u + (row α j).v) * (π * α) = 2 * (m * π) - π * (1 - (row α j).σ * (row α j).d) := by
          rw [← hm]; unfold phD; ring
        push_cast
        linear_combination h3) p.1
    rw [← this]
    unfold VP
    congr 2
    ring

/-- The relations at the lengths u_r and v_r. -/
structure URow (α : ℝ) (H : ℕ → ℝ → ℝ) (μ : Measure Cyl) (r : ℕ) : Prop where
  dU : Decay (π * (row α r).c) (XUh α H r)
  dV : Decay (π * (row α r).A) (XVh α H r)
  cU : Continuous (XUh α H r)
  cV : Continuous (XVh α H r)
  eU : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c →
    ((VP μ (p.2 - (row α r).σ * π * (row α r).A - π*α) p.1 - VP μ (p.2 + (row α r).σ * π * (row α r).A + π*α) p.1 : ℝ) : ℂ) =
      mulS (XUh α H r) p.2 p.1
  eV : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).A →
    ((VP μ (p.2 + (row α r).σ * π * (row α r).c - π*α) p.1 - VP μ (p.2 - (row α r).σ * π * (row α r).c + π*α) p.1 : ℝ) : ℂ) =
      mulS (XVh α H r) p.2 p.1

theorem mulS_null (y x : ℝ) : mulS (fun _ => 0) y x = 0 := by
  unfold mulS
  simp only [mul_zero, zero_mul, integral_zero]

theorem uRow (hL : IsLen α Λ) (hD : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ r) :
    ∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ Λ → URow α H μ (r+1)
  | 0 => fun _ => by
    have e1 : XUh α H 1 = fun _ => 0 := funext fun κ => (X_one κ _).1
    have e2 : XVh α H 1 = fun _ => 0 := funext fun κ => (X_one κ _).2
    refine ⟨by rw [zero_add, e1]; exact Decay.zero _, by rw [zero_add, e2]; exact Decay.zero _,
      by rw [zero_add, e1]; exact continuous_const, by rw [zero_add, e2]; exact continuous_const,
      Eventually.of_forall fun p _ => ?_, Eventually.of_forall fun p _ => ?_⟩
    · rw [zero_add, e1, mulS_null]
      change ((VP μ (p.2 - 1 * π * (1 - α) - π*α) p.1 - VP μ (p.2 + 1 * π * (1 - α) + π*α) p.1 : ℝ) : ℂ) = 0
      rw [VP_per μ (s := p.2 - 1 * π * (1 - α) - π*α) (s' := p.2 + 1 * π * (1 - α) + π*α) 1 (by push_cast; ring), sub_self,
        Complex.ofReal_zero]
    · rw [zero_add, e2, mulS_null]
      change ((VP μ (p.2 + 1 * π * α - π*α) p.1 - VP μ (p.2 - 1 * π * α + π*α) p.1 : ℝ) : ℂ) = 0
      rw [show p.2 + 1 * π * α - π*α = p.2 - 1 * π * α + π*α by ring, sub_self, Complex.ofReal_zero]
  | r+1 => fun h2 => by
    have h3 : ((r+1:ℕ):ℕ∞) ≤ Λ := le_trans (by exact_mod_cast Nat.le_succ (r+1)) h2
    have ih := uRow hL hD r h3
    have hd := hD (r+1) (by omega) h3
    have hπ := Real.pi_pos
    have hc := hL.c_pos (show 1 ≤ r+1 by omega) h3
    have hA : (row α (r+1)).A = (row α (r+1)).c + (row α (r+1)).d := by unfold Step.d; ring
    have hdp : 0 < (row α (r+1)).d :=
      (hL.adm (show 1 ≤ r+2 by omega) h2).d_pos (r+1) (by omega) (by omega)
    have e : row α (r+1+1) = (row α (r+1)).next := rfl
    by_cases hs : (row α (r+1)).d < (row α (r+1)).c
    · have hX : ∀ κ, XUh α H (r+1+1) κ = XVh α H (r+1) κ ∧ XVh α H (r+1+1) κ = XDh α H (r+1) κ := fun κ => by
        have h1 := X_next (α := α) κ (hh H κ) (show 1 ≤ r+1 by omega)
        rw [ite_eq_left hs] at h1
        exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
      have e1 : XUh α H (r+1+1) = XVh α H (r+1) := funext fun κ => (hX κ).1
      have e2 : XVh α H (r+1+1) = XDh α H (r+1) := funext fun κ => (hX κ).2
      constructor
      · rw [e1, e, Step.next_sw _ hs]
        exact ih.dV.mono (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hπ.le)
      · rw [e2, e, Step.next_sw _ hs]; exact hd.dD
      · rw [e1]; exact ih.cV
      · rw [e2]; exact hd.cD
      · rw [e1, e, Step.next_sw _ hs]
        filter_upwards [ih.eV] with p hp hy
        rw [← hp (hy.trans (mul_lt_mul_of_pos_left (by linarith) hπ))]
        congr 4 <;> ring
      · rw [e2, e, Step.next_sw _ hs]
        filter_upwards [hd.eD] with p hp hy
        rw [← hp hy]
        congr 4 <;> ring
    · have hX : ∀ κ, XUh α H (r+1+1) κ = XDh α H (r+1) κ ∧ XVh α H (r+1+1) κ = XVh α H (r+1) κ := fun κ => by
        have h1 := X_next (α := α) κ (hh H κ) (show 1 ≤ r+1 by omega)
        rw [ite_eq_right hs] at h1
        exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
      have e1 : XUh α H (r+1+1) = XDh α H (r+1) := funext fun κ => (hX κ).1
      have e2 : XVh α H (r+1+1) = XVh α H (r+1) := funext fun κ => (hX κ).2
      constructor
      · rw [e1, e, Step.next_not _ hs]; exact hd.dD
      · rw [e2, e, Step.next_not _ hs]
        exact ih.dV.mono (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hπ.le)
      · rw [e1]; exact hd.cD
      · rw [e2]; exact ih.cV
      · rw [e1, e, Step.next_not _ hs]; exact hd.eD
      · rw [e2, e, Step.next_not _ hs]
        filter_upwards [ih.eV] with p hp hy
        exact hp (hy.trans (mul_lt_mul_of_pos_left (by linarith) hπ))

theorem ae_shift2 {P : ℝ × ℝ → Prop} (c : ℝ) (h : ∀ᵐ p, P p) : ∀ᵐ p : ℝ × ℝ, P (p.1, p.2 - c) := by
  rw [Measure.volume_eq_prod] at h ⊢
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_sub_right (volume : Measure ℝ) c)).quasiMeasurePreserving.ae h

/-- The difference of the potential at the offset s ∈ (πA_r, π(A_r+c_r)). -/
theorem off_eq (hL : IsLen α Λ) (hD : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ r) :
    ∀ᵐ p : ℝ × ℝ, ∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ Λ → π * (row α (r+1)).A < p.2 → p.2 < π * ((row α (r+1)).A + (row α (r+1)).c) →
      ((VP μ (p.2 - π*α) p.1 - VP μ (p.2 + π*α) p.1 : ℝ) : ℂ) =
        mulS (XUh α H (r+1)) (p.2 - π * (row α (r+1)).A) p.1 + mulS (XVh α H (r+1)) (p.2 - π * (row α (r+1)).c) p.1 -
          mulS (XDh α H (r+1)) (p.2 - π * ((row α (r+1)).A + (row α (r+1)).c)) p.1 := by
  rw [ae_all_iff]
  intro r
  by_cases hΛ : ((r+1:ℕ):ℕ∞) ≤ Λ
  swap
  · exact Eventually.of_forall fun p h => absurd h hΛ
  have hU := uRow hL hD r hΛ
  have hd := hD (r+1) (by omega) hΛ
  have hπ := Real.pi_pos
  have hc := mul_pos hπ (hL.c_pos (show 1 ≤ r+1 by omega) hΛ)
  have hcA := mul_le_mul_of_nonneg_left ((hL.adm (show 1 ≤ r+1 by omega) hΛ).inv (r+1) le_rfl).c_le hπ.le
  filter_upwards [ae_shift2 (π * (row α (r+1)).A) hU.eU, ae_shift2 (π * (row α (r+1)).c) hU.eV,
    ae_shift2 (π * ((row α (r+1)).A + (row α (r+1)).c)) hd.eD] with p h1 h2 h3 _ h4 h5
  rw [mul_add] at h5
  have h1' := h1 (by rw [abs_lt]; constructor <;> linarith)
  have h2' := h2 (by rw [abs_lt]; constructor <;> linarith)
  have h3' := h3 (by rw [abs_lt, mul_add]; constructor <;> linarith)
  rw [← h1', ← h2', ← h3', ← Complex.ofReal_add, ← Complex.ofReal_sub]
  congr 1
  rcases sg_cases α (r+1) with hσ | hσ <;> rw [hσ]
  · rw [show p.2 - π * (row α (r+1)).A + 1 * π * (row α (r+1)).A + π*α = p.2 + π*α by ring,
      show p.2 - π * (row α (r+1)).c + 1 * π * (row α (r+1)).c - π*α = p.2 - π*α by ring,
      show p.2 - π * ((row α (r+1)).A + (row α (r+1)).c) - 1 * π * (row α (r+1)).d - π*α =
        p.2 - π * (row α (r+1)).A - 1 * π * (row α (r+1)).A - π*α by unfold Step.d; ring,
      show p.2 - π * ((row α (r+1)).A + (row α (r+1)).c) + 1 * π * (row α (r+1)).d + π*α =
        p.2 - π * (row α (r+1)).c - 1 * π * (row α (r+1)).c + π*α by unfold Step.d; ring]
    ring
  · rw [show p.2 - π * (row α (r+1)).A - (-1) * π * (row α (r+1)).A - π*α = p.2 - π*α by ring,
      show p.2 - π * (row α (r+1)).c - (-1) * π * (row α (r+1)).c + π*α = p.2 + π*α by ring,
      show p.2 - π * ((row α (r+1)).A + (row α (r+1)).c) - (-1) * π * (row α (r+1)).d - π*α =
        p.2 - π * (row α (r+1)).c + (-1) * π * (row α (r+1)).c - π*α by unfold Step.d; ring,
      show p.2 - π * ((row α (r+1)).A + (row α (r+1)).c) + (-1) * π * (row α (r+1)).d + π*α =
        p.2 - π * (row α (r+1)).A + (-1) * π * (row α (r+1)).A + π*α by unfold Step.d; ring]
    ring

/-- The remainders A_r of an infinite table tend to zero. -/
theorem exists_A_lt (hL : IsLen α ⊤) {ε : ℝ} (hε : 0 < ε) : ∃ r : ℕ, (row α (r+1)).A < ε := by
  have h0 := hL.pos
  have h := hL.le_half
  have hi : Inf α := fun j hj => (hL.adm (show 1 ≤ j+1 by omega) le_top).d_pos j hj (by omega)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  obtain ⟨i, h1, h2⟩ := hi.exists_sw h0 h (n+1)
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
  refine ⟨r, ?_⟩
  have hI := (hL.adm (show 1 ≤ r+1 by omega) le_top).inv (r+1) le_rfl
  have h3 := hI.det
  have h4 : ((r+1+1 : ℕ) : ℝ) ≤ (row α (r+1)).u + (row α (r+1)).v := by exact_mod_cast D_ge h (r+1)
  have h5 := hI.c_pos
  have h6 := hI.c_le
  have h7 : (0:ℝ) ≤ (row α (r+1)).v := Nat.cast_nonneg _
  have h8 : ((r+1+1 : ℕ) : ℝ) * (row α (r+1)).c ≤ 1 := by
    calc ((r+1+1 : ℕ) : ℝ) * (row α (r+1)).c ≤ ((row α (r+1)).u + (row α (r+1)).v) * (row α (r+1)).c :=
          mul_le_mul_of_nonneg_right h4 h5.le
      _ ≤ (row α (r+1)).u * (row α (r+1)).c + (row α (r+1)).v * (row α (r+1)).A := by nlinarith
      _ = 1 := h3
  have h9 : (row α (r+1)).A < 2 * (row α (r+1)).c := by
    have := h2.2
    unfold Step.d at this
    linarith
  have h10 : (n:ℝ) ≤ ((r+1+1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ r+1+1 by omega)
  have h11 : 2 < n * ε := by rwa [div_lt_iff₀ hε] at hn
  by_contra h12
  rw [not_lt] at h12
  have h13 : ε / 2 < (row α (r+1)).c := by linarith
  have h14 : (n:ℝ) * (ε/2) < 1 := by
    have hn0 : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
    calc (n:ℝ) * (ε/2) < n * (row α (r+1)).c := mul_lt_mul_of_pos_left h13 hn0
      _ ≤ ((r+1+1 : ℕ) : ℝ) * (row α (r+1)).c := mul_le_mul_of_nonneg_right h10 h5.le
      _ ≤ 1 := h8
  linarith

/-- Every offset in (0,π) other than the πA_r lies in one of the intervals (πA_r, π(A_r+c_r)). -/
theorem exists_row (hL : IsLen α ⊤) {s : ℝ} (h0 : 0 < s) (h1 : s < π) (hs : ∀ r : ℕ, s ≠ π * (row α (r+1)).A) :
    ∃ r : ℕ, π * (row α (r+1)).A < s ∧ s < π * ((row α (r+1)).A + (row α (r+1)).c) := by
  classical
  have hπ := Real.pi_pos
  have h2 : ∃ r : ℕ, π * (row α (r+1)).A < s := by
    obtain ⟨r, hr⟩ := exists_A_lt hL (show 0 < s / π by positivity)
    exact ⟨r, by rw [lt_div_iff₀ hπ] at hr; linarith⟩
  refine ⟨Nat.find h2, Nat.find_spec h2, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find h2) with h3 | h3
  · rw [h3, zero_add]
    have e : (row α 1).A + (row α 1).c = 1 := by change 1 - α + α = 1; ring
    rw [e, mul_one]; exact h1
  · have h4 := Nat.find_min h2 (show Nat.find h2 - 1 < Nat.find h2 by omega)
    have e : Nat.find h2 - 1 + 1 = Nat.find h2 := by omega
    have h5 := hs (Nat.find h2 - 1)
    rw [e] at h4 h5
    rw [A_pred α h3]
    exact lt_of_le_of_ne (not_lt.1 h4) h5

/-- The transform of the difference of the potential at the offset s. -/
theorem off_ft (hL : IsLen α Λ) (hD : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ r) {s : ℝ} {r : ℕ}
    (hΛ : ((r+1:ℕ):ℕ∞) ≤ Λ) (h1 : π * (row α (r+1)).A < s) (h2 : s < π * ((row α (r+1)).A + (row α (r+1)).c)) {g : ℝ → ℝ} (hg : Integrable g)
    (h : ∀ᵐ x : ℝ, (g x : ℂ) = mulS (XUh α H (r+1)) (s - π * (row α (r+1)).A) x +
      mulS (XVh α H (r+1)) (s - π * (row α (r+1)).c) x -
        mulS (XDh α H (r+1)) (s - π * ((row α (r+1)).A + (row α (r+1)).c)) x) {q : ℝ} (hq : q ≠ 0) :
    ft g q = ((π / q : ℝ) : ℂ) * comb α (hh H q) q s (r+1) := by
  have hU := uRow hL hD r hΛ
  have hd := hD (r+1) (by omega) hΛ
  have hπ := Real.pi_pos
  have hc := mul_pos hπ (hL.c_pos (show 1 ≤ r+1 by omega) hΛ)
  have hcA := mul_le_mul_of_nonneg_left ((hL.adm (show 1 ≤ r+1 by omega) hΛ).inv (r+1) le_rfl).c_le hπ.le
  rw [mul_add] at h2
  have b1 : |s - π * (row α (r+1)).A| ≤ π * (row α (r+1)).c := by rw [abs_le]; constructor <;> linarith
  have b2 : |s - π * (row α (r+1)).c| ≤ π * (row α (r+1)).A := by rw [abs_le]; constructor <;> linarith
  have b3 : |s - π * ((row α (r+1)).A + (row α (r+1)).c)| ≤ π * (row α (r+1)).c := by
    rw [abs_le, mul_add]; constructor <;> linarith
  have i1 := mulS_int0 hU.dU b1
  have i2 := mulS_int0 hU.dV b2
  have i3 := mulS_int0 hd.dD b3
  have h3 := ft_of_inverse (G := fun κ => ((π * shc (s - π * (row α (r+1)).A) κ : ℝ) : ℂ) * XUh α H (r+1) κ +
    ((π * shc (s - π * (row α (r+1)).c) κ : ℝ) : ℂ) * XVh α H (r+1) κ -
      ((π * shc (s - π * ((row α (r+1)).A + (row α (r+1)).c)) κ : ℝ) : ℂ) * XDh α H (r+1) κ) hg ((i1.add i2).sub i3)
    (by
      filter_upwards [h] with x hx
      rw [hx]
      unfold mulS
      have o1 := osc_bdd i1 x
      have o2 := osc_bdd i2 x
      have o3 := osc_bdd i3 x
      have o4 := integral_sub (o1.add o2) o3
      have o5 := integral_add o1 o2
      rw [← mul_add, ← mul_sub, ← o5]
      refine congrArg _ (o4.symm.trans ?_)
      refine integral_congr_ae (Eventually.of_forall fun κ => ?_)
      simp only [Pi.add_apply]; ring) (q := q) (by
      have c1 : ∀ y : ℝ, ContinuousAt (fun κ : ℝ => ((π * shc y κ : ℝ) : ℂ)) q := fun y =>
        Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul (shc_cont hq y))
      exact (((c1 _).mul hU.cU.continuousAt).add ((c1 _).mul hU.cV.continuousAt)).sub ((c1 _).mul hd.cD.continuousAt))
  rw [h3]
  beta_reduce
  unfold comb shc XUh XVh XDh
  rw [ite_eq_right hq, ite_eq_right hq, ite_eq_right hq, mul_comm q, mul_comm q, mul_comm q]
  push_cast
  ring

#print axioms uRow
#print axioms off_eq
#print axioms exists_row
#print axioms off_ft
end XXZ.AnnalsGibbs.TBA.Ang
end
