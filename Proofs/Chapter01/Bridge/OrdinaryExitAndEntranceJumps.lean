import Bridge.StepsAngleRes
import AnnalsGibbs.ClaudeTBAGapC22
import AnnalsGibbs.ClaudeTBAGapC23

/-!
Section 5.5 for the finite chains with Δ = cos πα, 0 < α ≤ 1/2 (13_matching.tex:1-107).

μ is a weak limit of the root measures (rL)⁻¹ Σ_k δ_{w_k} on the cylinder ℂ/2πiℤ with its two ends, for the samples of
`StepsAngleSeg.lean`, V its potential (5.1), and μ_θ = `lineM (mC μ) θ` the restriction of μ to the height θ, a measure on the
line; a = πα.  The statements hold for all weak limits along almost every sequence of samples (`WeakLimits`); every sequence of
samples has weak limits (`exists_weak`).  The row r has the lengths u_r, v_r, D_r = u_r + v_r, the widths A_r ≥ c_r and the sign
σ_r.  The exit height of the strings of type r is t_r = π(1-σ_rA_r), the entrance height is -t_r.  The densities ρ_j are those of
the solution of (4.22) at (b,z).

* `first_edges`: the first closer edges.  `edgejump_plane`: (5.28).
* `jump_plane`: (5.29), its reflection, and no jump where the comparison does not change.
* `mass_plane`: Σ_j u_j ∫ρ_j = ν.
* Irrational α: `orbit_plane`, the differences Δ_θ = μ_θ - μ_θ^str on the orbits of the translation by 2a, and `strings_plane`,
  (1.6).  The bounds on the number of steps to the next closer edge and on the number of the exits outside a neighbourhood of π
  are `Ang.closer_bounded` and `Ang.exits_finite`, the points of an orbit are distinct by `Ang.orbit_inj`.
* α = p/s: `terminal_plane`, (5.30) with its reflection and μ_{π±a} = 0; `grid_plane`, the heights πn/s; `strings_plane_rational`,
  (1.6) with the two terminal species.  The two orbits of length s and the arcs on them are `Ang.orbit_period`,
  `Ang.orbits_disjoint`, `Ang.grid_cover`, `Ang.last_arcs`, `Ang.ordinary_edge`.

There is no premise on the chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang
open Axis (Cyl VC mC)
open Smooth (mulS)
open scoped LogQuad
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed Prescribed)
open Gibbs.Bond (pressure)

/-! ### The functions I_n for the lengths of the table -/

/-- The lengths D_j = u_j + v_j increase strictly, D_0 = 1. -/
theorem length_mono {α : ℝ} (h1 : α ≤ 1/2) : StrictMono fun j : ℕ => (row α j).u + (row α j).v :=
  strictMono_nat_of_lt_succ fun j => by
    have h2 := v_pos α j
    rw [row_succ h1]
    by_cases hs : (row α j).d < (row α j).c
    · rw [Step.next_sw _ hs]; change _ < (row α j).v + ((row α j).u + (row α j).v); omega
    · rw [Step.next_not _ hs]; change _ < (row α j).u + (row α j).v + (row α j).v; omega

/-- The functions I_n of (3.16) exist for n = D_j of all rows j, together with I_1 = 0 (04_inversion.tex:362-376). -/
theorem exists_lengths {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) : ∃ I : ℕ → ℝ → ℝ → ℝ, (∀ x y, I 1 x y = 0) ∧
    ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I ((row α j).u + (row α j).v)) := by
  have h2 := (length_mono h1).injective
  refine ⟨Function.extend (fun j : ℕ => (row α j).u + (row α j).v)
    (fun j => if j = 0 then fun _ _ => 0 else JD α (hE (len α) α b z) j) 0, fun x y => ?_, fun j h3 h4 => ?_⟩
  · have h3 := h2.extend_apply (fun j => if j = 0 then fun _ _ => (0:ℝ) else JD α (hE (len α) α b z) j) 0 0
    change Function.extend _ _ _ 1 = _ at h3
    rw [h3, ite_eq_left rfl]
  · rw [h2.extend_apply, ite_eq_right (by omega)]
    exact data_plane h0 h1 b z j h3 h4

/-- The functions I_n of (3.16) for the three lengths n = u_r, v_r, D_r of a row in terms of the transforms of X_n:
`mulS X y x` is the function which vanishes at y = 0 and has the derivative πC_{y/π}X(x) in y (`Smooth.mulS_deriv`). -/
theorem mulS_rows {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ} (hI1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I ((row α j).u + (row α j).v))) :
    (∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ len α → ∀ x y : ℝ, |y| < π * (row α r).c →
      (I ((row α r).u + (row α r).v) x y : ℂ) = mulS (XDh α (hE (len α) α b z) r) y x) ∧
    ∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ len α → ∀ x y : ℝ,
      (|y| < π * (row α (r+1)).c → (I (row α (r+1)).u x y : ℂ) = mulS (XUh α (hE (len α) α b z) (r+1)) y x) ∧
      (|y| < π * (row α (r+1)).A → (I (row α (r+1)).v x y : ℂ) = mulS (XVh α (hE (len α) α b z) (r+1)) y x) := by
  have hL := isLen_len h0 h1
  have hr := eq_reg hL b z
  have hP := eq_prim hL b z (I := fun j => I ((row α j).u + (row α j).v)) (fun j h2 h3 => (hI j h2 h3).harm)
    (fun j h2 h3 => (hI j h2 h3).zero) fun j h2 h3 => (hI j h2 h3).normal
  have hD : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ len α → ∀ x y : ℝ, |y| < π * (row α r).c →
      (I ((row α r).u + (row α r).v) x y : ℂ) = mulS (XDh α (hE (len α) α b z) r) y x := fun r h2 h3 x y hy => by
    have e := XDh_eq hL hr h2 h3
    have hd : Smooth.Decay (π * (row α r).c) (XDh α (hE (len α) α b z) r) := by
      rw [e]; exact Smooth.XD_decay hL h2 h3 (hr.upto h3) (hr.ft r h2 h3)
    exact Smooth.prim_eq hd (by rw [e]; exact Smooth.ft_symm _) (hP.zero r h2 h3 x) (fun y hy => hP.deriv r h2 h3 x y hy) hy
  refine ⟨hD, fun r => ?_⟩
  induction r with
  | zero =>
    intro _ x y
    have e1 : XUh α (hE (len α) α b z) 1 = fun _ => 0 := funext fun κ => (X_one κ _).1
    have e2 : XVh α (hE (len α) α b z) 1 = fun _ => 0 := funext fun κ => (X_one κ _).2
    rw [zero_add, e1, e2, mulS_null]
    exact ⟨fun _ => by change ((I 1 x y : ℝ) : ℂ) = 0; rw [hI1, Complex.ofReal_zero],
      fun _ => by change ((I 1 x y : ℝ) : ℂ) = 0; rw [hI1, Complex.ofReal_zero]⟩
  | succ r ih =>
    intro h2 x y
    have h3 : ((r+1:ℕ):ℕ∞) ≤ len α := le_trans (by exact_mod_cast Nat.le_succ (r+1)) h2
    obtain ⟨-, ih2⟩ := ih h3 x y
    have h4 := hD (r+1) (by omega) h3 x y
    have hπ := Real.pi_pos
    have hc := hL.c_pos (show 1 ≤ r+1 by omega) h3
    have hA : (row α (r+1)).d ≤ (row α (r+1)).A := by unfold Step.d; linarith
    rw [row_succ h1 (r+1)]
    by_cases hs : (row α (r+1)).d < (row α (r+1)).c
    · have hX : ∀ κ, XUh α (hE (len α) α b z) (r+1+1) κ = XVh α (hE (len α) α b z) (r+1) κ ∧
          XVh α (hE (len α) α b z) (r+1+1) κ = XDh α (hE (len α) α b z) (r+1) κ := fun κ => by
        have h5 := X_next (α := α) κ (hh (hE (len α) α b z) κ) (show 1 ≤ r+1 by omega)
        rw [ite_eq_left hs] at h5
        exact ⟨congrArg Prod.fst h5, congrArg Prod.snd h5⟩
      rw [funext fun κ => (hX κ).1, funext fun κ => (hX κ).2, Step.next_sw _ hs]
      exact ⟨fun hy => ih2 (hy.trans_le (mul_le_mul_of_nonneg_left hA hπ.le)), h4⟩
    · have hX : ∀ κ, XUh α (hE (len α) α b z) (r+1+1) κ = XDh α (hE (len α) α b z) (r+1) κ ∧
          XVh α (hE (len α) α b z) (r+1+1) κ = XVh α (hE (len α) α b z) (r+1) κ := fun κ => by
        have h5 := X_next (α := α) κ (hh (hE (len α) α b z) κ) (show 1 ≤ r+1 by omega)
        rw [ite_eq_right hs] at h5
        exact ⟨congrArg Prod.fst h5, congrArg Prod.snd h5⟩
      rw [funext fun κ => (hX κ).1, funext fun κ => (hX κ).2, Step.next_not _ hs]
      exact ⟨h4, fun hy => ih2 (hy.trans_le (mul_le_mul_of_nonneg_left hA hπ.le))⟩

/-- **The first closer edges** (13_matching.tex:9-28).  Let πA_r < s < π(A_r+c_r), and let θ_k = π + s + 2kσ_ra be the edge k
steps from π + s in the direction of the sign σ_r.  Then π + s has the distance s from π, the edges θ_{u_r} and θ_{-v_r} are
closer to π, and no edge between them is closer than π + s.  The midpoints of the three segments with these ends have the offsets
s - πA_r, s - πc_r and s - π(A_r+c_r) from the phases φ_n of the lengths n = u_r, v_r, D_r, modulo 2π. -/
theorem first_edges {α : ℝ} {Λ : ℕ∞} (hL : IsLen α Λ) {r : ℕ} (h1 : 1 ≤ r) (hr : (r:ℕ∞) ≤ Λ) {s : ℝ}
    (h2 : π * (row α r).A < s) (h3 : s < π * ((row α r).A + (row α r).c)) :
    (dpi (π + s) = s ∧ dpi (π + s + 2 * (row α r).u * ((row α r).σ * (π*α))) < s ∧
      dpi (π + s - 2 * (row α r).v * ((row α r).σ * (π*α))) < s ∧
      ∀ k : ℤ, -((row α r).v : ℤ) < k → k < (row α r).u → s ≤ dpi (π + s + 2 * k * ((row α r).σ * (π*α)))) ∧
    (∃ n : ℤ, π + s + (row α r).u * ((row α r).σ * (π*α)) = phU α r + (s - π * (row α r).A) + 2 * π * n) ∧
    (∃ n : ℤ, π + s - (row α r).v * ((row α r).σ * (π*α)) = phV α r + (s - π * (row α r).c) + 2 * π * n) ∧
    ∃ n : ℤ, π + s + ((row α r).u - (row α r).v) * ((row α r).σ * (π*α)) =
      Ang.phD α r + (s - π * ((row α r).A + (row α r).c)) + 2 * π * n := by
  have hπ := Real.pi_pos
  have hA := hL.adm h1 hr
  have hI := hA.inv r le_rfl
  have hc := mul_pos hπ hI.c_pos
  have hcA := mul_le_mul_of_nonneg_left hI.c_le hπ.le
  have hu : (1:ℝ) ≤ (row α r).u := by exact_mod_cast u_pos α r h1
  have hv : (1:ℝ) ≤ (row α r).v := by exact_mod_cast v_pos α r
  have hAc : (row α r).A + (row α r).c ≤ 1 := by nlinarith [hI.det, hI.c_pos, hI.c_le]
  have h4 := mul_le_mul_of_nonneg_left hAc hπ.le
  rw [mul_add] at h3 h4
  obtain ⟨⟨m, hm⟩, ⟨k₀, hk⟩⟩ := phase_int α r
  obtain ⟨-, -, a3, -, -⟩ := edge_dist hA h1 le_rfl
  have eU : phU α r = π * (1 - m) := by unfold phU tU; rw [← hm]; ring
  have eV : phV α r = π * (1 - k₀) := by unfold phV; rw [← hk]; ring
  have eD : Ang.phD α r = π * (1 - m - k₀) := by unfold Ang.phD Step.d; rw [← hm, ← hk]; ring
  have off : ∀ (t y : ℝ) (n : ℤ), t = π + y + 2 * π * n → -s < y → y < s → dpi t < s := fun t y n e y1 y2 => by
    rw [e, dpi_offset (abs_le.2 ⟨by linarith, by linarith⟩)]; exact abs_lt.2 ⟨y1, y2⟩
  -- the edges between the ends of the segment of length D_r
  have mid : ∀ (θ : ℝ) (n : ℤ), θ + ((row α r).u + (row α r).v : ℕ) * (π*α) =
      Ang.phD α r + (s - π * ((row α r).A + (row α r).c)) + 2 * π * n → ∀ k : ℕ, 0 < k → k < (row α r).u + (row α r).v →
        s ≤ dpi (θ + 2 * k * (π*α)) := fun θ n h k k1 k2 => by
    rw [edge_step α r h k2.le, dpi_shift]
    have h5 := dpi_add_le (edgeD α r ((row α r).u + (row α r).v - k) + (s - π * ((row α r).A + (row α r).c)))
      (-(s - π * ((row α r).A + (row α r).c)))
    rw [add_neg_cancel_right, abs_neg, abs_of_nonpos (by rw [mul_add]; linarith)] at h5
    have h6 := a3 ((row α r).u + (row α r).v - k) (by omega) (by omega)
    rw [show π * ((row α r).d + 2 * (row α r).c) = π * ((row α r).A + (row α r).c) by unfold Step.d; ring] at h6
    linarith
  have h0 : dpi (π + s) = s := by
    have h5 := dpi_offset (r := s) (abs_le.2 ⟨by linarith, by linarith⟩) 0
    rwa [Int.cast_zero, mul_zero, add_zero, abs_of_pos (by linarith)] at h5
  rcases Plane.sg_cases α r with hσ | hσ <;> rw [hσ] at hm hk ⊢
  · refine ⟨⟨h0, off _ (s - 2 * (π * (row α r).A)) m (by linear_combination 2 * π * hm) (by linarith) (by linarith),
      off _ (s - 2 * (π * (row α r).c)) (-k₀) (by push_cast; linear_combination -2 * π * hk) (by linarith) (by linarith),
      fun k k1 k2 => ?_⟩, ⟨m, by rw [eU]; linear_combination π * hm⟩, ⟨0, by rw [eV]; push_cast; linear_combination -π * hk⟩,
      ⟨m, by rw [eD]; linear_combination π * hm - π * hk⟩⟩
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l:ℤ) = k + (row α r).v := ⟨(k + (row α r).v).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hl' : (l:ℝ) = k + (row α r).v := by exact_mod_cast hl
    have h5 := mid (π + s - 2 * (row α r).v * (π*α)) m (by rw [eD]; push_cast; linear_combination π * hm - π * hk) l
      (by omega) (by omega)
    rw [hl'] at h5
    convert h5 using 2; ring
  · refine ⟨⟨h0, off _ (s - 2 * (π * (row α r).A)) (-m) (by push_cast; linear_combination -2 * π * hm) (by linarith)
        (by linarith), off _ (s - 2 * (π * (row α r).c)) k₀ (by linear_combination 2 * π * hk) (by linarith) (by linarith),
      fun k k1 k2 => ?_⟩, ⟨0, by rw [eU]; push_cast; linear_combination -π * hm⟩, ⟨k₀, by rw [eV]; linear_combination π * hk⟩,
      ⟨k₀, by rw [eD]; linear_combination π * hk - π * hm⟩⟩
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l:ℤ) = (row α r).u - k := ⟨((row α r).u - k).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hl' : (l:ℝ) = (row α r).u - k := by exact_mod_cast hl
    have h5 := mid (π + s - 2 * (row α r).u * (π*α)) k₀ (by rw [eD]; push_cast; linear_combination π * hk - π * hm) l
      (by omega) (by omega)
    rw [hl'] at h5
    convert h5 using 2; ring

/-- **The strings have the density ν** (13_matching.tex:102-103): if p_z(b,z) = ν - 1/2, 0 < ν ≤ 1/2, the lengths and densities of
the types of Definition 1.1 satisfy Σ_j u_j ∫ρ_j = ν; at a rational angle the sum contains both terminal species. -/
theorem mass_plane {α b z ν : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) : nuE (len α) α b z = ν := by
  have hL := isLen_len h0 h1
  have hz0 : z ≤ 0 := Rows.field_nonpos hν hν' hz
  have hd : HasDerivAt (fun z => Plane.Pr α b z) (ν - 1/2) z :=
    hz.congr_of_eventuallyEq (.of_forall fun y => (pressure_easyPlane h0 h1 b y).symm)
  by_cases hi : Irrational α
  · have hN := (len_eq_top_iff h0 h1).2 hi
    rw [hN] at hL ⊢
    exact nuE_field hL b hz0 hd
  · obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.1 fun h2 => hi ((len_eq_top_iff h0 h1).1 h2)
    rw [← hK] at hL ⊢
    linarith [(hasDerivAt_Pr_z hL b z).unique hd]

section Chain
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L) (hν : 0 < ν)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)

section All
variable (hν' : ν < 1)
include hF hr h0 h1 hm hν hn hz hν'

/-- A property of all weak limits of the root measures from the symmetry, the mass and (5.3) in all rows (`Ang.DRow`). -/
theorem weak_rows {S : Measure Cyl → Prop}
    (hS : ∀ (μ : Measure Cyl) [IsFiniteMeasure μ], μ.map reflCyl = μ → μ.real univ = ν →
      (∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DRow α (hE (len α) α b z) μ j) → S μ) :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) S := fun φ hφ => by
  have hL := isLen_len h0 h1
  have hI := data_plane h0 h1 b z
  obtain ⟨ψ, hψ, h⟩ := weak_plane hF hr h0 h1 hm hν hν' hn hz hI hφ
  refine ⟨ψ, hψ, h.mono fun ω hω χ μ _ hχ hμ => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hω χ μ hχ hμ
  exact hS μ a1 a2 fun j h2 h3 => dRow hL (eq_reg hL b z) (eq_prim_J hL b z) a3 h2 h3

/-- **(5.28) for the finite chains** (13_matching.tex:5-17).  Let I_n be the functions (3.16) for the lengths n = D_j of the
table, I_1 = 0 (they exist, `exists_lengths`).  Let μ be a weak limit of the root measures and V its potential.  For almost all
(x,s) and every row r with πA_r < s < π(A_r+c_r), V(x+i(π+s-a)) - V(x+i(π+s+a)) is
I_{u_r}(x,s-πA_r) + I_{v_r}(x,s-πc_r) - I_{D_r}(x,s-π(A_r+c_r)).  The first closer edges of π + s are u_r and v_r steps away, and
the second arguments are the offsets of the midpoints from the phases (`first_edges`).  The edges π - s follow by complex
conjugation. -/
theorem edgejump_plane {I : ℕ → ℝ → ℝ → ℝ} (hI1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I ((row α j).u + (row α j).v))) :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
      ∀ᵐ p : ℝ × ℝ, ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ len α → π * (row α r).A < p.2 → p.2 < π * ((row α r).A + (row α r).c) →
        VC μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 - VC μ ((π + (p.2 + π*α) : ℝ) : Circ) p.1 =
          I (row α r).u p.1 (p.2 - π * (row α r).A) + I (row α r).v p.1 (p.2 - π * (row α r).c) -
            I ((row α r).u + (row α r).v) p.1 (p.2 - π * ((row α r).A + (row α r).c)) :=
  weak_rows hF hr h0 h1 hm hν hn hz hν' fun μ _ _ _ hD => by
    have hL := isLen_len h0 h1
    obtain ⟨b1, b2⟩ := mulS_rows h0 h1 b z hI1 hI
    filter_upwards [off_eq hL hD] with p hp r h2 h3 h4 h5
    obtain ⟨r, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    have hπ := Real.pi_pos
    have hc := mul_pos hπ (hL.c_pos h2 h3)
    have hcA := mul_le_mul_of_nonneg_left ((hL.adm h2 h3).inv (r+1) le_rfl).c_le hπ.le
    have h6 := hp r h3 h4 h5
    rw [mul_add] at h5
    rw [← (b2 r h3 _ _).1 (by rw [abs_lt]; constructor <;> linarith),
      ← (b2 r h3 _ _).2 (by rw [abs_lt]; constructor <;> linarith),
      ← b1 (r+1) h2 h3 _ _ (by rw [abs_lt, mul_add]; constructor <;> linarith)] at h6
    exact_mod_cast h6

/-- **(5.29) for the finite chains** (13_matching.tex:17-39, 69-77), at irrational and at rational angles.  Let μ be a weak limit
of the root measures.  At every edge π + s with πA_r < s < π(A_r+c_r), where the comparison in (5.28) does not change, the
restrictions of μ to the heights π+s-a and π+s+a are equal.  For every row r with a successor μ_{t_r-a} - μ_{t_r+a} = ρ_r dx at
the exit t_r = π(1-σ_rA_r), and μ_{-t_r+a} - μ_{-t_r-a} = ρ_r dx at the entrance. -/
theorem jump_plane : WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
    (∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ len α → ∀ s : ℝ, π * (row α r).A < s → s < π * ((row α r).A + (row α r).c) →
      lineM (mC μ) ((π + (s - π*α) : ℝ) : Circ) = lineM (mC μ) ((π + (s + π*α) : ℝ) : Circ)) ∧
    ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) < len α →
      lineM (mC μ) ((π * (1 - (row α r).σ * (row α r).A) - π*α : ℝ) : Circ) =
        lineM (mC μ) ((π * (1 - (row α r).σ * (row α r).A) + π*α : ℝ) : Circ) + Plane.dens (rhoE (len α) α b z r) ∧
      lineM (mC μ) ((-(π * (1 - (row α r).σ * (row α r).A)) + π*α : ℝ) : Circ) =
        lineM (mC μ) ((-(π * (1 - (row α r).σ * (row α r).A)) - π*α : ℝ) : Circ) + Plane.dens (rhoE (len α) α b z r) :=
  weak_rows hF hr h0 h1 hm hν hn hz hν' fun μ _ hμ _ hD => by
    have hL := isLen_len h0 h1
    refine ⟨fun r h2 h3 s h4 h5 => ?_, fun r h2 h3 => line_jump hL (eqComp hL b z) hD hμ h2 h3⟩
    obtain ⟨r, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    exact line_flat hL hD h3 h4 h5
end All

/-! ### Irrational angles -/

section Irrational
variable (hν' : ν ≤ 1/2) (hi : Irrational α)
include hF hr h0 h1 hm hν hn hz hν' hi

/-- **The differences on the orbits for the finite chains at an irrational angle** (13_matching.tex:69-77, 89-102).  Let μ be a
weak limit of the root measures, μ_θ^str the restriction of the string measure of (1.6) to the height θ and
Δ_θ = μ_θ - μ_θ^str.  At every edge ϑ ≠ π, μ_{ϑ-a} + Σ_{-t_j=ϑ} ρ_j dx = μ_{ϑ+a} + Σ_{t_j=ϑ} ρ_j dx (`Ang.exitM` is the sum over
the exits at a height), hence Δ_{ϑ-a} = Δ_{ϑ+a}; on every orbit θ + 2aℤ the total variations of Δ add up to at most 2ν; and
μ_θ = μ_θ^str at every height θ. -/
theorem orbit_plane : WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
    (∀ ϑ : Circ, ϑ ≠ ((π : ℝ) : Circ) →
      lineM (mC μ) (ϑ - ((π*α : ℝ) : Circ)) + exitM α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z) (-ϑ) =
        lineM (mC μ) (ϑ + ((π*α : ℝ) : Circ)) + exitM α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z) ϑ) ∧
    (∃ (_ : IsFiniteMeasure (mC μ)) (_ : IsFiniteMeasure (strS α (rhoE ⊤ α b z) (tauE ⊤ α b z))),
      (∀ ϑ : Circ, ϑ ≠ ((π : ℝ) : Circ) →
        lineD (mC μ) (strS α (rhoE ⊤ α b z) (tauE ⊤ α b z)) (ϑ - ((π*α : ℝ) : Circ)) =
          lineD (mC μ) (strS α (rhoE ⊤ α b z) (tauE ⊤ α b z)) (ϑ + ((π*α : ℝ) : Circ))) ∧
      ∀ θ : Circ, ∑' k : ℤ, (lineD (mC μ) (strS α (rhoE ⊤ α b z) (tauE ⊤ α b z))
        (θ + ((k * (2 * (π*α)) : ℝ) : Circ))).totalVariation univ ≤ ENNReal.ofReal (2*ν)) ∧
    ∀ θ : Circ, lineM (mC μ) θ = lineM (strS α (rhoE ⊤ α b z) (tauE ⊤ α b z)) θ :=
  weak_rows hF hr h0 h1 hm hν hn hz (by linarith) fun μ _ hμ hm' hD => by
    have hN := (len_eq_top_iff h0 h1).2 hi
    have hL := inf_of_irrational h0 h1 hi
    have C := eqComp hL b z
    have h2 := mass_plane h0 h1 hν hν' hz
    simp only [hN] at hD h2
    have hD' : ∀ r : ℕ, 1 ≤ r → DRow α (Plane.holes ⊤ (TE α b z) (rhoE ⊤ α b z) (tauE ⊤ α b z)) μ r := fun r h3 => hD r h3 le_top
    have := strS_fin hL C
    refine ⟨fun ϑ hϑ => line_step hL C hD' hμ hϑ, ⟨inferInstance, inferInstance, fun ϑ hϑ => delta_step hL C hD' hμ hϑ,
      fun θ => (delta_sum hL C θ).trans ?_⟩, lines_agree hL C hD' hμ⟩
    change μ univ + ENNReal.ofReal (nuE ⊤ α b z) ≤ _
    rw [h2, ← ofReal_measureReal (measure_ne_top μ univ), hm', ← ENNReal.ofReal_add hν.le hν.le, two_mul]

/-- **(1.6) for the finite chains at an irrational angle** (13_matching.tex:89-107): every weak limit of the root measures is the
measure Σ_j Σ_{k=1}^{u_j} (x ↦ x+iθ_{j,k})_*(ρ_j dx) of the strings, with the densities ρ_j at (b,z).  It is supported on the
cylinder: there is no mass at the two ends. -/
theorem strings_plane : WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
    μ = (Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl) :=
  weak_rows hF hr h0 h1 hm hν hn hz (by linarith) fun μ _ hμ hm' hD => by
    have hN := (len_eq_top_iff h0 h1).2 hi
    have hL := inf_of_irrational h0 h1 hi
    have h2 := mass_plane h0 h1 hν hν' hz
    simp only [hN] at hD h2
    exact strings_by_lines hL (eqComp hL b z) (fun r h3 => hD r h3 le_top) hμ (hm'.trans h2.symm).le
end Irrational
end Chain

/-! ### Rational angles -/

section Rational
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b z ν : ℝ} {p s J : ℕ} [∀ L, Nonempty (Sector L (m L))]
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hps : p.Coprime s) (hα : α = p / s) (h0 : 0 < α) (h1 : α ≤ 1/2) (hJ : Complete α J)
  (hF : ∀ L, Prescribed per L (m L) p s (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
  (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
include hps hα h0 h1 hJ hF hr hm hν hν' hn hz

/-- A property of all weak limits of the root measures at a rational angle from the symmetry, the mass, (5.3) in all rows
(`Ang.DRow`) and (5.27) (`Ang.EdgeV`). -/
theorem weak_edge {S : Measure Cyl → Prop}
    (hS : ∀ (μ : Measure Cyl) [IsFiniteMeasure μ], μ.map reflCyl = μ → μ.real univ = ν →
      (∀ j : ℕ, 1 ≤ j → j ≤ J → DRow α (Plane.holes (J:ℕ∞) (TE α b z) (rhoE J α b z) (tauE J α b z)) μ j) →
      EdgeV α J (TE α b z) (rhoE J α b z) (tauE J α b z) μ → S μ) :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) S := by
  have hL := hJ.isLen
  have hI : ∀ j : ℕ, 1 ≤ j → j ≤ J → DataRow α b z j (JD α (hE (len α) α b z) j) := fun j h2 h3 =>
    data_plane h0 h1 b z j h2 (by rw [← hL.eq_len]; exact_mod_cast h3)
  refine weak_rational hps hα h0 h1 hJ hF hr hm hν hν' hn hz hI fun n ω μ _ hμ h2 h3 h4 h5 => ?_
  have hP := eq_prim_J hL b z
  rw [← hL.eq_len] at h4 h5
  exact hS μ h2 h3 (fun j h6 h7 => dRow hL (eq_reg hL b z) hP h4 h6 (by exact_mod_cast h7))
    (edge_of_KV hJ (eqComp hL b z) (fun x y hy => hP.deriv J hJ.one_le le_rfl x y hy)
      (KV_shift (N := fun k => (ends per a g).r * n k) (fun k => r (n k) (ω k)) hμ h5))

/-- **(5.30) for the finite chains at a rational angle, and the edge π** (13_matching.tex:41-67, 79-87).  Let μ be a weak limit of
the root measures and t = π(1-σ_J/s) the exit height of the strings of length u_J.  Then μ_{t-a} = ρ_+ dx, μ_{t+a} = ρ_- dx, by
reflection μ_{-t+a} = ρ_+ dx and μ_{-t-a} = ρ_- dx, and μ_{π-a} = μ_{π+a} = 0. -/
theorem terminal_plane : WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
    (lineM (mC μ) (((exitH α (.U J) : ℝ) : Circ) - ((π*α : ℝ) : Circ)) = Plane.dens (rhoE J α b z J) ∧
      lineM (mC μ) (((exitH α (.U J) : ℝ) : Circ) + ((π*α : ℝ) : Circ)) = Plane.dens (tauE J α b z) ∧
      lineM (mC μ) (-((exitH α (.U J) : ℝ) : Circ) + ((π*α : ℝ) : Circ)) = Plane.dens (rhoE J α b z J) ∧
      lineM (mC μ) (-((exitH α (.U J) : ℝ) : Circ) - ((π*α : ℝ) : Circ)) = Plane.dens (tauE J α b z)) ∧
    lineM (mC μ) (((π : ℝ) : Circ) - ((π*α : ℝ) : Circ)) = 0 ∧ lineM (mC μ) (((π : ℝ) : Circ) + ((π*α : ℝ) : Circ)) = 0 :=
  weak_edge hps hα h0 h1 hJ hF hr hm hν hν' hn hz fun _ _ hμ _ hD hE =>
    have hL := hJ.isLen
    ⟨terminal_reflect hJ (eqComp hL b z) (eq_reg hL b z) hD hE hμ, lines_pi hJ (eqComp hL b z) (eq_reg hL b z) hD hE hμ⟩

/-- **The line measures on the two orbits at a rational angle** (13_matching.tex:79-87): at every height πn/s, s = u_J + v_J, the
restriction of a weak limit of the root measures is that of the strings, Σ_{θ_{j,k}=πn/s} ρ_j dx. -/
theorem grid_plane : WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
    ∀ n : ℤ, lineM (mC μ) ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) =
      lineM (strJ α J (rhoE J α b z) (tauE J α b z)) ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) :=
  weak_edge hps hα h0 h1 hJ hF hr hm hν hν' hn hz fun _ _ hμ _ hD hE =>
    lines_rational hJ (eqComp hJ.isLen b z) (eq_reg hJ.isLen b z) hD hE hμ

/-- **(1.6) for the finite chains at a rational angle** (13_matching.tex:79-87, 102-107): every weak limit of the root measures is
the measure of the strings, with the densities ρ_+ and ρ_- of the two terminal species of lengths u_J and v_J, and without mass
at the two ends. -/
theorem strings_plane_rational :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
      μ = (Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl) :=
  weak_edge hps hα h0 h1 hJ hF hr hm hν hν' hn hz fun μ _ hμ hm' hD hE => by
    have h2 := mass_plane h0 h1 hν hν' hz
    rw [← hJ.isLen.eq_len] at h2
    exact Ang.strings_rational hJ (eqComp hJ.isLen b z) (eq_reg hJ.isLen b z) hD hE hμ (hm'.trans h2.symm).le
end Rational

#print axioms exists_lengths
#print axioms first_edges
#print axioms mass_plane
#print axioms edgejump_plane
#print axioms jump_plane
#print axioms orbit_plane
#print axioms strings_plane
#print axioms terminal_plane
#print axioms grid_plane
#print axioms strings_plane_rational
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
