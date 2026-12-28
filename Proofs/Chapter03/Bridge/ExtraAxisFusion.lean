import Bridge.ExtraAxisLine
import Bridge.ExtraResp

/-!
(3.20) and (3.23) for the column with pairs of arbitrary dimensions, for every weight of the model.

With φ(w) = s(w/2) = `Distinct.phi W` and Q*_l = `Column.Qs`, for N pairs of the dimensions d_i + 1 with the centres ζ_i and the
displacements δ_i:

* `line_one`, `line_two`, `denF_prod`: the three lines of (3.20); the trace in the second line is `rawF`;
* `raw_vacuum`: this trace on the scalar vector at zero displacement;
* `line_vacuum`: (3.23), from (3.20) at zero displacement, (3.24) and χ_2 χ_D = χ_{D+1} + χ_{D-1}.

(3.21) is `Bridge.fusion_one` and (3.24) is `Frame.Line.forward`.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.ExtraAxis
open StringsIX StringsIX.QtmClose
open Distinct (phi)
open Distinct.ColumnTrace
open XXZ.Bethe
open StringsIX.QtmClose.Expansion
open AxisPair
open Column (Qs two rem)
open ExtraPair (pairs_prod blocks_prod vac_rec)

local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

/-! ### The scalars of the expanded sites -/

section Blocks
variable {J : Type} (m : J → ℕ) (ξ : J → ℂ)

theorem site_phi (φ : ℂ → ℂ) (η y : ℂ) (j : J) :
    ((sites m j).map fun i => φ (expand m η ξ i - y)).prod = Qs φ η (m j) (ξ j - y) := by
  unfold sites Qs
  rw [List.map_ofFn, List.prod_ofFn, ← Finset.prod_range_reflect,
    ← Fin.prod_univ_eq_prod_range (fun i => φ (ξ j - y + ((m j : ℂ) - 1 - 2 * ((m j - 1 - i : ℕ) : ℂ)) * η))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := i.isLt
  change φ (ξ j + (2 * ((i:ℕ):ℂ) + 1 - m j) * η - y) = _
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

variable (W : Q.Weights)

theorem scalarF_Qs (y : ℂ) (j : J) : scalarF W.s W.η (origin m W.η ξ y j) (m j) = Qs (phi W) W.η (m j - 1) (ξ j - y) := by
  unfold scalarF Qs
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [Distinct.phi]
  refine congrArg W.s ?_
  unfold origin
  rw [show m j - 1 - 1 - i + 1 = m j - 1 - i by omega, Nat.cast_sub (show i ≤ m j - 1 by omega),
    Nat.cast_sub (show 1 ≤ m j by omega)]
  push_cast; ring

theorem divisorF_Qs (a : List J) (y : ℂ) :
    divisorF m W.s W.η ξ a y = (a.map fun j => Qs (phi W) W.η (m j - 1) (ξ j - y)).prod := by
  unfold divisorF coeffF
  exact congrArg List.prod (List.map_congr_left fun j _ => scalarF_Qs m ξ W y j)

theorem vacuum_Qs (a : List J) (y : ℂ) : vacuum W (expand m W.η ξ) (blocks m a) y =
    (a.map fun j => Qs (phi W) W.η (m j) (ξ j - y)).prod :=
  (blocks_prod m (fun i => phi W (expand m W.η ξ i - y)) a).trans
    (congrArg List.prod (List.map_congr_left fun j _ => site_phi m ξ (phi W) W.η y j))

end Blocks

section Pairs
variable {N : ℕ} (d : Fin N → ℕ) (W : Q.Weights) (ζ δ : Variables N)

theorem pairs_two (φ : ℂ → ℂ) (η : ℂ) (l : ℕ → ℕ) (y : ℂ) :
    ((pairs N).map fun j => Qs φ η (l (mult d j)) (centers η ζ δ j - y)).prod =
      ∏ i, two η (Qs φ η (l (d i))) (ζ i - y) (δ i) := by
  rw [pairs_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e1 : centers η ζ δ (i, false) - y = ζ i - y + (η + δ i/2) := by
    change ζ i + (η + δ i/2) - y = _; ring
  have e2 : centers η ζ δ (i, true) - y = ζ i - y - (η + δ i/2) := by
    change ζ i + -(η + δ i/2) - y = _; ring
  rw [e1, e2]; rfl

theorem vacuum_blocks (y : ℂ) :
    vacuum W (expand (mult d) W.η (centers W.η ζ δ)) (blocks (mult d) (pairs N)) y =
      ∏ i, two W.η (Qs (phi W) W.η (d i)) (ζ i - y) (δ i) := by
  rw [vacuum_Qs]; exact pairs_two d ζ δ (phi W) W.η id y

theorem divisor_blocks (y : ℂ) : divisorF (mult d) W.s W.η (centers W.η ζ δ) (pairs N) y =
    ∏ i, two W.η (Qs (phi W) W.η (d i - 1)) (ζ i - y) (δ i) := by
  rw [divisorF_Qs]; exact pairs_two d ζ δ (phi W) W.η (· - 1) y

/-- The scalars divided out in (3.18) are the factors G_d(ζ) = φ(ζ + dη)φ(ζ - dη) of (3.20). -/
theorem denF_prod : denF W.s d W.η ζ =
    ∏ i, phi W (ζ i + (d i + 1 : ℕ) * W.η) * phi W (ζ i - (d i + 1 : ℕ) * W.η) := by
  unfold denF
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Distinct.phi, Distinct.phi, mul_comm]
  congr 2
  unfold parameter; ring

end Pairs

/-! ### (3.20) for an eigenline -/

section Line
variable {N : ℕ} {d : Fin N → ℕ} {W : Q.Weights} {z : ℝ} {ζ δ : Variables N} {w : Vector (mult d)}

/-- (3.20): 𝒯_1 is the product of the scalars Q*_{d-1}(r) over the sites. -/
theorem line_one (h : (pairFrame d W.η ζ δ w).Line W z) (y : ℂ) :
    (pairFrame d W.η ζ δ w).q W z 1 y = ∏ i, two W.η (Qs (phi W) W.η (d i)) (ζ i - y) (δ i) :=
  (h.one y).trans (vacuum_blocks d W ζ δ y)

/-- The second line of (3.20). -/
theorem line_two (hW : Physical W) (hd : ∀ i, 0 < d i) (y : ℂ) : (pairFrame d W.η ζ δ w).q W z 2 y =
    rawF W.s (mult d) W.η z (centers W.η ζ δ) (pairs N) y w (distinguished d) *
      ∏ i, two W.η (Qs (phi W) W.η (d i - 1)) (ζ i - y) (δ i) := by
  refine (eigenvalue (mult d) (fun i => hd i.1) hW z y (centers W.η ζ δ) (pairs N) (distinguished d) w).trans ?_
  rw [mul_comm, divisor_blocks d W ζ δ y]

theorem raw_diff (hW : Physical W) (b : Variables N) (w : Vector (mult d)) (x : Config (mult d)) : Differentiable ℂ fun y =>
    rawF W.s (mult d) W.η z (centers W.η ζ b) (pairs N) y w x := fun _ =>
  (rawF_analytic W.s (mult d) (weight_analytic hW) W.η z (ξ := fun _ => centers W.η ζ b) (pairs N) (y := id) (w := fun _ => w)
    (fun _ => analyticAt_const) analyticAt_id (fun _ => analyticAt_const) x).differentiableAt

theorem line_diff (D : ℕ) : Differentiable ℂ fun y => (pairFrame d W.η ζ δ w).q W z D y := fun y =>
  ((pairFrame d W.η ζ δ w).analytic W z D y).differentiableAt

theorem line_length : (blocks (mult d) (pairs N)).length = 2 * mass d := ExtraPair.line_length

end Line

/-! ### Zero displacement -/

section Vacuum
variable {N : ℕ} {d : Fin N → ℕ} {W : Q.Weights} {z : ℝ} {ζ : Variables N}

/-- The trace on the scalar vector at zero displacement, also where the scalars vanish. -/
theorem raw_sing (hW : Physical W) (h : ∀ i j, j < d i → W.s (((d i-j:ℕ):ℂ)*W.η) ≠ 0) (z : ℝ) (ζ : Variables N) :
    rawF W.s (mult d) W.η z (centers W.η ζ 0) (pairs N) 0 (tensorF W.s d W.η) =
      (character z * denF W.s d W.η ζ) • tensorF W.s d W.η := by
  have ht : ∀ (b : Bool) x, productF W.s (mult d) W.η (origin (mult d) W.η (centers W.η ζ 0) 0) (pairs N)
      (entry (mult d) b (tensorF W.s d W.η)) b x = denF W.s d W.η ζ * tensorF W.s d W.η x := by
    intro b x
    let e := fun r => if r = b then (1:ℂ) else 0
    have he : entry (mult d) b (tensorF W.s d W.η) = fun r y => e r * tensorF W.s d W.η y := by
      funext r y
      by_cases hr : r = b <;> simp [entry, e, hr]
    have hu : (List.finRange N).toFinset = Finset.univ := by ext; simp
    rw [he, pairs, allF_sing W.zero (weight_law hW) d h ζ (List.finRange N) e,
      ← List.prod_toFinset _ (List.nodup_finRange N), hu]
    simp [denF, e]
  funext x
  rw [rawF, ht, ht, Pi.smul_apply, smul_eq_mul, ← twist_character]
  ring

/-- (3.20) at zero displacement on the scalar vector: the trace is 2cosh(z/2) ∏ G_d(ζ - y). -/
theorem raw_vacuum (hW : Physical W) (h : ∀ i j, j < d i → W.s (((d i-j:ℕ):ℂ)*W.η) ≠ 0) (y : ℂ) :
    rawF W.s (mult d) W.η z (centers W.η ζ 0) (pairs N) y (tensorF W.s d W.η) (distinguished d) = chi z 2 *
      ∏ i, phi W (ζ i - y + (d i + 1 : ℕ) * W.η) * phi W (ζ i - y - (d i + 1 : ℕ) * W.η) := by
  have h1 : rawF W.s (mult d) W.η z (centers W.η ζ 0) (pairs N) y (tensorF W.s d W.η) =
      rawF W.s (mult d) W.η z (centers W.η (fun i => ζ i - y) 0) (pairs N) 0 (tensorF W.s d W.η) := by
    unfold rawF
    have e : origin (mult d) W.η (centers W.η ζ 0) y = origin (mult d) W.η (centers W.η (fun i => ζ i - y) 0) 0 := by
      funext j; unfold origin centers; ring
    rw [e]
  rw [h1, raw_sing hW h, denF_prod, Pi.smul_apply, tensorF_one, smul_eq_mul, mul_one, Model.chi_two]
  congr 1
  unfold character; push_cast; rfl

theorem Qs_ends (φ : ℂ → ℂ) (η w : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    φ (w + (m + 1 : ℕ) * η) * Qs φ η (m - 1) (w + η) = Qs φ η m (w + 2*η) ∧
      φ (w - (m + 1 : ℕ) * η) * Qs φ η (m - 1) (w - η) = Qs φ η m (w - 2*η) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r+1 := ⟨m-1, by omega⟩
  constructor
  · rw [add_comm r 1, Column.Qs_add, Column.Qs_one, show 1 + r - 1 = r by omega]
    congr 2 <;> push_cast <;> ring
  · rw [Column.Qs_add r 1, Column.Qs_one, Nat.add_sub_cancel, mul_comm]
    congr 2 <;> push_cast <;> ring

theorem phi_diff (hW : Physical W) : Differentiable ℂ (phi W) := fun w =>
  ((weight_analytic hW (w/2)).differentiableAt).comp w (differentiableAt_id.div_const 2)

/-- **(3.23)**: the eigenvalues on the scalar vector at zero displacement, for pairs of any dimensions and centres. -/
theorem line_vacuum (hW : Physical W) (hw : W.s W.η ≠ 0) (hd : ∀ i, 0 < d i)
    (hr : ∀ i j, j < d i → W.s (((d i-j:ℕ):ℂ)*W.η) ≠ 0) (h : (pairFrame d W.η ζ 0 (tensorF W.s d W.η)).Line W z)
    {D : ℕ} (hD : 1 ≤ D) (y : ℂ) : (pairFrame d W.η ζ 0 (tensorF W.s d W.η)).q W z D y =
      chi z D * ∏ i, Qs (phi W) W.η (d i) (ζ i - y + D * W.η) * Qs (phi W) W.η (d i) (ζ i - y - D * W.η) := by
  set B := pairFrame d W.η ζ 0 (tensorF W.s d W.η) with hB
  set V : ℂ → ℂ := fun y => ∏ i, Qs (phi W) W.η (d i) (ζ i - y) with hVd
  have hV : Continuous V := by
    refine Differentiable.continuous (𝕜 := ℂ) ?_
    exact Differentiable.fun_finsetProd fun i _ => (Column.Qs_diff (phi_diff hW) _).comp (by fun_prop)
  have e : ∀ (D : ℕ) y, V (y - D * W.η) * V (y + D * W.η) =
      ∏ i, Qs (phi W) W.η (d i) (ζ i - y + D * W.η) * Qs (phi W) W.η (d i) (ζ i - y - D * W.η) := fun D y => by
    rw [hVd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2 <;> ring
  have h1 : ∀ y, B.q W z 1 y = V (y - W.η) * V (y + W.η) := fun y => by
    have e1 := e 1 y
    rw [Nat.cast_one, one_mul] at e1
    rw [hB, line_one h, e1]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold Column.two
    rw [Pi.zero_apply, zero_div, add_zero]
  have h2 : ∀ y, B.q W z 2 y = chi z 2 * (V (y - 2 * W.η) * V (y + 2 * W.η)) := fun y => by
    have e2 := e 2 y
    rw [Nat.cast_ofNat] at e2
    rw [hB, line_two hW hd, raw_vacuum hW hr, e2, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold Column.two
    rw [Pi.zero_apply, zero_div, add_zero, ← (Qs_ends (phi W) W.η (ζ i - y) (hd i)).1,
      ← (Qs_ends (phi W) W.η (ζ i - y) (hd i)).2]
    ring
  obtain ⟨m, rfl⟩ : ∃ m, D = m+1 := ⟨D-1, by omega⟩
  rw [← e]
  refine vac_rec (q := fun D y => B.q W z D y) h1 h2 (fun D hD y => ?_) (fun D => (line_diff D).continuous) hV (fun c => ?_) m y
  · exact h.forward hW hw D hD y
  · filter_upwards [vacuum_nonzero (W := W) hw B.ξ B.a (-c)] with y hy
    have := h.one (y + c)
    rw [sub_neg_eq_add] at hy
    exact fun h0 => hy (this.symm.trans h0)

end Vacuum

#print axioms line_one
#print axioms line_two
#print axioms denF_prod
#print axioms line_vacuum
end XXZ.AnnalsGibbs.TBA.Bridge.ExtraAxis
end
