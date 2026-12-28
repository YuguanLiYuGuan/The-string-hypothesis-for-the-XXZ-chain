import Bridge.Final
import StringsIX.FlipIXLift
import AnnalsGibbs.ClaudeTBALargeR

/-!
Negative anisotropy, 02_spectrum.tex:268-284, for the joint eigenvectors of the finite chains.

The unitary V = ∏_{2|j} σ^z_j carries the transfer matrices at the angle t, η = it, with the twist a or the ratios a, g of the end
fields into those at π - t with the twist a - πL or the ratios -a, -g.  The energy changes its sign, and the Baxter polynomial
Q(w) becomes a multiple of Q(iπ - w).  The transformation of the matrices and of the equation TQ is in the modules FlipIX* of
StringsIX; here it is stated for the frames of `General.Frames` and for their root measures (`Turn`).

Main results: `turn_open`, `turn_twisted`, `Turn.roots`, `Turn.loss`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rows
open Axis Ang Plane Seg Lim
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open XXZ.StringsIX.Resonance.Opp XXZ.StringsIX.Resonance.Opp.Absolute
open XXZ.StringsIX.Segment.Plane (Index)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### The eigenvectors and the Baxter polynomials -/

section One
open XXZ.AnnalsGibbs.Q.Generic (spinBasis spinCoords spinMatrix lift_spinBasis lift_eigenvalue spinMatrix_action)
open XXZ.AnnalsGibbs.Q.Generic.ABA.Limit (perFull opFull)
open XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative (turned perEigen openEigen reflectPer reflectOpen phaseQ phaseQ_ne hyperbolic
  hyperbolicScale)
open XXZ.AnnalsGibbs.Q.Generic.ABA.Energy (chain per_full_scale op_full_scale)
open XXZ.AnnalsGibbs.Gibbs.Bond (liftVector)

variable {L M : ℕ} {t a g : ℝ} {V : Frame L M} {τ : Values L M} {q : Coeff L M}

/-- The basis V ψ_i in the coordinates of `Frame`. -/
def rot (V : Frame L M) : Frame L M := (turned (spinBasis V)).map (spinCoords L M).symm

theorem spin_rot (V : Frame L M) : spinBasis (rot V) = turned (spinBasis V) := by
  apply DFunLike.ext
  intro i
  unfold spinBasis rot
  rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- An eigenvalue equation on the whole space for a vector of the sector is the equation in the sector. -/
theorem sector_of_full (A : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) {T : Matrix (XXZ.Sector L M) (XXZ.Sector L M) ℂ}
    (hr : ∀ (w : Finset (Fin L) → ℂ) (s : XXZ.Sector L M), T.mulVec (fun j => w j.val) s = A.mulVec w s.val) (V : Frame L M)
    (i : XXZ.Sector L M) {e : ℂ}
    (h : (spinMatrix A).mulVec (liftVector (spinBasis V i)).ofLp = e • (liftVector (spinBasis V i)).ofLp) :
    T.mulVec (V i).ofLp = e • (V i).ofLp := by
  have h1 : (fun j : XXZ.Sector L M => (liftVector (spinBasis V i)).ofLp (XXZ.Step33.WallCount.bits L j.val)) = (V i).ofLp := by
    funext j
    rw [lift_spinBasis, dite_eq_left j.property]
  funext s
  have h2 := congrFun h (XXZ.Step33.WallCount.bits L s.val)
  rw [spinMatrix_action] at h2
  rw [← h1, hr (fun w => (liftVector (spinBasis V i)).ofLp (XXZ.Step33.WallCount.bits L w))]
  exact h2

theorem s_one : Q.Generic.ABA.Limit.s 1 = Complex.sinh := by
  funext u; rw [Q.Generic.ABA.Limit.s_ne one_ne_zero, inv_one, one_mul, one_mul]

theorem c_one : Q.Generic.ABA.Limit.c 1 = Complex.cosh := by
  funext u; rw [Q.Generic.ABA.Limit.c, one_mul]

theorem per_res (η z u : ℂ) (N : ℕ) (w : Finset (Fin L) → ℂ) (s : XXZ.Sector L N) :
    (Q.Generic.ABA.transfer N (chain L) η 0 z u).mulVec (fun j => w j.val) s = (perFull (chain L) 1 η z u).mulVec w s.val := by
  rw [Q.Generic.ABA.restrict, per_full_scale one_ne_zero, inv_one, one_pow, one_smul, one_mul, one_mul]

theorem op_res (η p r u : ℂ) (N : ℕ) (w : Finset (Fin L) → ℂ) (s : XXZ.Sector L N) :
    (Q.Generic.ABA.Open.transfer N (List.finRange L) η 0 p r u).mulVec (fun j => w j.val) s =
      (opFull (List.finRange L) 1 η p r u).mulVec w s.val := by
  rw [Q.Generic.ABA.Open.restrict, op_full_scale one_ne_zero, inv_one, one_pow, one_smul, one_mul, one_mul, mul_one, mul_one]

theorem ratio_one (t g : ℝ) : Q.Generic.ABA.Limit.Negative.coefficient 1 (Complex.I * t) g = Q.Generic.ABA.Open.ratio t g := by
  unfold Q.Generic.ABA.Limit.Negative.coefficient Q.Generic.ABA.Open.ratio
  rw [s_one]

theorem eta_turn (t : ℝ) : (π * Complex.I - Complex.I * t : ℂ) = Complex.I * ((π - t : ℝ) : ℂ) := by push_cast; ring

/-- The periodic chain: the vectors Vψ_i at π - t with the twist a - πL. -/
theorem fixed_twisted (h : Fixed true L M t a g V τ q) {a' : ℝ} (g' : ℝ) (ha : Q.twist a' = Q.twist (a - π * L)) :
    Fixed true L M (π - t) a' g' (rot V) (fun i => perEigen M (τ i)) fun i => reflectPer 1 (phaseQ (π * Complex.I) M) (q i) := by
  intro i
  have h1 : ∀ u, (spinMatrix (perFull (chain L) 1 (Complex.I * t) (Q.twist (a - π * L + π * L)) u)).mulVec
      (liftVector (spinBasis V i)).ofLp = τ i u • (liftVector (spinBasis V i)).ofLp := fun u => by
    rw [sub_add_cancel]
    exact lift_eigenvalue _ (fun N => Q.Generic.ABA.transfer N (chain L) (Complex.I * t) 0 (Q.twist a) u)
      (fun N w s => per_res _ _ _ N w s) ((h i).1 u)
  have h2 : (Q.periodic L M (Q.Generic.ABA.Limit.s 1) (Q.Generic.ABA.Limit.c 1) (τ i) (Complex.I * t)
      (Q.twist (a - π * L + π * L))).RealSolution (q i) := by
    rw [sub_add_cancel, s_one, c_one]; exact (h i).2
  obtain ⟨h3, h4⟩ := hyperbolic.periodic_line (spinBasis V) hyperbolicScale i h1 h2
  rw [s_one, c_one, eta_turn, ← ha] at h4
  rw [eta_turn, ← ha] at h3
  refine ⟨fun u => sector_of_full _ (per_res _ _ _ M) (rot V) i ?_, h4⟩
  rw [spin_rot]
  exact h3 u

/-- The open chain: the vectors Vψ_i at π - t with the ratios -a, -g of the end fields. -/
theorem fixed_open (h : Fixed false L M t a g V τ q) :
    Fixed false L M (π - t) (-a) (-g) (rot V) (fun i => openEigen (τ i)) fun i => reflectOpen 1 (q i) := by
  intro i
  have h1 : ∀ u, (spinMatrix (opFull (List.finRange L) 1 (Complex.I * t)
      (Q.Generic.ABA.Limit.Negative.coefficient 1 (Complex.I * t) a)
      (Q.Generic.ABA.Limit.Negative.coefficient 1 (Complex.I * t) g) u)).mulVec
      (liftVector (spinBasis V i)).ofLp = τ i u • (liftVector (spinBasis V i)).ofLp := fun u => by
    rw [ratio_one, ratio_one]
    exact lift_eigenvalue _ (fun N => Q.Generic.ABA.Open.transfer N (List.finRange L) (Complex.I * t) 0
      (Q.Generic.ABA.Open.ratio t a) (Q.Generic.ABA.Open.ratio t g) u) (fun N w s => op_res _ _ _ _ N w s) ((h i).1 u)
  have h2 : (Q.openEnds L M (Q.Generic.ABA.Limit.s 1) (Q.Generic.ABA.Limit.c 1) (τ i) (Complex.I * t) a g).RealSolution
      (q i) := by
    rw [s_one, c_one]; exact (h i).2
  obtain ⟨h3, h4⟩ := hyperbolic.open_line (spinBasis V) hyperbolicScale i (Or.inr rfl) h1 h2
  rw [s_one, c_one, eta_turn] at h4
  rw [eta_turn, ratio_one, ratio_one] at h3
  refine ⟨fun u => sector_of_full _ (op_res _ _ _ _ M) (rot V) i ?_, h4⟩
  rw [spin_rot]
  exact h3 u

/-- The Baxter polynomial of the rotated periodic chain is a multiple of Q(iπ - w). -/
theorem poly_twisted (q : Fin (M+1) → ℂ) (κ : ℂ) (a g a' g' : ℝ) (w : ℂ) :
    Bax.poly Complex.sinh Complex.cosh (reflectPer 1 κ q) (ends true a' g') w =
      κ * Bax.poly Complex.sinh Complex.cosh q (ends true a g) (π * Complex.I - w) := by
  have h := congrFun (hyperbolic.eval_per 0 κ q (fun _ => 0) (fun _ => 0) 0 0 1 1) w
  rw [s_one, c_one] at h
  exact h

/-- The Baxter polynomial of the rotated open chain is Q(iπ - w). -/
theorem poly_open (q : Fin (M+1) → ℂ) (a g a' g' : ℝ) (w : ℂ) :
    Bax.poly Complex.sinh Complex.cosh (reflectOpen 1 q) (ends false a' g') w =
      1 * Bax.poly Complex.sinh Complex.cosh q (ends false a g) (π * Complex.I - w) := by
  have h := congrFun (hyperbolic.eval_open 0 q (fun _ => 0) (fun _ => 0) 0 0 0 0 0 0) w
  rw [s_one, c_one] at h
  exact h
end One

/-! ### The energies -/

section Energy
open XXZ.AnnalsGibbs.Q.Generic (spinBasis)
open XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative (turned turned_reduced twist_phase)
open XXZ.AnnalsGibbs.Gibbs.Bond (phase SectorBasis)
open XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX (signChange diagonalValue)

/-- The Hamiltonian depends on the twist through e^{iφ} only, and for open ends not at all. -/
theorem reduced_congr (Δ g k : ℝ) {φ ψ : ℝ} (per : Bool) (L : ℕ) (h : per = true → phase φ = phase ψ) :
    Gibbs.Bond.reduced Δ g k φ per L = Gibbs.Bond.reduced Δ g k ψ per L := by
  have h1 : Gibbs.Bond.endEnergy 1 g k Δ φ per L = Gibbs.Bond.endEnergy 1 g k Δ ψ per L := by
    unfold Gibbs.Bond.endEnergy
    split_ifs with h2 h3
    · unfold Gibbs.Bond.interactionEnergy
      rw [h h3]
    · rfl
    · rfl
  unfold Gibbs.Bond.reduced Gibbs.Bond.dimensionless Gibbs.Bond.hamiltonian
  rw [h1]

/-- The mean of -H_{-Δ} in the rotated vectors is that of H_Δ in the original ones, with the opposite sign. -/
theorem diag_turned {L M : ℕ} {ι : Type} [Fintype ι] (B : SectorBasis ι L M) (Δ g k φ : ℝ) (per : Bool) (i : ι) :
    diagonalValue (turned B) (Gibbs.Bond.reduced (-Δ) (-g) (-k) φ per L) i =
      -diagonalValue B (Gibbs.Bond.reduced Δ g k (φ + π * L) per L) i := by
  have h := (signChange L M).diagonal B (Gibbs.Bond.reduced Δ g k (φ + π * L) per L) i
  have h1 : (signChange L M).op (Gibbs.Bond.reduced Δ g k (φ + π * L) per L) = -Gibbs.Bond.reduced (-Δ) (-g) (-k) φ per L :=
    turned_reduced Δ g k φ per L
  rw [h1] at h
  rw [← h]
  change _ = -diagonalValue (turned B) (-Gibbs.Bond.reduced (-Δ) (-g) (-k) φ per L) i
  unfold diagonalValue
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_neg]

theorem phase_of_twist {φ ψ : ℝ} (h : Q.twist φ = Q.twist ψ) : phase φ = phase ψ := by
  rw [twist_phase, twist_phase] at h
  exact star_injective h
end Energy

/-! ### Frames -/

/-- The frames G at the angle t and G' at π - t are related by the rotation V in the sector N = k of the chain of length L: the
Baxter polynomials are multiples of Q(w) and Q(iπ - w), the energies are E and -E. -/
structure Turn {per : Bool} {t a g t' a' g' : ℝ} (G : General.Frames per t a g) (G' : General.Frames per t' a' g') (L : ℕ)
    (k : Fin (L+1)) : Prop where
  poly : ∀ i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (G'.Q L k i) (ends per a' g') w =
    C * Bax.poly Complex.sinh Complex.cosh (G.Q L k i) (ends per a g) (π * Complex.I - w)
  energy : ∀ i, G'.energy L ⟨k, i⟩ = -G.energy L ⟨k, i⟩

section Frames
open XXZ.AnnalsGibbs.Q.Generic (spinBasis)
open XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative (reflectPer reflectOpen phaseQ phaseQ_ne)
open XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX (diagonalValue)
variable {per : Bool} {t a g t' a' g' : ℝ} {L : ℕ} {k : Fin (L+1)}

theorem Turn.symm {G : General.Frames per t a g} {G' : General.Frames per t' a' g'} (h : Turn G G' L k) : Turn G' G L k where
  poly i := by
    obtain ⟨C, hC, h1⟩ := h.poly i
    refine ⟨C⁻¹, inv_ne_zero hC, fun w => ?_⟩
    rw [h1, sub_sub_cancel, inv_mul_cancel_left₀ hC]
  energy i := by rw [h.energy, neg_neg]

/-- 02_spectrum.tex:268-284 for open ends: a frame at the angle π - t with the ratios -a, -g. -/
theorem turn_open (G : General.Frames false t a g) (ht : t' = π - t) (ha : a' = -a) (hg : g' = -g) :
    ∃ G' : General.Frames false t' a' g', ∀ L k, Turn G G' L k := by
  subst ht ha hg
  refine ⟨⟨fun L k => rot (G.V L k), fun L k i => _, fun L k i => reflectOpen 1 (G.Q L k i), fun L k => fixed_open (G.fixed L k)⟩,
    fun L k => ⟨fun i => ⟨1, one_ne_zero, fun w => poly_open _ _ _ _ _ w⟩, fun i => ?_⟩⟩
  change (diagonalValue (spinBasis (rot (G.V L k))) (Gibbs.Bond.reduced (Real.cos (π - t)) (-a) (-g) 0 false L) i).re =
    -(diagonalValue (spinBasis (G.V L k)) (Gibbs.Bond.reduced (Real.cos t) a g 0 false L) i).re
  rw [spin_rot, Real.cos_pi_sub, reduced_congr (-Real.cos t) (-a) (-g) (φ := 0) (ψ := 0 - π * L) false L (by simp), diag_turned,
    sub_add_cancel, Complex.neg_re]

/-- 02_spectrum.tex:268-284 for periodic ends.  The twist of the transformed chain is a - πL modulo 2π; the frame with the twist
a' is related to G at all lengths L with a' = a - πL modulo 2π. -/
theorem turn_twisted (G : General.Frames true t a 0) (ht : t' = π - t) (a' : ℝ) : ∃ G' : General.Frames true t' a' 0,
    ∀ L : ℕ, Q.twist a' = Q.twist (a - π * L) → ∀ k, Turn G G' L k := by
  subst ht
  have h : ∀ (L : ℕ) (k : Fin (L+1)), ∃ (V : Frame L k) (F : Values L k) (q : Coeff L k),
      Fixed true L k (π - t) a' 0 V F q ∧ (Q.twist a' = Q.twist (a - π * L) → V = rot (G.V L k) ∧
        q = fun i => reflectPer 1 (phaseQ (π * Complex.I) k) (G.Q L k i)) := by
    intro L k
    by_cases e : Q.twist a' = Q.twist (a - π * L)
    · exact ⟨_, _, _, fixed_twisted (G.fixed L k) 0 e, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨P⟩ := General.fixed_frames true (π - t) a' 0
      exact ⟨_, _, _, P.fixed L k, fun h => (e h).elim⟩
  choose V F q h1 h2 using h
  refine ⟨⟨V, F, q, h1⟩, fun L e k => ⟨fun i => ⟨_, phaseQ_ne (π * Complex.I) k, fun w => ?_⟩, fun i => ?_⟩⟩
  · change Bax.poly _ _ (q L k i) _ _ = _
    rw [(h2 L k e).2]
    exact poly_twisted _ _ _ _ _ _ w
  · change (diagonalValue (spinBasis (V L k)) (Gibbs.Bond.reduced (Real.cos (π - t)) 0 0 a' true L) i).re =
      -(diagonalValue (spinBasis (G.V L k)) (Gibbs.Bond.reduced (Real.cos t) 0 0 a true L) i).re
    have h3 := diag_turned (spinBasis (G.V L k)) (Real.cos t) 0 0 (a - π * L) true i
    rw [neg_zero, sub_add_cancel] at h3
    rw [(h2 L k e).1, spin_rot, Real.cos_pi_sub, reduced_congr (-Real.cos t) 0 0 true L (fun _ => phase_of_twist e), h3,
      Complex.neg_re]
end Frames

/-! ### The root measures -/

/-- ζ ↦ -1/ζ on the sphere of the points ζ = e^w: the map w ↦ iπ - w. -/
def turnS : C(OnePoint ℂ, OnePoint ℂ) := negS.comp Ang.invS

theorem turnS_toSph (q : Cyl) : turnS (toSph q) = toSph (shiftCyl (negCyl q)) := by
  have h : ∀ q : Cyl, toSph q = zeta (conjCyl q) := fun q => by rw [toSph_zeta, Lim.zeta_conj]
  rw [h, h]
  change negS (Ang.invS (zeta (conjCyl q))) = _
  rw [← zeta_neg, ← zeta_shift]
  congr 1
  rcases q with ⟨θ, x⟩ | b
  · rfl
  · cases b <;> rfl

/-- The factor between Q(iπ - w) and the product over the roots iπ - w_i. -/
def turnC : ℂ ⊕ Bool → ℂ := Sum.elim (fun _ => -1) fun b => Complex.exp (cond b (-1) 1 * (π * Complex.I / 2))

theorem turnC_ne (x : ℂ ⊕ Bool) : turnC x ≠ 0 := by
  rcases x with w | b
  · exact neg_ne_zero.2 one_ne_zero
  · exact Complex.exp_ne_zero _

theorem facP_turn (w : ℂ) (x : ℂ ⊕ Bool) : facP (π * Complex.I - w) x = turnC x * facP w (shiftP (negP x)) := by
  rcases x with v | b
  · change Complex.sinh ((π * Complex.I - w - v) / 2) = -1 * Complex.sinh ((w - (-v + (π : ℝ) * Complex.I)) / 2)
    rw [neg_one_mul, ← Complex.sinh_neg]
    congr 1
    ring
  · change Complex.exp _ = Complex.exp _ * Complex.exp _
    rw [← Complex.exp_add]
    congr 1
    cases b <;> simp <;> ring

theorem Qplane_turn {n : ℕ} (r : Fin n → ℂ ⊕ Bool) (w : ℂ) :
    Qplane r (π * Complex.I - w) = (∏ i, turnC (r i)) * Qplane (shiftP ∘ negP ∘ r) w := by
  unfold Qplane
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => facP_turn w (r i)

section Loss
variable {per : Bool} {t a g t' a' g' : ℝ} {L : ℕ} {k : Fin (L+1)} {G : General.Frames per t a g}
  {G' : General.Frames per t' a' g'}

/-- The root measure of the rotated chain is the image under w ↦ iπ - w. -/
theorem Turn.roots (h : Turn G G' L k) (hL : 0 < L) (i : XXZ.Sector L k) :
    Absolute.roots G' ⟨L, k, i⟩ = (Absolute.roots G ⟨L, k, i⟩).map turnS := by
  have hs := fixed_solves (G.fixed L k) i
  obtain ⟨r, C, hC, h1⟩ := Bax.roots_plane (ends per a g) hs.ne
  obtain ⟨C', hC', h2⟩ := h.poly i
  have h3 := roots_eq G (y := ⟨L, k, i⟩) hL (r := r) ⟨C, hC, h1⟩
  have hr : (ends per a' g').r = (ends per a g).r := by cases per <;> rfl
  have h4 : ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (G'.Q L k i) (ends per a' g') w =
      C * Qplane (shiftP ∘ negP ∘ r) w := ⟨C' * (C * ∏ i, turnC (r i)),
    mul_ne_zero hC' (mul_ne_zero hC (Finset.prod_ne_zero_iff.2 fun i _ => turnC_ne _)), fun w => by
      rw [h2, h1, Qplane_turn]; ring⟩
  apply Subtype.ext
  have h5 : (Absolute.roots G' ⟨L, k, i⟩ : Measure (OnePoint ℂ)) =
      (rootM ((ends per a g).r * L) (cylP ∘ shiftP ∘ negP ∘ r)).map toSph := by
    cases per <;> exact roots_eq G' (y := ⟨L, k, i⟩) hL h4
  have h6 : (cylP ∘ shiftP ∘ negP ∘ r) = (shiftCyl ∘ negCyl) ∘ (cylP ∘ r) := funext fun j => by
    change cylP (shiftP (negP (r j))) = shiftCyl (negCyl (cylP (r j)))
    rw [cylP_shift, cylP_neg]
  have h7 : Measurable (shiftCyl ∘ negCyl) := meas_shiftCyl.comp meas_negCyl
  change (Absolute.roots G' ⟨L, k, i⟩ : Measure (OnePoint ℂ)) = (Absolute.roots G ⟨L, k, i⟩ : Measure (OnePoint ℂ)).map turnS
  rw [h5, h3, h6, ← rootM_map _ _ h7, Measure.map_map toSph_meas h7, Measure.map_map turnS.continuous.measurable toSph_meas]
  congr 1
  funext q
  exact (turnS_toSph q).symm

open scoped Classical in
/-- The Gibbs law of the sector at b for G' is that at -b for G, with the root measures mapped by w ↦ iπ - w. -/
theorem Turn.loss (h : Turn G G' L k) (hL : 0 < L) (b : ℝ) (U : Set (FiniteMeasure (OnePoint ℂ))) :
    sectorLoss G' b (Absolute.roots G' ⁻¹' U) L k =
      sectorLoss G (-b) (Absolute.roots G ⁻¹' ((fun ρ => ρ.map turnS) ⁻¹' U)) L k := by
  have h1 : (fun j => -b * G'.energy L ⟨k, j⟩) = fun j => - -b * G.energy L ⟨k, j⟩ := by
    funext j; rw [h.energy]; ring
  unfold sectorLoss
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (⟨L, k, i⟩ : Sigma Index) ∈ Absolute.roots G' ⁻¹' U ↔
      (⟨L, k, i⟩ : Sigma Index) ∈ Absolute.roots G ⁻¹' ((fun ρ => ρ.map turnS) ⁻¹' U) := by
    rw [mem_preimage, h.roots hL i]; rfl
  rw [h1]
  exact if_congr h2 rfl rfl
end Loss

#print axioms fixed_twisted
#print axioms fixed_open
#print axioms turn_open
#print axioms turn_twisted
#print axioms Turn.roots
#print axioms Turn.loss
end XXZ.AnnalsGibbs.TBA.Bridge.Rows
end
