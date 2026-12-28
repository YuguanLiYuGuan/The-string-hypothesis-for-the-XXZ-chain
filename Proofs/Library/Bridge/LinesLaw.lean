import Bridge.LinesBasis
import Bridge.Actual

/-!
From the frames of StringsIX to the laws and the roots of the statement files, |Δ| < 1.

- `roots_eq`: the measure `Opp.Absolute.roots` of an eigenvector is the root measure (1.3) of its roots on the sphere, with the
  ends Re w = ±∞ at the points ∞ and 0.
- `converge_of`: convergence of these measures on the sphere in probability gives `Regime.RootsConverge`, the assertion (i).
- `loss_eq`: the probability of a set of root measures under the law `JointBasis.sector` is the loss `miss` of StringsIX.
- `sector_converge`: if the root measures of all frames converge to σ for the laws with M_L/L → ν (`Vanishes`), the roots of every
  joint eigenbasis converge for the laws `sector` of every sequence M_n with M_n/(n+2) → ν.
- `Rule`: the joint eigenbases and polynomials that are admitted, either all of them (`anyRule`) or those of the prescription of
  02_spectrum.tex, l. 197-211 (`presetRule`).  There are admitted bases for every chain (`Rule.exists_admits`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal NNReal Matrix XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection

namespace XXZ.AnnalsGibbs.TBA.Bridge.Lines
open Main Q.Generic
open Gibbs.Bond.FlipIX (V F V_sq F_sq rotate_eigen reversed_count)
open Complex (I)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed passes Point PotentialIdentity projectedKernel rootMeasure
  onSphere coordinate infinity origin)
open StringsIX.Resonance.Opp.General (Frames)
open StringsIX.Resonance.Opp.Absolute (roots miss Represents sectorLoss sectorLoss_unit)
open StringsIX.Segment.Plane (Index)
open StringsIX.Ensemble (Vanishes)
open Axis (Cyl)

/-! ### The root measure on the sphere -/

/-- The coordinate e^x of a root x, with the ends Re x = +∞ (`true`) at ∞ and Re x = -∞ (`false`) at 0. -/
def point : ℂ ⊕ Bool → Point := Sum.elim (fun x => Sum.inl (Complex.exp x)) fun a => if a then infinity else origin

/-- The root measure (1.3), (dL)⁻¹Σ_i δ_{r_i}, on the sphere. -/
def sphereM (d L : ℕ) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) : FiniteMeasure (OnePoint ℂ) :=
  onSphere (rootMeasure d L fun i => point (r i)) (Inversion.Reorder.Fusion.Selection.rootMeasure_finite d L _)

theorem facP_ne {w : ℂ} {m : ℕ} {r : Fin m → ℂ ⊕ Bool} (h : Lim.Qplane r w ≠ 0) (i : Fin m) : Lim.facP w (r i) ≠ 0 :=
  Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)

/-- log|φ(w-r)| is the kernel of the logarithmic potential on the sphere up to a constant. -/
theorem log_facP (w : ℂ) (y : ℂ ⊕ Bool) : Real.log ‖Lim.facP w y‖ =
    projectedKernel id w (point y) + Sum.elim Inversion.Reorder.Fusion.Selection.source (fun _ => 0) y := by
  rcases y with x | a
  · change Real.log ‖Complex.sinh ((w - x) / 2)‖ = projectedKernel id w (Inversion.Reorder.Fusion.Selection.project id x) + _
    rw [Inversion.Reorder.Fusion.Selection.project_eval]
    change _ = Inversion.Reorder.Fusion.Selection.kernel w x + Inversion.Reorder.Fusion.Selection.source x
    unfold Inversion.Reorder.Fusion.Selection.kernel
    ring
  · change Real.log ‖Complex.exp (cond a (-1) 1 * (w / 2))‖ = _ + 0
    rw [Complex.norm_exp, Real.log_exp, add_zero]
    cases a
    · change _ = projectedKernel id w origin
      rw [Inversion.Reorder.Fusion.Selection.project_zero]
      simp
    · change _ = projectedKernel id w infinity
      rw [Inversion.Reorder.Fusion.Selection.project_infinity]
      simp

instance pointSingleton : MeasurableSingletonClass Point := ⟨by
  rintro (z | z)
  · have hz : MeasurableSet (Sum.inl '' ({z} : Set ℂ) : Set Point) := measurableSet_inl_image.2 (measurableSet_singleton _)
    simpa only [Set.image_singleton] using hz
  · have hz : MeasurableSet (Sum.inr '' ({z} : Set Unit) : Set Point) := measurableSet_inr_image.2 (measurableSet_singleton _)
    simpa only [Set.image_singleton] using hz⟩

/-- The root measure of the statement files is a root measure of Q in the sense of StringsIX. -/
theorem potential_of {d L k m : ℕ} (hd : 0 < d) (hL : 0 < L) (hm : m = d * k) {r : Fin m → ℂ ⊕ Bool} {Q : ℂ → ℂ} {C : ℂ}
    (hC : C ≠ 0) (h : ∀ w, Q w = C * Lim.Qplane r w) :
    PotentialIdentity L k d Q (projectedKernel id) (rootMeasure d L fun i => point (r i)) := by
  refine ⟨Inversion.Reorder.Fusion.Selection.rootMeasure_finite d L _, Inversion.Reorder.Fusion.Selection.rootMeasure_mass _ hd hL
    (by rw [Fintype.card_fin, hm]), -(((d:ℝ)*L)⁻¹ * (Real.log ‖C‖ +
      ∑ i, Sum.elim Inversion.Reorder.Fusion.Selection.source (fun _ => 0) (r i))), fun w hw => ?_⟩
  rw [h] at hw ⊢
  have h1 := right_ne_zero_of_mul hw
  rw [Inversion.Reorder.Fusion.Selection.rootMeasure_integral, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hC)
    (norm_ne_zero_iff.2 h1)]
  unfold Lim.Qplane at h1 ⊢
  rw [Inversion.Reorder.Fusion.Selection.log_prod_norm (fun i => Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ i)),
    Finset.sum_congr rfl fun i _ => log_facP w (r i), Finset.sum_add_distrib]
  ring

/-- **The limit object of StringsIX for the roots r**: if Q has the roots r, then `Absolute.roots` is the root measure of r. -/
theorem roots_eq {per : Bool} {t a g : ℝ} (G : Frames per t a g) (y : Sigma Index) (hL : 0 < y.1) {m : ℕ}
    (hm : m = passes per * y.2.1) {r : Fin m → ℂ ⊕ Bool} {C : ℂ} (hC : C ≠ 0)
    (h : ∀ w, G.qSample y w = C * Lim.Qplane r w) : roots G y = sphereM (passes per) y.1 r := by
  have hd : 0 < passes per := by cases per <;> decide
  obtain ⟨μ, -, hp, h1⟩ := StringsIX.Resonance.Opp.Absolute.represents_roots (G := G) hL
  have hq := potential_of hd hL hm hC h
  have hn : G.qSample y ≠ 0 := (G.fixed y.1 y.2.1 y.2.2).2.1
  have he := Inversion.Reorder.Fusion.Selection.Joint.Laplace.hyperbolic_formula.log_unique (c := 0) hp hq
    (G.q_analytic y) hn (G.q_analytic y) hn rfl (Eventually.of_forall fun _ => (add_zero _).symm)
  rw [← h1]
  subst he
  rfl

/-! ### From the sphere to ℂ/2πiℤ -/

/-- The point e^x of the sphere. -/
def expS (x : ℂ) : OnePoint ℂ := (Complex.exp x : ℂ)

theorem expS_cont : Continuous expS := OnePoint.continuous_coe.comp Complex.continuous_exp

theorem expS_open : IsOpenMap expS := OnePoint.isOpenEmbedding_coe.isOpenMap.comp Complex.isOpenMap_exp

theorem expS_fib {α : ℝ} (x y : ℂ) (h : expS x = expS y) : ∃ k : ℤ, y = x + k * (hyperbolic α).p := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h).symm
  refine ⟨k, hk.trans ?_⟩
  rw [Regime.hyp_p]
  push_cast
  ring

theorem expS_coP (x : ℂ) : Rows.toSph (Regime.coP x) = expS x := by
  change ((((Real.exp x.re : ℝ) : ℂ) * (AddCircle.toCircle ((x.im : ℝ) : AddCircle (2*π)) : ℂ) : ℂ) : OnePoint ℂ) = _
  unfold expS
  rw [Ang.toCircle_coe]
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

theorem integral_sphereM (d L : ℕ) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) (f : C(OnePoint ℂ, ℝ)) :
    ∫ q, f q ∂(sphereM d L r : Measure (OnePoint ℂ)) = ((d * L : ℕ) : ℝ)⁻¹ * ∑ i, f (coordinate (point (r i))) := by
  change ∫ q, f q ∂((rootMeasure d L fun i => point (r i)).map coordinate) = _
  rw [integral_map_equiv, Inversion.Reorder.Fusion.Selection.rootMeasure_integral]
  push_cast
  rfl

/-- Convergence in probability of the root measures on the sphere gives (1.6), without loss of mass to infinity. -/
theorem converge_of {α : ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e₀ : Bdry} {m : ∀ n, Ω n → ℕ}
    {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} {σ : FiniteMeasure (OnePoint ℂ)} {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hσ : (σ : Measure (OnePoint ℂ)) = μ.map expS)
    (h : ∀ U ∈ 𝓝 σ, Tendsto (fun n => P n {ω | sphereM e₀.r (n+2) (w n ω) ∉ U}) atTop (𝓝 0)) :
    (hyperbolic α).RootsConverge P e₀ w μ := by
  refine Regime.rootsConverge_of (R := hyperbolic α) (S := OnePoint ℂ) expS_cont expS_open expS_fib
    (ξ := fun y => coordinate (point y)) (fun _ => rfl) (fun a x hx => ?_) fun f ε hε => ?_
  · cases a
    · exact Complex.exp_ne_zero x (OnePoint.coe_injective hx).symm
    · exact OnePoint.infty_ne_coe _ hx
  · let F := BoundedContinuousFunction.mkOfCompact f
    let I : FiniteMeasure (OnePoint ℂ) → ℝ := fun κ => ∫ q, f q ∂(κ : Measure (OnePoint ℂ))
    have hI : Continuous I := FiniteMeasure.continuous_integral_boundedContinuousFunction F
    have hU : {κ | |I κ - I σ| < ε} ∈ 𝓝 σ := by
      refine (isOpen_lt ((hI.sub continuous_const).abs) continuous_const).mem_nhds ?_
      change |I σ - I σ| < ε
      rw [sub_self, abs_zero]
      exact hε
    refine (h _ hU).congr fun n => ?_
    congr 1
    ext ω
    change ¬ |I _ - I σ| < ε ↔ _
    have e1 : I σ = ∫ x, f (expS x) ∂μ := by
      change ∫ q, f q ∂(σ : Measure (OnePoint ℂ)) = _
      rw [hσ, integral_map expS_cont.aemeasurable f.continuous.aestronglyMeasurable]
    have e2 : I (sphereM e₀.r (n+2) (w n ω)) = _ := integral_sphereM _ _ _ f
    rw [not_lt, e1, e2]
    rfl

/-! ### The laws -/

section Loss
variable {J h' α b z : ℝ} {neg : Bool} {e : Boundary} {n : ℕ}

theorem unit_one (d : Boundary) : d.unit 1 = d := by cases d <;> simp [Boundary.unit]

/-- The energy of a frame vector of StringsIX is the energy of the eigenvector, with the sign of the conjugation. -/
theorem energy_eq (hJ : J ≠ 0) (B : JointBasis J h' (turn neg (Real.cos (π*α))) e n)
    {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool} {M : ℕ} (hM : M ≤ n+2)
    {σ : Sector (n+2) (min M (n+2-M)) ≃ {i // B.M i = M}} {V : Frame (n+2) (min M (n+2-M))}
    {q : Coeff (n+2) (min M (n+2-M))} (h : Matches B r M σ V q) {c : Boundary} (hc : Same ((e.conv J neg fun _ => M).at (n+2)) c)
    (G : Frames c.per (π*α) c.fst c.snd) {hk : min M (n+2-M) < n+2+1} (e1 : G.V (n+2) ⟨min M (n+2-M), hk⟩ = V)
    (s : Sector (n+2) (min M (n+2-M))) : G.energy (n+2) ⟨⟨min M (n+2-M), hk⟩, s⟩ = turn neg (B.E (σ s)) := by
  have hs := turned_supp (M := M) (fun τ ht => (basis_supp B (σ s) τ ht).trans (σ s).2) hM neg
  have h1 : (Gibbs.Bond.liftVector (spinBasis (G.V (n+2) ⟨min M (n+2-M), hk⟩) s)).ofLp =
      turned neg (decide (n+2 < 2*M)) (B.ψ (σ s)) := lift_frame hs (by rw [e1]; exact (h s).1)
  have h2 := boldH_turned (neg := neg) (M := fun _ => M) hJ (B.energy (σ s))
  rw [hc.ham, boldH_sel one_ne_zero, unit_one] at h2
  change (star (Gibbs.Bond.liftVector (spinBasis (G.V (n+2) ⟨min M (n+2-M), hk⟩) s)).ofLp ⬝ᵥ Gibbs.Bond.reduced (Real.cos (π*α))
    (if c.per then 0 else c.fst) (if c.per then 0 else c.snd) (if c.per then c.fst else 0) c.per (n+2) *ᵥ
      (Gibbs.Bond.liftVector (spinBasis (G.V (n+2) ⟨min M (n+2-M), hk⟩) s)).ofLp).re = _
  rw [h1, h2, dotProduct_smul, turned_inner, B.orth, ite_eq_left rfl]
  simp

/-- The limit object of StringsIX for a frame vector is the root measure of the roots r_i. -/
theorem roots_frame (B : JointBasis J h' (turn neg (Real.cos (π*α))) e n) {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool}
    {M : ℕ} {σ : Sector (n+2) (min M (n+2-M)) ≃ {i // B.M i = M}} {V : Frame (n+2) (min M (n+2-M))}
    {q : Coeff (n+2) (min M (n+2-M))} (h : Matches B r M σ V q) {c : Boundary} (hc : Same ((e.conv J neg fun _ => M).at (n+2)) c)
    (G : Frames c.per (π*α) c.fst c.snd) {hk : min M (n+2-M) < n+2+1} (e3 : G.Q (n+2) ⟨min M (n+2-M), hk⟩ = q)
    (s : Sector (n+2) (min M (n+2-M))) :
    roots G ⟨n+2, ⟨min M (n+2-M), hk⟩, s⟩ = sphereM e.r (n+2) (r (σ s)) := by
  obtain ⟨-, C, hC, hQ⟩ := h s
  have hp : passes c.per = e.r := by
    rw [← conv_at_r J neg (fun _ => M) e (n+2), hc.r_eq]
    cases c <;> rfl
  have hm : e.r * B.minority (σ s) = passes c.per * min M (n+2-M) := by
    rw [hp]
    unfold JointBasis.minority
    rw [(σ s).2]
  rw [roots_eq G ⟨n+2, ⟨min M (n+2-M), hk⟩, s⟩ (Nat.succ_pos _) hm hC (r := r (σ s)) fun w => ?_, hp]
  change (Inversion.Reorder.Fusion.Selection.equation c.per (n+2) (min M (n+2-M)) (π*α) c.fst c.snd
    (G.F (n+2) ⟨min M (n+2-M), hk⟩ s)).eval (G.Q (n+2) ⟨min M (n+2-M), hk⟩ s) w = _
  rw [sel_eval, ← hc.poly, e3, hQ, ← Regime.Qplane_eq]

open Classical in
/-- **The laws of the two formulations.**  The probability that the root measure is not in U, for the Gibbs law conditioned on
N = M at the parameter ±b of (1.2), is the loss of StringsIX for the transformed chain at b. -/
theorem loss_eq (hJ : J ≠ 0) (B : JointBasis J h' (turn neg (Real.cos (π*α))) e n) {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool}
    {M : ℕ} (hM : M ≤ n+2) {σ : Sector (n+2) (min M (n+2-M)) ≃ {i // B.M i = M}} {V : Frame (n+2) (min M (n+2-M))}
    {q : Coeff (n+2) (min M (n+2-M))} (h : Matches B r M σ V q) {c : Boundary} (hc : Same ((e.conv J neg fun _ => M).at (n+2)) c)
    (G : Frames c.per (π*α) c.fst c.snd) {hk : min M (n+2-M) < n+2+1} (e1 : G.V (n+2) ⟨min M (n+2-M), hk⟩ = V)
    (e3 : G.Q (n+2) ⟨min M (n+2-M), hk⟩ = q) (U : Set (FiniteMeasure (OnePoint ℂ))) :
    miss G b U (n+2) ⟨min M (n+2-M), hk⟩ = (B.sector (turn neg b) z M).real {i | sphereM e.r (n+2) (r i) ∉ U} := by
  have hw : ∀ s, -b * G.energy (n+2) ⟨⟨min M (n+2-M), hk⟩, s⟩ = -(turn neg b) * B.E (σ s) := fun s => by
    rw [energy_eq hJ B hM h hc G e1 s]
    cases neg <;> simp [turn]
  have hsum : ∀ F : Spins (n+2) → ℝ, ∑ i ∈ Chain.sec B.toLib M, F i = ∑ s, F (σ s) := fun F => by
    rw [Finset.sum_subtype (Chain.sec B.toLib M) (p := fun i => B.M i = M) (fun i => Chain.mem_sec B.toLib) F]
    exact (Equiv.sum_comp σ fun i => F i.1).symm
  rw [B.sector_eq, Chain.secLaw_real]
  unfold Chain.secZ Chain.wsum
  rw [Finset.sum_filter, hsum, hsum, Finset.sum_div]
  change (∑ s : Sector (n+2) (min M (n+2-M)), if roots G ⟨n+2, ⟨min M (n+2-M), hk⟩, s⟩ ∈ U then 0 else
    Gibbs.boltzmann (fun j : Sector (n+2) (min M (n+2-M)) => -b * G.energy (n+2) ⟨⟨min M (n+2-M), hk⟩, j⟩) s) = _
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [roots_frame B h hc G e3 s]
  unfold Gibbs.boltzmann
  simp only [hw]
  by_cases hU : sphereM e.r (n+2) (r (σ s)) ∈ U
  · rw [ite_eq_left hU, ite_eq_right (fun h1 : (σ s).1 ∈ {i | sphereM e.r (n+2) (r i) ∉ U} => h1 hU), zero_div]
  · rw [ite_eq_right hU, ite_eq_left (show (σ s).1 ∈ {i | sphereM e.r (n+2) (r i) ∉ U} from hU)]
    rfl
end Loss

/-! ### All lengths -/

/-- A rule that admits, for all boundary terms and in all sectors, joint eigenbases V of the transfer matrices with eigenvalue
functions f and real Baxter polynomials q, where the twist counts modulo 2π. -/
structure Rule (t : ℝ) where
  Ok : Boundary → ∀ L k : ℕ, Frame L k → Values L k → Coeff L k → Prop
  fixed : ∀ {d : Boundary} {L k : ℕ} {V : Frame L k} {f : Values L k} {q : Coeff L k}, Ok d L k V f q →
    Fixed d.per L k t d.fst d.snd V f q
  exist : ∀ (d : Boundary) (L : ℕ) (k : Fin (L+1)), ∃ (V : Frame L k) (f : Values L k) (q : Coeff L k), Ok d L k V f q
  same : ∀ {d c : Boundary} {L k : ℕ} {V : Frame L k} {f : Values L k} {q : Coeff L k}, Same d c → Ok d L k V f q → Ok c L k V f q

section All
variable {J h' α b ν : ℝ} {neg : Bool} {e : Boundary}

/-- For every M ≤ L the eigenvectors ψ_i with M_i = M, transformed to min(M, L-M) down spins, and their roots r_i are admitted by
the rule R. -/
def Rule.Admits (R : Rule (π*α)) {n : ℕ} (B : JointBasis J h' (turn neg (Real.cos (π*α))) e n)
    (r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool) : Prop :=
  ∀ M ≤ n+2, ∃ (σ : Sector (n+2) (min M (n+2-M)) ≃ {i // B.M i = M}) (V : Frame (n+2) (min M (n+2-M)))
    (f : Values (n+2) (min M (n+2-M))) (q : Coeff (n+2) (min M (n+2-M))),
    R.Ok ((e.conv J neg fun _ => M).at (n+2)) (n+2) (min M (n+2-M)) V f q ∧ Matches B r M σ V q

/-- For all frames admitted by the rule R, all boundary terms and all sequences of sectors with M_L/L → ν the root measures lie in
U with probability tending to 1. -/
def Rule.Tends {t : ℝ} (R : Rule t) (ν b : ℝ) (U : Set (FiniteMeasure (OnePoint ℂ))) : Prop :=
  ∀ (d : Boundary) (G : Frames d.per t d.fst d.snd), (∀ L (k : Fin (L+1)), R.Ok d L k (G.V L k) (G.F L k) (G.Q L k)) →
    Vanishes ν (miss G b U)

/-- **The laws conditioned on N = M_L**, for every sequence M_L ≤ L with M_L/L → ν ≤ 1/2, both signs of the anisotropy and all
real boundary terms. -/
theorem sector_vanish (hJ : J ≠ 0) {R : Rule (π*α)} {U : Set (FiniteMeasure (OnePoint ℂ))} (hU : R.Tends ν b U)
    (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π*α))) e n) {r : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hB : ∀ n, R.Admits (B n) (r n)) (hν : ν ≤ 1/2) {M : ℕ → ℕ} (hM : ∀ n, M n ≤ n+2)
    (hM2 : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) (z : ℝ) :
    Tendsto (fun n => (B n).sector (turn neg b) z (M n) {i | sphereM e.r (n+2) (r n i) ∉ U}) atTop (𝓝 0) := by
  let P : ℕ → ℝ := fun n => ((B n).sector (turn neg b) z (M n)).real {i | sphereM e.r (n+2) (r n i) ∉ U}
  let cls : ℕ → Bool × Bool := fun n => (decide (n+2 < 2 * M n), decide (Odd (n+2)))
  let c : Bool × Bool → Boundary := fun x => rep J neg e x.1 x.2
  have hc : ∀ n, Same ((e.conv J neg fun _ => M n).at (n+2)) (c (cls n)) := fun n => same_rep J neg (fun _ => M n) e (n+2)
  have pick : ∀ (x : Bool × Bool) (L : ℕ) (k : Fin (L+1)), ∃ (V : Frame L k) (f : Values L k) (q : Coeff L k),
      R.Ok (c x) L k V f q ∧ ∀ n, L = n+2 → k.val = min (M n) (n+2-M n) → cls n = x →
        ∀ G : Frames (c x).per (π*α) (c x).fst (c x).snd, G.V L k = V → G.Q L k = q → miss G b U L k = P n := by
    intro x L k
    by_cases hh : ∃ n, L = n+2 ∧ k.val = min (M n) (n+2-M n) ∧ cls n = x
    · obtain ⟨n, rfl, hk, rfl⟩ := hh
      obtain ⟨k, hk'⟩ := k
      dsimp only at hk
      subst hk
      obtain ⟨σ, V, f, q, h1, h2⟩ := hB n (M n) (hM n)
      refine ⟨V, f, q, R.same (hc n) h1, fun n' hL _ _ G e1 e3 => ?_⟩
      obtain rfl : n = n' := by omega
      exact loss_eq hJ (B n) (hM n) h2 (hc n) G e1 e3 U
    · obtain ⟨V, f, q, h⟩ := R.exist (c x) L k
      exact ⟨V, f, q, h, fun n a1 a2 a3 => (hh ⟨n, a1, a2, a3⟩).elim⟩
  choose V f q h1 h2 using pick
  let G : ∀ x, Frames (c x).per (π*α) (c x).fst (c x).snd := fun x => ⟨V x, f x, q x, fun L k => R.fixed (h1 x L k)⟩
  let M' : ℕ → ℕ := fun L => match L with
    | 0 => 0
    | 1 => 0
    | n+2 => M n
  have hm' : ∀ L, M' L ≤ L := fun L => match L with
    | 0 => le_rfl
    | 1 => Nat.zero_le 1
    | n+2 => hM n
  have ht : Tendsto (fun L => (M' L : ℝ) / L) atTop (𝓝 ν) := (tendsto_add_atTop_iff_nat 2).1 hM2
  let m : (L : ℕ) → Fin (L+1) := fun L => StringsIX.Ensemble.fewer L (M' L)
  have hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν) := StringsIX.Ensemble.minority_limit hν hm' ht
  have hv : ∀ x, Tendsto (fun L => miss (G x) b U L (m L)) atTop (𝓝 0) := fun x => hU (c x) (G x) (h1 x) m hm
  have hs : Tendsto (fun n => ∑ x : Bool × Bool, miss (G x) b U (n+2) (m (n+2))) atTop (𝓝 0) := by
    have h3 := tendsto_finsetSum Finset.univ fun x _ => (tendsto_add_atTop_iff_nat 2).2 (hv x)
    rwa [Finset.sum_const_zero] at h3
  have hP : Tendsto P atTop (𝓝 0) := by
    refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) hs
    have h3 : miss (G (cls n)) b U (n+2) (m (n+2)) = P n := h2 (cls n) (n+2) (m (n+2)) n rfl rfl rfl (G (cls n)) rfl rfl
    rw [← h3]
    exact Finset.single_le_sum (f := fun x => miss (G x) b U (n+2) (m (n+2))) (fun x _ => (sectorLoss_unit (G x) _ _ _ _).1)
      (Finset.mem_univ _)
  have hp : ∀ n, IsProbabilityMeasure ((B n).sector (turn neg b) z (M n)) := fun n => (B n).sector_prob _ _ (hM n)
  have h4 := ENNReal.tendsto_ofReal hP
  rw [ENNReal.ofReal_zero] at h4
  exact h4.congr fun n => ofReal_measureReal

/-- **Theorem A(i) for the laws conditioned on N = M_L.**  If the root measures of all frames admitted by R converge to the image
σ of μ under x ↦ e^x, then the roots of the joint eigenbases converge to μ in the sense of (1.6). -/
theorem sector_converge (hJ : J ≠ 0) {R : Rule (π*α)} {σ : FiniteMeasure (OnePoint ℂ)} {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hσ : (σ : Measure (OnePoint ℂ)) = μ.map expS) (hU : ∀ U ∈ 𝓝 σ, R.Tends ν b U)
    (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π*α))) e n) {r : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hB : ∀ n, R.Admits (B n) (r n)) (hν : ν ≤ 1/2) {M : ℕ → ℕ} (hM : ∀ n, M n ≤ n+2)
    (hM2 : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) (z : ℝ) :
    (hyperbolic α).RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) r μ := by
  refine converge_of hσ fun U h1 => ?_
  rw [e.conv_r J neg M]
  exact sector_vanish hJ (hU U h1) B hB hν hM hM2 z
end All

/-! ### The two rules -/

/-- All joint eigenbases with all real Baxter polynomials of Lemma 2.1. -/
def anyRule (t : ℝ) : Rule t where
  Ok d L k V f q := Fixed d.per L k t d.fst d.snd V f q
  fixed h := h
  exist d L k := by
    obtain ⟨V, f, h⟩ := exists_joint d.per L k t d.fst d.snd
    obtain ⟨q, hq⟩ := h.fixed
    exact ⟨V, f, q, hq⟩
  same h h1 := h.fixed h1

/-- The prescription of 02_spectrum.tex, l. 197-211, at the angle t = pπ/s. -/
def presetRule {t : ℝ} (p : ℕ) {s : ℕ} (hs : 0 < s) (hn : Complex.sinh (Complex.I * t) ≠ 0)
    (hr : ∀ L (k : Fin (L+1)), Inversion.Reorder.Fusion.Selection.Rellich (Sector L k)) : Rule t where
  Ok d L k V f q := Inversion.Reorder.Fusion.Selection.Prescribed d.per L k p s t d.fst d.snd V f q
  fixed h := h.fixed hn
  exist d L k := Inversion.Reorder.Fusion.Selection.prescribe (hr L k) hn hs d.per p d.fst d.snd
  same h h1 := h.prescribed h1

/-- Every joint eigenbasis with roots in the sense of `Roots` is admitted by the first rule. -/
theorem any_admits {J h' α : ℝ} {neg : Bool} {e : Boundary} {n : ℕ} (B : JointBasis J h' (turn neg (Real.cos (π*α))) e n)
    {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool} (hr : Roots B r) : (anyRule (π*α)).Admits B r :=
  fun _ hM => frame_exists B hr hM

/-! ### Existence of the bases and the roots -/

section Exists
variable {α J h' : ℝ} {neg : Bool} {e : Boundary} {n : ℕ}

theorem rvs_rvs (d : Boundary) : d.rvs.rvs = d := by cases d <;> simp [Boundary.rvs]

theorem same_alt_alt (d : Boundary) (L : ℕ) : Same ((d.alt L).alt L) d := by
  cases d
  · refine ⟨L, ?_⟩
    push_cast; ring
  · exact ⟨neg_neg _, neg_neg _⟩

/-- The inverse of `turned`. -/
def back {L : ℕ} (neg rev : Bool) (φ : Spins L → ℂ) : Spins L → ℂ := (if neg then V L else 1) *ᵥ ((if rev then F L else 1) *ᵥ φ)

theorem turned_back {L : ℕ} (neg rev : Bool) (φ : Spins L → ℂ) : turned neg rev (back neg rev φ) = φ := by
  rw [turned_eq, back]
  cases neg <;> cases rev <;> simp [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, V_sq, F_sq]

theorem back_supp {L M : ℕ} {neg : Bool} {φ : Spins L → ℂ} (hM : M ≤ L)
    (hs : ∀ σ, φ σ ≠ 0 → Bethe.numberDown σ = min M (L-M)) (σ : Spins L) (h : back neg (decide (L < 2*M)) φ σ ≠ 0) :
    Bethe.numberDown σ = M := by
  have h1 : ((if decide (L < 2*M) then F L else 1) *ᵥ φ) σ ≠ 0 := by
    unfold back at h
    cases neg
    · simpa using h
    · simp only [ite_true] at h
      rw [Gibbs.Bond.FlipIX.V_action] at h
      exact right_ne_zero_of_mul h
  by_cases hr : L < 2*M
  · simp only [hr, decide_true, ite_true] at h1
    rw [Gibbs.Bond.FlipIX.F_action] at h1
    have h2 := hs _ h1
    have h3 := reversed_count σ
    change Bethe.numberDown (fun j => !σ j) + _ = L at h3
    change Bethe.numberDown (fun j => !σ j) = _ at h2
    omega
  · simp only [hr, decide_false, Bool.false_eq_true, ite_false, Matrix.one_mulVec] at h1
    have h2 := hs _ h1
    omega

/-- An eigenvector of the transformed Hamiltonian gives an eigenvector of the Hamiltonian of the chain. -/
theorem boldH_back (hJ : J ≠ 0) {Δ : ℝ} {M : ℕ → ℕ} {φ : Spins (n+2) → ℂ} {E : ℝ}
    (h : boldH 1 0 Δ ((e.conv J neg M).at (n+2)) n *ᵥ φ = (E:ℂ) • φ) :
    boldH J h' (turn neg Δ) e n *ᵥ back neg (decide (n+2 < 2 * M (n+2-2))) φ =
      ((turn neg E : ℝ) : ℂ) • back neg (decide (n+2 < 2 * M (n+2-2))) φ := by
  rw [conv_at] at h
  have h1 : boldH 1 0 Δ (if neg then (e.unit J).alt (n+2) else e.unit J) n *ᵥ
      ((if decide (n+2 < 2 * M (n+2-2)) then F (n+2) else 1) *ᵥ φ) =
        (E:ℂ) • ((if decide (n+2 < 2 * M (n+2-2)) then F (n+2) else 1) *ᵥ φ) := by
    dsimp only at h
    by_cases hr : n+2 < 2 * M (n+2-2)
    · simp only [hr, decide_true, ite_true] at h ⊢
      have h3 := rotate_eigen (F_sq (n+2)) h
      rwa [boldH_rvs, rvs_rvs] at h3
    · simp only [hr, decide_false, Bool.false_eq_true, ite_false, Matrix.one_mulVec] at h ⊢
      exact h
  rw [boldH_unit hJ]
  unfold back
  cases neg
  · simpa [turn] using h1
  · simp only [ite_true, turn] at h1 ⊢
    have h3 := rotate_eigen (V_sq (n+2)) h1
    rw [boldH_alt, (same_alt_alt _ _).ham, Matrix.neg_mulVec] at h3
    rw [Complex.ofReal_neg, neg_smul, ← h3, neg_neg]

/-- The configurations with M down spins and those with min(M, L-M) down spins. -/
def secE (L M : ℕ) (hM : M ≤ L) : Sector L (min M (L-M)) ≃ {i : Spins L // Bethe.numberDown i = M} :=
  if hr : L < 2*M then
    Equiv.subtypeEquiv ((Step33.WallCount.bits L).trans (flipE L)) fun s => by
      have h5 := reversed_count (Step33.WallCount.bits L s)
      have h6 := numberDown_bits s
      change _ ↔ Bethe.numberDown (fun j => !Step33.WallCount.bits L s j) = M
      change Bethe.numberDown (fun j => !Step33.WallCount.bits L s j) + _ = L at h5
      omega
  else Equiv.subtypeEquiv (Step33.WallCount.bits L) fun s => by
      have h6 := numberDown_bits s
      change _ ↔ Bethe.numberDown (Step33.WallCount.bits L s) = M
      omega

theorem down_le {L : ℕ} (i : Spins L) : Bethe.numberDown i ≤ L := by
  have := reversed_count i
  omega

/-- **Existence.**  For every rule R there are a joint eigenbasis and roots that it admits, for every length, both signs of the
anisotropy and all boundary terms. -/
theorem Rule.exists_admits (R : Rule (π*α)) (hJ : J ≠ 0) (hn : Complex.sinh (I * ((π*α : ℝ) : ℂ)) ≠ 0) (h' : ℝ) (neg : Bool)
    (e : Boundary) (n : ℕ) : ∃ (B : JointBasis J h' (turn neg (Real.cos (π*α))) e n)
      (r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool), R.Admits B r := by
  let c : ℕ → Boundary := fun M => (e.conv J neg fun _ => M).at (n+2)
  choose U f q hq using fun M => R.exist (c M) (n+2) ⟨min M (n+2-M), by omega⟩
  let φ : ∀ M, Sector (n+2) (min M (n+2-M)) → Spins (n+2) → ℂ := fun M s =>
    (Gibbs.Bond.liftVector (spinBasis (U M) s)).ofLp
  have hφ : ∀ M s σ, φ M s σ ≠ 0 → Bethe.numberDown σ = min M (n+2-M) := fun M s σ h => by
    by_contra h1
    apply h
    change (Gibbs.Bond.liftVector (spinBasis (U M) s)) σ = 0
    unfold Gibbs.Bond.liftVector
    exact dite_eq_right h1
  have hrφ : ∀ M s, restr (min M (n+2-M)) (φ M s) = U M s := fun M s => by
    ext x
    refine (lift_spinBasis (U M) s x.val).trans ?_
    rw [dite_eq_left x.property]
  let ix : ∀ i : Spins (n+2), Sector (n+2) (min (Bethe.numberDown i) (n+2-Bethe.numberDown i)) :=
    fun i => (secE (n+2) _ (down_le i)).symm ⟨i, rfl⟩
  let ψ : Spins (n+2) → Spins (n+2) → ℂ := fun i =>
    back neg (decide (n+2 < 2 * Bethe.numberDown i)) (φ (Bethe.numberDown i) (ix i))
  have hsupp : ∀ i σ, ψ i σ ≠ 0 → Bethe.numberDown σ = Bethe.numberDown i := fun i =>
    back_supp (down_le i) (hφ _ _)
  have hψ : ∀ (M : ℕ) (hM : M ≤ n+2) (s : Sector (n+2) (min M (n+2-M))),
      ψ (secE (n+2) M hM s).1 = back neg (decide (n+2 < 2*M)) (φ M s) := fun M hM s => by
    obtain ⟨i, hi⟩ : ∃ i, i = secE (n+2) M hM s := ⟨_, rfl⟩
    rw [← hi]
    obtain ⟨i, rfl⟩ := i
    have h1 : ix i = s := (Equiv.symm_apply_eq _).2 hi
    change back neg _ (φ _ (ix i)) = _
    rw [h1]
  have hE : ∀ i, ∃ E : ℝ, boldH 1 0 (Real.cos (π*α)) (c (Bethe.numberDown i)) n *ᵥ φ (Bethe.numberDown i) (ix i) =
      (E:ℂ) • φ (Bethe.numberDown i) (ix i) := fun i => by
    obtain ⟨E, h1⟩ := frame_energy (Nat.le_add_left 2 n) hn (R.fixed (hq (Bethe.numberDown i))) (ix i)
    refine ⟨E, ?_⟩
    rw [boldH_sel one_ne_zero, unit_one]
    exact h1
  choose E hE using hE
  have horth : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0 := by
    intro i j
    by_cases h : Bethe.numberDown i = Bethe.numberDown j
    · obtain ⟨s, hs⟩ : ∃ s, secE (n+2) (Bethe.numberDown i) (down_le i) s = ⟨j, h.symm⟩ :=
        ⟨_, Equiv.apply_symm_apply _ _⟩
      obtain ⟨s', hs'⟩ : ∃ s, secE (n+2) (Bethe.numberDown i) (down_le i) s = ⟨i, rfl⟩ := ⟨_, Equiv.apply_symm_apply _ _⟩
      have e1 : ψ j = back neg (decide (n+2 < 2 * Bethe.numberDown i)) (φ (Bethe.numberDown i) s) := by
        rw [← hψ _ (down_le i) s, hs]
      have e2 : ψ i = back neg (decide (n+2 < 2 * Bethe.numberDown i)) (φ (Bethe.numberDown i) s') := by
        rw [← hψ _ (down_le i) s', hs']
      rw [e1, e2, ← turned_inner neg (decide (n+2 < 2 * Bethe.numberDown i)), turned_back, turned_back,
        restr_inner (hφ _ _), hrφ, hrφ, orthonormal_iff_ite.1 (U (Bethe.numberDown i)).orthonormal]
      refine if_congr ⟨fun h3 => ?_, fun h3 => ?_⟩ rfl rfl
      · subst h3
        exact congrArg Subtype.val (hs'.symm.trans hs)
      · subst h3
        exact (secE (n+2) _ (down_le i)).injective (hs'.trans hs.symm)
    · rw [ite_eq_right fun h' => h (congrArg Bethe.numberDown h')]
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_contra h1
      have h2 : ψ i σ ≠ 0 := fun h3 => (left_ne_zero_of_mul h1) (by rw [Pi.star_apply, h3, star_zero])
      exact h ((hsupp i σ h2).symm.trans (hsupp j σ (right_ne_zero_of_mul h1)))
  let B : JointBasis J h' (turn neg (Real.cos (π*α))) e n := ⟨ψ, fun i => turn neg (E i), Bethe.numberDown, horth,
    fun i => boldH_back hJ (M := fun _ => Bethe.numberDown i) (hE i), fun i => numN_action (hsupp i)⟩
  have hroots : ∀ i, ∃ r : Fin (e.r * B.minority i) → ℂ ⊕ Bool, ∃ C : ℂ, C ≠ 0 ∧ ∀ x,
      Bax.poly Complex.sinh Complex.cosh (q (Bethe.numberDown i) (ix i)) (ends (c (Bethe.numberDown i)).per
        (c (Bethe.numberDown i)).fst (c (Bethe.numberDown i)).snd) x = C * (hyperbolic α).Q r x := fun i => by
    have h1 := (R.fixed (hq (Bethe.numberDown i)) (ix i)).2.1
    have h4 : Bax.poly Complex.sinh Complex.cosh (q (Bethe.numberDown i) (ix i)) (ends (c (Bethe.numberDown i)).per
        (c (Bethe.numberDown i)).fst (c (Bethe.numberDown i)).snd) ≠ 0 := fun h0 =>
      h1 (funext fun x => (sel_eval _ _ _ x).trans (congrFun h0 x))
    have h5 := Bax.roots_plane _ h4
    have h6 : (ends (c (Bethe.numberDown i)).per (c (Bethe.numberDown i)).fst (c (Bethe.numberDown i)).snd).r = e.r := by
      rw [← conv_at_r J neg (fun _ => Bethe.numberDown i) e (n+2)]
      change _ = (c (Bethe.numberDown i)).r
      cases c (Bethe.numberDown i) <;> rfl
    rw [h6] at h5
    obtain ⟨r, C, hC, hr⟩ := h5
    exact ⟨r, C, hC, fun x => by rw [hr, Regime.Qplane_eq (α := α)]; rfl⟩
  choose r C hC hr using hroots
  refine ⟨B, r, fun M hM => ⟨secE (n+2) M hM, U M, f M, q M, hq M, fun s => ⟨?_, ?_⟩⟩⟩
  · change _ = restr _ (turned neg _ (ψ (secE (n+2) M hM s).1))
    rw [hψ M hM s, turned_back, hrφ]
  · obtain ⟨i, hi⟩ : ∃ i, i = secE (n+2) M hM s := ⟨_, rfl⟩
    rw [← hi]
    obtain ⟨i, rfl⟩ := i
    have h1 : ix i = s := (Equiv.symm_apply_eq _).2 hi
    refine ⟨C i, hC i, fun x => ?_⟩
    rw [← hr i x, h1]
end Exists

/-! ### Admitted roots are roots -/

section Converse
variable {α J h' : ℝ} {neg : Bool} {e : Boundary} {n : ℕ}

/-- The converse of `sel_of_tq`. -/
theorem tq_of_sel {L k : ℕ} {t : ℝ} {d : Boundary} {f : ℂ → ℂ} {q : Fin (k+1) → ℂ}
    (h : (Inversion.Reorder.Fusion.Selection.equation d.per L k t d.fst d.snd f).RealSolution q) :
    (tq L k t (flipU d t f) d).RealSolution q := by
  cases d with
  | twisted φ => exact h
  | fields gm gp => exact open_flip h

/-- The roots of a basis that is admitted by a rule are roots of its vectors in the sense of `Roots`. -/
theorem Rule.Admits.roots {R : Rule (π*α)} {B : JointBasis J h' (turn neg (Real.cos (π*α))) e n}
    {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool} (h : R.Admits B r) : Roots B r := by
  intro i
  obtain ⟨σ, U, f, q, h1, h2⟩ := h (B.M i) (B.M_le i)
  obtain ⟨s, hs⟩ : ∃ s, σ s = ⟨i, rfl⟩ := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨h3, C, hC, h4⟩ := h2 s
  obtain ⟨h5, h6⟩ := R.fixed h1 s
  rw [hs] at h3 h4
  rw [h3] at h5
  have h7 := turned_supp (basis_supp B i) (B.M_le i) neg
  exact ⟨_, q s, C, tau_of_sel h7 h5, tq_of_sel h6, hC, fun x => ((eval_eq _ _ (q s) x).trans (h4 x)).trans
    (by rw [← Regime.Qplane_eq, ← Regime.Qplane_eq])⟩
end Converse

#print axioms roots_eq
#print axioms converge_of
#print axioms loss_eq
#print axioms sector_vanish
#print axioms sector_converge
#print axioms any_admits
#print axioms Rule.exists_admits
#print axioms Rule.Admits.roots
end XXZ.AnnalsGibbs.TBA.Bridge.Lines
end
