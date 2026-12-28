import Bridge.StepsNormDer
import Bridge.StepsNormAxis
import Bridge.StepsSplitAxis

/-!
The norm bound after (3.14), 04_inversion.tex:345-348, for the finite chains with Δ ≥ 1 and all D ≥ 2, in the form of
`StepsNormDerPlane.lean`.  Here φ_D = 0, and K is a compact subset of |Im ζ| < 1, Re ζ ≠ 0 for Δ = 1 and of |Im ζ| < arcosh Δ,
Re ζ ∉ πℤ for Δ > 1.  The chains are periodic with a twist or open with two end fields.  There is no premise on the chain.

* `ring_difference`: (AB' - A'B)/(2rLh_0h_D) is bounded if the product of the displaced fused transfer matrices is a double row
  with regular coefficients (`AxisSplitFused.lean`), by the bound of the derivative of the double row.
* `of_fam`: every joint eigenbasis of a sector belongs to a sequence of joint eigenbases for all lengths.
* `norm_split_isotropic`, `norm_split_easyAxis`: |AB'/(rLh_0h_D)| ≤ C and |A'B/(rLh_0h_D)| ≤ C for all L, all sectors and all
  joint eigenvectors; these are the eigenvalues p_DB'/(rLB) and p_DA'/(rLA).
* `norm_matrix_isotropic`, `norm_matrix_easyAxis`: the matrices with these eigenvalues have operator norm at most C.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff lifted)
open Inversion.Reorder.Fusion
open Inversion.Reorder (op norm_op State)
open Gibbs.Bond (liftVector lift_unit)
open Q.Generic (spinBasis)
open StringsIX.Resonance.Opp (Aux)
open StringsIX.Resonance.Opp.General (scale scale_cast)
open AxPass (localF scalarF passR ringR ringCost lOpen rOpen)

/-! ### Double rows -/

/-- (AB' - A'B)/(2rLh_0h_D) is bounded on compact sets, uniformly in L and in the vectors, if A(ζ-y)B(ζ+y)/(h_0h_D)(ζ) is the
eigenvalue of a double row with coefficients that are regular in ζ and in the displacement. -/
theorem ring_difference {T : Type} [Fintype T] {φ : ℂ → ℂ} {M : ℕ} {η c : ℂ} {U W : Set ℂ} {Ω : ℕ → Type} (per : Bool)
    (l r : T → Aux M × Aux M) (hU : IsOpen U) (hc : c ≠ 0) (hφ : ∀ v, AnalyticAt ℂ φ v) (hW : IsOpen W) {v : ℂ → ℂ}
    (hv : Continuous v) (hUW : ∀ ζ ∈ U, v ζ ∈ W) (hg : ∀ u ∈ W, scalarF φ M η u ≠ 0) {a : T → ℂ → ℂ → ℂ}
    (ha : ∀ t, AxPass.Reg W (a t)) (hs : ∀ ζ ∈ U, StringsIX.Returns.Smooth (localF φ M η (v ζ)))
    (hp : ∀ ζ₀ ∈ U, ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ζ₀, ∀ n i j, ‖passR (localF φ M η (v ζ)) n false 0 i j‖ ≤ C)
    (ψ : ∀ L, Ω L → State L) (hψ : ∀ L ω, ‖ψ L ω‖ = 1) {A₀ A₁ : ∀ L, Ω L → ℂ → ℂ} {D : ℕ → ℂ → ℂ}
    (hA₀ : ∀ L ω, DifferentiableOn ℂ (A₀ L ω) U) (hA₁ : ∀ L ω, DifferentiableOn ℂ (A₁ L ω) U)
    (hring : ∀ ζ ∈ U, ∀ L ω, ∀ᶠ y in 𝓝 (0:ℂ), (ringR per (localF φ M η (v ζ)) (fun t => a t (v ζ)) l r L (2*c*y)).mulVec
      (ψ L ω).ofLp = (A₁ L ω (ζ+y) * A₀ L ω (ζ-y) / D L ζ) • (ψ L ω).ofLp) :
    BddOn U fun L ω ζ => StringsIX.SplitIX.difference (scale per L) (A₀ L ω) (A₁ L ω) (D L) ζ := by
  intro K hKU hK
  have near : ∀ ζ₀ ∈ K, ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ζ₀, ∀ n : Σ L, Ω L,
      ‖StringsIX.SplitIX.difference (scale per n.1) (A₀ n.1 n.2) (A₁ n.1 n.2) (D n.1) ζ‖ ≤ C := by
    intro ζ₀ h0
    have h0U := hKU h0
    obtain ⟨C₁, h1⟩ := hp ζ₀ h0U
    obtain ⟨C₂, h2, h2'⟩ := AxPass.der_bounded hφ hg hW hv.continuousAt (hUW ζ₀ h0U)
    obtain ⟨C₃, h3, h3'⟩ := AxPass.Reg.bounded ha hW hv.continuousAt (hUW ζ₀ h0U)
    have h4 := le_abs_self C₁
    have h5 := abs_nonneg C₁
    have hC : 0 ≤ |C₁| + C₂ + C₃ := by positivity
    refine ⟨‖c‖ * ringCost T (|C₁|+C₂+C₃) (|C₁|+C₂+C₃) (|C₁|+C₂+C₃), ?_⟩
    filter_upwards [h1, h2', h3', hU.mem_nhds h0U] with ζ k1 k2 k3 hζ
    rintro ⟨L, ω⟩
    have hd : ∀ t, DifferentiableAt ℂ (a t (v ζ)) 0 := fun t => (ha t).diff _ (hUW ζ hζ)
    obtain ⟨-, x, j1, j2⟩ := AxPass.difference_action hc (S := ringR per (localF φ M η (v ζ)) (fun t => a t (v ζ)) l r L)
      (A := A₀ L ω) (B := A₁ L ω) (D := D L) (fun x y => AxPass.ring_diff per l r (hs ζ hζ) hd L x y)
      ((hA₀ L ω ζ hζ).differentiableAt (hU.mem_nhds hζ)) ((hA₁ L ω ζ hζ).differentiableAt (hU.mem_nhds hζ)) (hring ζ hζ L ω)
    have hcost : 0 ≤ ringCost T (|C₁|+C₂+C₃) (|C₁|+C₂+C₃) (|C₁|+C₂+C₃) := by unfold ringCost; positivity
    dsimp only
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · rw [j2, scale_cast, Nat.cast_zero, mul_zero, div_zero, norm_zero]
      positivity
    · have i1 := AxPass.ring_norm (C := |C₁|+C₂+C₃) (D := |C₁|+C₂+C₃) (W := |C₁|+C₂+C₃) per l r (hs ζ hζ) hd
        (fun n i j => (k1 n i j).trans (by linarith)) hC (k2.trans (by linarith)) (fun t => (k3 t).trans (by linarith)) hL
      have i2 := Inversion.eigen_bound (P := op (StringsIX.Resonance.derivM
        (ringR per (localF φ M η (v ζ)) (fun t => a t (v ζ)) l r L))) (hψ L ω) (congrArg (WithLp.toLp 2) j1)
        ((norm_op _).le.trans i1)
      have hL' : (0:ℝ) < L := by exact_mod_cast hL
      have hm := AxPass.one_le_mult per
      rw [j2, scale_cast, norm_div, norm_mul, norm_mul, Complex.norm_natCast, div_le_iff₀ (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left (i2.trans ?_) (norm_nonneg c)
      gcongr
      exact le_mul_of_one_le_left hL'.le hm
  obtain ⟨C, hC⟩ := StringsIX.SplitIX.bound_on_compact hK near
  exact ⟨C, fun ζ hζ L ω => hC ⟨L, ω⟩ ζ hζ⟩

/-! ### Sequences of joint eigenbases -/

/-- Joint eigenbases with the polynomials of Lemma 2.1 for all lengths, one sector for every length (z = 0, t = 1: Δ = 1; z = i:
Δ = cosh t). -/
structure Fam (per : Bool) (z : ℂ) (t a g : ℝ) where
  /-- the sectors -/
  m : ℕ → ℕ
  /-- the bases -/
  V : ∀ L, Frame L (m L)
  /-- the eigenvalue functions -/
  f : ∀ L, Values L (m L)
  /-- the polynomials -/
  q : ∀ L, Coeff L (m L)
  fixed : ∀ L, FixedZ per L (m L) z t a g (V L) (f L) (q L)

/-- A statement on the eigenvalue functions at the length L₀ that holds for every sequence of joint eigenbases holds for every
joint eigenbasis of every sector of this length. -/
theorem of_fam {per : Bool} {z : ℂ} {t a g : ℝ} (hz : conj z = z ∨ conj z = -z) {L₀ : ℕ} (R : (ℂ → ℂ) → Prop)
    (H : ∀ (F : Fam per z t a g) (i : Sector L₀ (F.m L₀)), R (F.f L₀ i)) {N : ℕ} {V : Frame L₀ N} {f : Values L₀ N}
    {q : Coeff L₀ N} (h : FixedZ per L₀ N z t a g V f q) (i : Sector L₀ N) : R (f i) := by
  classical
  choose V' f' h' using fun L => exists_jointZ hz per L 0 t a g
  choose q' hq using fun L => (h' L).fixed hz
  let s : ∀ L, Σ' (N : ℕ) (V : Frame L N) (f : Values L N) (q : Coeff L N), FixedZ per L N z t a g V f q :=
    Function.update (fun L => ⟨0, V' L, f' L, q' L, hq L⟩) L₀ ⟨N, V, f, q, h⟩
  have hs : s L₀ = ⟨N, V, f, q, h⟩ := Function.update_self ..
  have h1 := H ⟨fun L => (s L).1, fun L => (s L).2.1, fun L => (s L).2.2.1, fun L => (s L).2.2.2.1, fun L => (s L).2.2.2.2⟩
  dsimp only at h1
  rw [hs] at h1
  exact h1 i

/-! ### Δ = 1 -/

section Isotropic
variable {per : Bool} {a g : ℝ} {D : ℕ} (hD : 2 ≤ D)

set_option quotPrecheck false
local notation "𝐅[" L ", " F "]" => fusedT (ends per a g) id (fun _ => 1) 1 L F
local notation "𝐡[" L "]" => (ends per a g).h id (fun _ => 1) Complex.I L

/-- (AB' - A'B)/(2rLh_0h_D) at Δ = 1 from a double row with regular coefficients. -/
theorem wron_rat_of_ring {T : Type} [Fintype T] (M : ℕ) (l r : T → Aux (M+1) × Aux (M+1)) {A : T → ℂ → ℂ → ℂ}
    (ha : ∀ t, AxPass.Reg {v : ℂ | v.re ≠ 0} (A t))
    (hring : ∀ L (x : Σ F : Fam per 0 1 a g, Sector L (F.m L)) ζ y, ζ ∈ offLines 1 {0} → ζ+y ∈ offLines 1 {0} →
      ζ-y ∈ offLines 1 {0} → (ringR per (localF id (M+1) Complex.I (Twisted.Linear.start M ζ))
        (fun t => A t (Twisted.Linear.start M ζ)) l r L (2*1*y)).mulVec (liftVector (spinBasis (x.1.V L) x.2)).ofLp =
      (factorRat per M L a g (x.1.f L x.2) 1 (ζ+y) * factorRat per M L a g (x.1.f L x.2) 0 (ζ-y) / denRat per M L a g ζ) •
        (liftVector (spinBasis (x.1.V L) x.2)).ofLp) :
    BddOn (offLines 1 {0}) fun L (x : Σ F : Fam per 0 1 a g, Sector L (F.m L)) ζ => StringsIX.SplitIX.difference (scale per L)
      (factorRat per M L a g (x.1.f L x.2) 0) (factorRat per M L a g (x.1.f L x.2) 1) (denRat per M L a g) ζ := by
  have hU := offLines_open 1 (isClosed_singleton (x := (0:ℝ)))
  exact ring_difference (W := {v : ℂ | v.re ≠ 0}) (v := Twisted.Linear.start M) (φ := id) (M := M+1) (η := Complex.I) (c := 1)
    (a := A) per l r hU one_ne_zero (fun _ => analyticAt_id) (isOpen_ne_fun Complex.continuous_re continuous_const)
    (AxPass.lin_differentiable M).continuous (fun ζ hζ => AxPass.lin_ne M hζ) (fun u hu => AxPass.scalar_rat_ne (M+1) hu) ha
    (fun ζ hζ => (AxPass.laws_rat (AxPass.lin_ne M hζ) M).smooth) (fun ζ₀ h0 => AxPass.local_rat M h0)
    (fun L x => liftVector (spinBasis (x.1.V L) x.2)) (fun L x => lift_unit _ _)
    (fun L x => (AxPass.factors_rat per M L a g ((x.1.fixed L).joint.analytic x.2)).left)
    (fun L x => (AxPass.factors_rat per M L a g ((x.1.fixed L).joint.analytic x.2)).right) fun ζ hζ L x => by
      filter_upwards [AxPass.near_both hU hζ] with y hy
      exact hring L x ζ y hζ hy.1 hy.2

/-- (AB' - A'B)/(2rLh_0h_D) at Δ = 1 is bounded on compact sets. -/
theorem difference_rat (M : ℕ) : BddOn (offLines 1 {0}) fun L (x : Σ F : Fam per 0 1 a g, Sector L (F.m L)) ζ =>
    StringsIX.SplitIX.difference (scale per L) (factorRat per M L a g (x.1.f L x.2) 0) (factorRat per M L a g (x.1.f L x.2) 1)
      (denRat per M L a g) ζ := by
  have e1 (ζ y : ℂ) : Twisted.Linear.start M ζ + 2*1*y/4 = Twisted.Linear.start M (ζ+y) := by
    unfold Twisted.Linear.start; ring
  have e0 (ζ y : ℂ) : Twisted.Linear.start M ζ - 2*1*y/4 = Twisted.Linear.start M (ζ-y) := by
    unfold Twisted.Linear.start; ring
  cases per
  · refine wron_rat_of_ring M lOpen rOpen (AxPass.reg_ratEnds (RatEnds.mk a g) (M+1)) fun L x ζ y h2 h1 h0 => ?_
    have hS := AxPass.ring_ratEnds (RatEnds.mk a g) (M := M+1) (L := L) (AxPass.lin_ne M h2) (s := 2*1*y)
      (by rw [e0]; exact AxPass.lin_ne M h0)
    rw [e1, e0] at hS
    have hB := (JointZ.rat fun L => (x.1.fixed L).joint).1
    exact AxPass.product_action hS ((RatEnds.mk a g).fused_action hB L x.2 (AxPass.lin_ne M h1) 1 (M+1))
      ((RatEnds.mk a g).fused_action hB L x.2 (AxPass.lin_ne M h0) 0 (M+1))
  · refine wron_rat_of_ring M (fun t => (t,t)) (fun t => (t,t)) (AxPass.reg_aPer (M+1) a) fun L x ζ y h2 h1 h0 => ?_
    have hS := AxPass.ring_linear (M+1) a L (Twisted.Linear.start M ζ) (2*1*y)
    rw [e1, e0] at hS
    have hB := (JointZ.lin (fun L => (x.1.fixed L).joint) L x.2).1
    exact AxPass.product_action hS (Twisted.Linear.fused_eigen (AxPass.lin_ne M h1) hB 1 (M+1))
      (Twisted.Linear.fused_eigen (AxPass.lin_ne M h0) hB 0 (M+1))

include hD in
/-- |p_D| ≤ C on compact sets at Δ = 1, for all sequences of joint eigenbases. -/
theorem p_all_isotropic : BddOn (offLines 1 {0}) fun L (x : Σ F : Fam per 0 1 a g, Sector L (F.m L)) ζ =>
    Inv.quot (fun w => 𝐡[L] 0 w * 𝐡[L] D w)
      (𝐅[L, x.1.f L x.2] 0 D) (𝐅[L, x.1.f L x.2] 1 (D+1))
      (shiftD 1 0 D ζ) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨ν, m, hν, hν', hm, hn, -⟩ := AxPass.exists_density 0 0 1
  have : ∀ L, Nonempty (Sector L (m L)) := fun L => Q.Generic.sector_index_nonempty (hm L)
  choose V f hV using fun L => exists_jointZ (z := 0) (Or.inl (map_zero _)) per L (m L) 1 a g
  choose q hF using fun L => (hV L).fixed (Or.inl (map_zero _))
  intro K hKU hK
  obtain ⟨⟨C, hC⟩, -⟩ := norm_p_isotropic hF hm (Gibbs.Bond.interior_of_limit hν hν' hn) hD hK hKU
  refine ⟨C, fun ζ hζ L x => ?_⟩
  obtain ⟨F, i⟩ := x
  have h1 : op (pMatR per M L a g ζ) (liftVector (lifted F.V L i)) =
      prodRat per M L a g (F.f L i) ζ • liftVector (lifted F.V L i) := by
    cases per
    · exact (JointZ.rat fun L => (F.fixed L).joint).2.2 L i _ (Twisted.Linear.start_re M (domain_rat.le (hKU hζ)).1) M
    · exact Twisted.Linear.p_eigen (Twisted.Linear.start_re M (domain_rat.le (hKU hζ)).1)
        (JointZ.lin (fun L => (F.fixed L).joint) L i).1 (M+1)
  have h2 := (eigen_le (lift_unit _ _) h1).trans (hC ζ hζ L).1
  dsimp only
  rw [(quot_wron_rat per M L a g _ ζ).1]
  exact h2

include hD in
/-- **The norm bound after (3.14)** at Δ = 1, D ≥ 2, in terms of the eigenvalues: the statement of `norm_split_plane`. -/
theorem norm_split_isotropic {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines 1 {0}) :
    ∃ C : ℝ, ∀ ζ ∈ K, ∀ (L N : ℕ) (V : Frame L N) (f : Values L N) (q : Coeff L N), FixedZ per L N 0 1 a g V f q →
      ∀ i : Sector L N,
      ‖𝐅[L, f i] 0 D (shiftD 1 0 D ζ) * deriv (𝐅[L, f i] 1 (D+1)) (shiftD 1 0 D ζ) /
        (𝐡[L] 0 (shiftD 1 0 D ζ) * 𝐡[L] D (shiftD 1 0 D ζ)) / (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C ∧
      ‖deriv (𝐅[L, f i] 0 D) (shiftD 1 0 D ζ) * 𝐅[L, f i] 1 (D+1) (shiftD 1 0 D ζ) /
        (𝐡[L] 0 (shiftD 1 0 D ζ) * 𝐡[L] D (shiftD 1 0 D ζ)) / (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C := by
  have hr : ∀ L (x : Σ F : Fam per 0 1 a g, Sector L (F.m L)), ∃ (r : Fin ((ends per a g).r * x.1.m L) → OnePoint ℂ) (C : ℂ),
      C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (x.1.q L x.2) (ends per a g) w = C * Qline r w :=
    fun L x => Bax.roots_line (ends per a g) ((x.1.fixed L).solves_rat x.2).ne
  choose r C₀ hC₀ hr using hr
  have e1 : ((1:ℝ) : ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  have hw : BddOn (offLines 1 {0}) fun L (x : Σ F : Fam per 0 1 a g, Sector L (F.m L)) ζ =>
      Inv.wron (fun w => 𝐡[L] 0 w * 𝐡[L] D w) (𝐅[L, x.1.f L x.2] 0 D) (𝐅[L, x.1.f L x.2] 1 (D+1)) (shiftD 1 0 D ζ) /
        (2 * (((ends per a g).r * L : ℕ) : ℂ)) := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
    refine (difference_rat M).congr fun L x ζ => ?_
    rw [← (quot_wron_rat per M L a g _ ζ).2, ends_r per a g L, Complex.ofReal_natCast]
  have key := norm_row (s := id) (d := fun _ => 1) (t := 1) (φ := 0) (T := 1) (ε := 1) (E := {0}) (D := D)
    (Q := fun L x => Qline (r L x)) (F := fun L (x : Σ F : Fam per 0 1 a g, Sector L (F.m L)) => 𝐅[L, x.1.f L x.2])
    differentiable_id (differentiable_const _) (ends per a g)
    (Q₀ := Qline fun i : Fin 0 => i.elim0) (geo_line ⟨1, fun i => i.elim0⟩) (fun ζ hζ => strip_line hD hζ)
    (by rw [e1]; exact fun L x => ((x.1.fixed L).solves_rat x.2).hol_line (hC₀ L x) (hr L x)) (by omega)
    (by rw [e1]; exact p_all_isotropic hD) (by rw [e1]; exact hw)
  rw [e1] at key
  obtain ⟨C, hC⟩ := key.1 K hKU hK
  obtain ⟨C', hC'⟩ := key.2 K hKU hK
  exact ⟨max C C', fun ζ hζ L N V f q h => of_fam (Or.inl (map_zero _)) (fun τ =>
    ‖𝐅[L, τ] 0 D (shiftD 1 0 D ζ) * deriv (𝐅[L, τ] 1 (D+1)) (shiftD 1 0 D ζ) /
      (𝐡[L] 0 (shiftD 1 0 D ζ) * 𝐡[L] D (shiftD 1 0 D ζ)) / (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ max C C' ∧
    ‖deriv (𝐅[L, τ] 0 D) (shiftD 1 0 D ζ) * 𝐅[L, τ] 1 (D+1) (shiftD 1 0 D ζ) /
      (𝐡[L] 0 (shiftD 1 0 D ζ) * 𝐡[L] D (shiftD 1 0 D ζ)) / (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ max C C')
    (fun F i => ⟨(hC ζ hζ L ⟨F, i⟩).trans (le_max_left _ _), (hC' ζ hζ L ⟨F, i⟩).trans (le_max_right _ _)⟩) h⟩

include hD in
/-- **The norm bound after (3.14)** (04_inversion.tex:346-348) at Δ = 1, D ≥ 2: the statement of `norm_matrix_plane`. -/
theorem norm_matrix_isotropic {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines 1 {0}) :
    ∃ C : ℝ, ∀ ζ ∈ K, ∀ (L : ℕ) (V : ∀ N, Frame L N) (f : ∀ N, Values L N) (q : ∀ N, Coeff L N),
      (∀ N, FixedZ per L N 0 1 a g (V N) (f N) (q N)) → ∀ X Y : Product.Physical L,
      HasEigen V (fun N i => 𝐅[L, f N i] 0 D (shiftD 1 0 D ζ) * deriv (𝐅[L, f N i] 1 (D+1)) (shiftD 1 0 D ζ) /
        (𝐡[L] 0 (shiftD 1 0 D ζ) * 𝐡[L] D (shiftD 1 0 D ζ)) / (((ends per a g).r * L : ℕ) : ℂ)) X →
      HasEigen V (fun N i => deriv (𝐅[L, f N i] 0 D) (shiftD 1 0 D ζ) * 𝐅[L, f N i] 1 (D+1) (shiftD 1 0 D ζ) /
        (𝐡[L] 0 (shiftD 1 0 D ζ) * 𝐡[L] D (shiftD 1 0 D ζ)) / (((ends per a g).r * L : ℕ) : ℂ)) Y → ‖X‖ ≤ C ∧ ‖Y‖ ≤ C := by
  obtain ⟨C, hC⟩ := norm_split_isotropic (per := per) (a := a) (g := g) hD hK hKU
  exact ⟨C, fun ζ hζ L V f q h X Y hX hY =>
    ⟨norm_of_sectors (fun N i => (hC ζ hζ L N (V N) (f N) (q N) (h N) i).1) hX,
      norm_of_sectors (fun N i => (hC ζ hζ L N (V N) (f N) (q N) (h N) i).2) hY⟩⟩
end Isotropic

/-! ### Δ > 1 -/

section EasyAxis
variable {per : Bool} {a g t : ℝ} {Δ : ℝ} (hΔ : 1 < Δ) {D : ℕ} (hD : 2 ≤ D)

/-- (AB' - A'B)/(2rLh_0h_D) at Δ = cosh t > 1 from a double row with regular coefficients. -/
theorem wron_sin_of_ring {T : Type} [Fintype T] (M : ℕ) (l r : T → Aux (M+1) × Aux (M+1)) {A : T → ℂ → ℂ → ℂ}
    (ha : ∀ s, AxPass.Reg {v : ℂ | Real.sin (2*v.im) ≠ 0} (A s))
    (hring : ∀ L (x : Σ F : Fam per Complex.I t a g, Sector L (F.m L)) ζ y, ζ ∈ offLines t {x | Real.sin x = 0} →
      ζ+y ∈ offLines t {x | Real.sin x = 0} → ζ-y ∈ offLines t {x | Real.sin x = 0} →
      (ringR per (localF Complex.sinh (M+1) (t:ℂ) ((SineEnds.mk t a g).start M ζ))
        (fun s => A s ((SineEnds.mk t a g).start M ζ)) l r L (2*(-Complex.I)*y)).mulVec
          (liftVector (spinBasis (x.1.V L) x.2)).ofLp =
      (factorSin per M L t a g (x.1.f L x.2) 1 (ζ+y) * factorSin per M L t a g (x.1.f L x.2) 0 (ζ-y) / denSin per M L t a g ζ) •
        (liftVector (spinBasis (x.1.V L) x.2)).ofLp) :
    BddOn (offLines t {x | Real.sin x = 0}) fun L (x : Σ F : Fam per Complex.I t a g, Sector L (F.m L)) ζ =>
      StringsIX.SplitIX.difference (scale per L) (factorSin per M L t a g (x.1.f L x.2) 0)
        (factorSin per M L t a g (x.1.f L x.2) 1) (denSin per M L t a g) ζ := by
  have hU := offLines_open t closed_sin
  exact ring_difference (W := {v : ℂ | Real.sin (2*v.im) ≠ 0}) (v := (SineEnds.mk t a g).start M) (φ := Complex.sinh) (M := M+1)
    (η := (t:ℂ)) (c := -Complex.I) (a := A) per l r hU (neg_ne_zero.mpr Complex.I_ne_zero) (fun _ => by fun_prop)
    (isOpen_ne_fun (Real.continuous_sin.comp (continuous_const.mul Complex.continuous_im)) continuous_const)
    (AxPass.sin_differentiable t a g M).continuous (fun ζ hζ => AxPass.sin_ne a g M hζ)
    (fun u hu => AxPass.scalar_sin_ne (M+1) t hu) ha
    (fun ζ hζ => by
      obtain ⟨B, K, δ, h⟩ := AxPass.sine_bulk M hζ.1 (domain_trig t hζ).1 0 0 0
      rw [AxPass.sin_start]; exact h.laws.smooth)
    (fun ζ₀ h0 => AxPass.local_sin a g M h0)
    (fun L x => liftVector (spinBasis (x.1.V L) x.2)) (fun L x => lift_unit _ _)
    (fun L x => (AxPass.factors_sin per M L t a g ((x.1.fixed L).joint.analytic x.2)).left)
    (fun L x => (AxPass.factors_sin per M L t a g ((x.1.fixed L).joint.analytic x.2)).right) fun ζ hζ L x => by
      filter_upwards [AxPass.near_both hU hζ] with y hy
      exact hring L x ζ y hζ hy.1 hy.2

/-- (AB' - A'B)/(2rLh_0h_D) at Δ = cosh t > 1 is bounded on compact sets. -/
theorem difference_sin (ht : 0 < t) (M : ℕ) : BddOn (offLines t {x | Real.sin x = 0})
    fun L (x : Σ F : Fam per Complex.I t a g, Sector L (F.m L)) ζ =>
      StringsIX.SplitIX.difference (scale per L) (factorSin per M L t a g (x.1.f L x.2) 0)
        (factorSin per M L t a g (x.1.f L x.2) 1) (denSin per M L t a g) ζ := by
  have e1 (ζ y : ℂ) : (SineEnds.mk t a g).start M ζ + 2*(-Complex.I)*y/4 = (SineEnds.mk t a g).start M (ζ+y) := by
    unfold SineEnds.start; ring
  have e0 (ζ y : ℂ) : (SineEnds.mk t a g).start M ζ - 2*(-Complex.I)*y/4 = (SineEnds.mk t a g).start M (ζ-y) := by
    unfold SineEnds.start; ring
  cases per
  · refine wron_sin_of_ring M lOpen rOpen (AxPass.reg_sineEnds (SineEnds.mk t a g) ht (M+1)) fun L x ζ y h2 h1 h0 => ?_
    have hS := AxPass.ring_sineEnds (SineEnds.mk t a g) (M := M+1) (L := L) ht (AxPass.sin_ne a g M h2) (s := 2*(-Complex.I)*y)
      (by rw [e0]; exact Inversion.Reorder.Sine.sin_half (AxPass.sin_ne a g M h0))
    rw [e1, e0] at hS
    have hB := (JointZ.sine ht fun L => (x.1.fixed L).joint).1
    exact AxPass.product_action hS ((SineEnds.mk t a g).fused_action hB L x.2 (AxPass.sin_ne a g M h1) 1 (M+1))
      ((SineEnds.mk t a g).fused_action hB L x.2 (AxPass.sin_ne a g M h0) 0 (M+1))
  · refine wron_sin_of_ring M (fun s => (s,s)) (fun s => (s,s)) (AxPass.reg_aPer (M+1) a) fun L x ζ y h2 h1 h0 => ?_
    have hS := AxPass.ring_trig (M+1) a L t ((SineEnds.mk t a g).start M ζ) (2*(-Complex.I)*y)
    rw [e1, e0, AxPass.trig_start, AxPass.trig_start, AxPass.trig_start] at hS
    have hB := ((JointZ.trig ht fun L => (x.1.fixed L).joint).1 L x.2).1
    exact AxPass.product_action hS (Twisted.Trig.fused_eigen (AxPass.trig_ne M h1) hB 1 (M+1))
      (Twisted.Trig.fused_eigen (AxPass.trig_ne M h0) hB 0 (M+1))

set_option quotPrecheck false
local notation "𝐅[" L ", " F "]" => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L F
local notation "𝐡[" L "]" => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L
local notation "𝐰[" ζ "]" => shiftD (Real.arcosh Δ) 0 D ζ

include hΔ hD in
/-- |p_D| ≤ C on compact sets at Δ > 1, for all sequences of joint eigenbases. -/
theorem p_all_easyAxis : BddOn (offLines (Real.arcosh Δ) {x | Real.sin x = 0})
    fun L (x : Σ F : Fam per Complex.I (Real.arcosh Δ) a g, Sector L (F.m L)) ζ =>
      Inv.quot (fun w => 𝐡[L] 0 w * 𝐡[L] D w) (𝐅[L, x.1.f L x.2] 0 D) (𝐅[L, x.1.f L x.2] 1 (D+1)) 𝐰[ζ] := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have ht := Real.arcosh_pos hΔ
  obtain ⟨ν, m, hν, hν', hm, hn, -⟩ := AxPass.exists_density 0 0 Δ
  have : ∀ L, Nonempty (Sector L (m L)) := fun L => Q.Generic.sector_index_nonempty (hm L)
  choose V f hV using fun L => exists_jointZ (z := Complex.I) (Or.inr Complex.conj_I) per L (m L) (Real.arcosh Δ) a g
  choose q hF using fun L => (hV L).fixed (Or.inr Complex.conj_I)
  intro K hKU hK
  obtain ⟨⟨C, hC⟩, -⟩ := norm_p_easyAxis hF hΔ hm (Gibbs.Bond.interior_of_limit hν hν' hn) hD hK hKU
  refine ⟨C, fun ζ hζ L x => ?_⟩
  obtain ⟨F, i⟩ := x
  have h1 : op (pMatS per M L (Real.arcosh Δ) a g ζ) (liftVector (lifted F.V L i)) =
      prodSin per M L (Real.arcosh Δ) a g (F.f L i) ζ • liftVector (lifted F.V L i) := by
    cases per
    · exact (JointZ.sine ht fun L => (F.fixed L).joint).2.2 L i _
        (((SineEnds.mk (Real.arcosh Δ) a g).in_strip M ζ).2 ((domain_sin _ a g).le (hKU hζ))).1 M
    · exact (JointZ.trig ht fun L => (F.fixed L).joint).2.2 L i _
        (by rw [Twisted.Trig.start_re]; exact (domain_trig _ (hKU hζ)).1) (M+1)
  have h2 := (eigen_le (lift_unit _ _) h1).trans (hC ζ hζ L).1
  dsimp only
  rw [(quot_wron_sin per M L (Real.arcosh Δ) a g _ ζ).1]
  exact h2

include hΔ hD in
/-- **The norm bound after (3.14)** at Δ > 1, D ≥ 2, in terms of the eigenvalues: the statement of `norm_split_plane`. -/
theorem norm_split_easyAxis {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    ∃ C : ℝ, ∀ ζ ∈ K, ∀ (L N : ℕ) (V : Frame L N) (f : Values L N) (q : Coeff L N),
      FixedZ per L N Complex.I (Real.arcosh Δ) a g V f q → ∀ i : Sector L N,
      ‖𝐅[L, f i] 0 D 𝐰[ζ] * deriv (𝐅[L, f i] 1 (D+1)) 𝐰[ζ] / (𝐡[L] 0 𝐰[ζ] * 𝐡[L] D 𝐰[ζ]) /
        (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C ∧
      ‖deriv (𝐅[L, f i] 0 D) 𝐰[ζ] * 𝐅[L, f i] 1 (D+1) 𝐰[ζ] / (𝐡[L] 0 𝐰[ζ] * 𝐡[L] D 𝐰[ζ]) /
        (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C := by
  have ht := Real.arcosh_pos hΔ
  have hr : ∀ L (x : Σ F : Fam per Complex.I (Real.arcosh Δ) a g, Sector L (F.m L)),
      ∃ (r : Fin ((ends per a g).r * x.1.m L) → ℂ ⊕ Bool) (C : ℂ), C ≠ 0 ∧
        ∀ w, Bax.poly Complex.sin Complex.cos (x.1.q L x.2) (ends per a g) w = C * Qcirc r w :=
    fun L x => Bax.roots_circ (ends per a g) ((x.1.fixed L).solves_sin x.2).ne
  choose r C₀ hC₀ hr using hr
  have hw : BddOn (offLines (Real.arcosh Δ) {x | Real.sin x = 0})
      fun L (x : Σ F : Fam per Complex.I (Real.arcosh Δ) a g, Sector L (F.m L)) ζ =>
        Inv.wron (fun w => 𝐡[L] 0 w * 𝐡[L] D w) (𝐅[L, x.1.f L x.2] 0 D) (𝐅[L, x.1.f L x.2] 1 (D+1)) 𝐰[ζ] /
          (2 * (((ends per a g).r * L : ℕ) : ℂ)) := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
    refine (difference_sin ht M).congr fun L x ζ => ?_
    rw [← (quot_wron_sin per M L (Real.arcosh Δ) a g _ ζ).2, ends_r per a g L, Complex.ofReal_natCast]
  have key := norm_row (T := Real.arcosh Δ) (D := D) (Q := fun L x => Qcirc (r L x))
    (F := fun L (x : Σ F : Fam per Complex.I (Real.arcosh Δ) a g, Sector L (F.m L)) => 𝐅[L, x.1.f L x.2])
    Complex.differentiable_sin Complex.differentiable_cos (ends per a g)
    (Q₀ := Qcirc fun i : Fin 0 => i.elim0) (geo_circ _ ⟨1, fun i => i.elim0⟩) (fun ζ hζ => strip_circ hD hζ)
    (fun L x => ((x.1.fixed L).solves_sin x.2).hol_circ (hC₀ L x) (hr L x)) (by omega) (p_all_easyAxis hΔ hD) hw
  obtain ⟨C, hC⟩ := key.1 K hKU hK
  obtain ⟨C', hC'⟩ := key.2 K hKU hK
  exact ⟨max C C', fun ζ hζ L N V f q h => of_fam (Or.inr Complex.conj_I) (fun τ =>
    ‖𝐅[L, τ] 0 D 𝐰[ζ] * deriv (𝐅[L, τ] 1 (D+1)) 𝐰[ζ] / (𝐡[L] 0 𝐰[ζ] * 𝐡[L] D 𝐰[ζ]) /
      (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ max C C' ∧
    ‖deriv (𝐅[L, τ] 0 D) 𝐰[ζ] * 𝐅[L, τ] 1 (D+1) 𝐰[ζ] / (𝐡[L] 0 𝐰[ζ] * 𝐡[L] D 𝐰[ζ]) /
      (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ max C C')
    (fun F i => ⟨(hC ζ hζ L ⟨F, i⟩).trans (le_max_left _ _), (hC' ζ hζ L ⟨F, i⟩).trans (le_max_right _ _)⟩) h⟩

include hΔ hD in
/-- **The norm bound after (3.14)** (04_inversion.tex:346-348) at Δ > 1, D ≥ 2: the statement of `norm_matrix_plane`. -/
theorem norm_matrix_easyAxis {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    ∃ C : ℝ, ∀ ζ ∈ K, ∀ (L : ℕ) (V : ∀ N, Frame L N) (f : ∀ N, Values L N) (q : ∀ N, Coeff L N),
      (∀ N, FixedZ per L N Complex.I (Real.arcosh Δ) a g (V N) (f N) (q N)) → ∀ X Y : Product.Physical L,
      HasEigen V (fun N i => 𝐅[L, f N i] 0 D 𝐰[ζ] * deriv (𝐅[L, f N i] 1 (D+1)) 𝐰[ζ] / (𝐡[L] 0 𝐰[ζ] * 𝐡[L] D 𝐰[ζ]) /
        (((ends per a g).r * L : ℕ) : ℂ)) X →
      HasEigen V (fun N i => deriv (𝐅[L, f N i] 0 D) 𝐰[ζ] * 𝐅[L, f N i] 1 (D+1) 𝐰[ζ] / (𝐡[L] 0 𝐰[ζ] * 𝐡[L] D 𝐰[ζ]) /
        (((ends per a g).r * L : ℕ) : ℂ)) Y → ‖X‖ ≤ C ∧ ‖Y‖ ≤ C := by
  obtain ⟨C, hC⟩ := norm_split_easyAxis (per := per) (a := a) (g := g) hΔ hD hK hKU
  exact ⟨C, fun ζ hζ L V f q h X Y hX hY =>
    ⟨norm_of_sectors (fun N i => (hC ζ hζ L N (V N) (f N) (q N) (h N) i).1) hX,
      norm_of_sectors (fun N i => (hC ζ hζ L N (V N) (f N) (q N) (h N) i).2) hY⟩⟩
end EasyAxis

#print axioms norm_split_isotropic
#print axioms norm_matrix_isotropic
#print axioms norm_split_easyAxis
#print axioms norm_matrix_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
