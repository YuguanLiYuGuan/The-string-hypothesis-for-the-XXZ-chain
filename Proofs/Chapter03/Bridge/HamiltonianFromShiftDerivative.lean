import Bridge.PairAxisRow
import Bridge.StepsColTrace
import StringsIX.CumulIXBond

/-!
The operator P_{2,L}(λ; 0) of a temperature pair to first order in λ, (3.17) (05_column.tex:13-25).

`passP` of `StepsColTrace` is P_{d,L}(λ; ζ) = tr_{AB}(K_L(λ) ⋯ K_1(λ)) on the chain of L sites, d = m + 1.  Let d = 2, ζ = 0, and
let W be a weight with s(v) = a⁻¹ sinh(av), a ≠ 0, or s(v) = v (`Physical`; this contains v, sin v and sinh v), with s(η) ≠ 0 and
Δ = c(η) real:

* `passP_zero`: P_{2,L}(0; 0) = 1 for L ≥ 1;
* `passP_deriv`: 2[1] ∂_λ P_{2,L}(0; 0) = LΔ - 𝐇_L^{per,0} for L ≥ 2, [1] = s(η), as an identity of matrices.

Here 𝐇_L^{per,0} = -2 (∑_{j<L} H_{j,j+1}(0) + H_{L,1}(0)) is the operator of 01_statement.tex:9-19 for the periodic chain without
twist (`dimensionless` with J = 1, h = 0, φ = 0).  The paper states (3.17) for L ≥ 3.  For L = 2 it is the same formula with this
definition of the periodic chain: the two sites are then joined by the two bonds (1,2) and (2,1), and 𝐇_2^{per,0} = -4 H_{1,2}(0).

Two other forms of the operators P:

* `passP_basic`: P_{2,L}(2[1]b; 0) is `basicRow L W b` of StringsIX, from whose expansion the two formulas are taken;
* `passP_pass`: P_{d,L}(λ; ζ) is the trace over the auxiliary spaces of the pass from which d_D is defined in (3.12).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Finset Matrix
open Distinct Distinct.ColumnTrace Distinct.ColumnTrace.Charge Distinct.ColumnTrace.Charge.Grid
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion StringsIX.Resonance
open AxisPair (par)
open AxPass (localF blockF scalarF locF)
open Gibbs.Bond (dimensionless)

/-- P_{d,L}(λ; ζ) is the trace over the auxiliary spaces of the pass `AxPass.passR`, from which d_D is defined in (3.12). -/
theorem passP_pass (W : Q.Weights) (m L : ℕ) (ζ s : ℂ) :
    passP W m L ζ s = ∑ i, AxPass.passR (localF W.s m W.η (par W m ζ)) L false s i i := by
  ext x y
  rw [passP_apply, PairAxis.back_pass, Matrix.sum_apply]
  rfl

/-! ### The local matrix of a temperature pair -/

/-- The two auxiliary spins 1/2 of a temperature pair. -/
def auxPair (b : Bool × Bool) : Charge.Pair := fun e => if e then b.2 else b.1

theorem auxPair_false (b : Bool × Bool) (p : Bool) : Function.update (auxPair b) false p = auxPair (p, b.2) := by
  funext e; cases e <;> simp [auxPair]

theorem auxPair_true (b : Bool × Bool) (p : Bool) : Function.update (auxPair b) true p = auxPair (b.1, p) := by
  funext e; cases e <;> simp [auxPair]

theorem auxPair_single (b c : Bool × Bool) :
    (Pi.single (auxPair c) 1 : Charge.Pair → ℂ) (auxPair b) = if b = c then 1 else 0 := by
  have h : auxPair b = auxPair c ↔ b = c := ⟨fun h => Prod.ext (congrFun h false) (congrFun h true), congrArg auxPair⟩
  simp only [Pi.single_apply, h]

/-- The local matrix `sectionK` of StringsIX is K(λ) of (3.7) for d = 2, ζ = 0. -/
theorem sectionK_local (W : Q.Weights) (a : ℂ) (x y : Bool) (b c : Bool × Bool) :
    sectionK W a x y (auxPair b) (auxPair c) = localF W.s 1 W.η (par W 1 0) (x, y) a
      (finTwoEquiv.symm b.1, finTwoEquiv.symm b.2) (finTwoEquiv.symm c.1, finTwoEquiv.symm c.2) := by
  have hg : gFactor W (1+1) 0 = scalarF W.s 1 W.η (par W 1 0) := by
    rw [gFactor, scalarF, phi, phi, par]
    congr 1; congr 1; push_cast; ring
  have hv : (-0 - ((1+1:ℕ):ℂ) * W.η) / 2 = par W 1 0 := by rw [par, neg_zero]
  have hf : ∀ g, auxPair g false = g.1 := fun _ => rfl
  have ht : ∀ g, auxPair g true = g.2 := fun _ => rfl
  have e0 : finTwoEquiv.symm false = 0 := rfl
  have e1 : finTwoEquiv.symm true = 1 := rfl
  rw [sectionK, Matrix.of_apply, B, hg, hv, localF, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  congr 1
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  generalize par W 1 0 = v
  simp only [ordered, List.foldr_cons, List.foldr_nil, localAction, hf, ht, auxPair_false, auxPair_true,
    Step61.Site.Fusion.Spin.slot, auxPair_single, Matrix.sum_apply, Fintype.sum_bool, Step61.Site.Fusion.Spin.Pass.pair,
    Matrix.of_apply, blockF, locF]
  cases x <;> cases y <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;>
    simp [Step61.Site.Fusion.Spin.depth, Step61.Site.Fusion.Spin.opposite, e0, e1, W.zero]

/-- P_{2,L}(2[1]b; 0) is the operator `basicRow` of StringsIX. -/
theorem passP_basic (W : Q.Weights) (L : ℕ) (b : ℂ) : passP W 1 L 0 (2 * W.s W.η * b) = basicRow L W b := by
  let e : (Fin 2 × Fin 2) ≃ Charge.Pair :=
    { toFun := fun p => auxPair (finTwoEquiv p.1, finTwoEquiv p.2)
      invFun := fun g => (finTwoEquiv.symm (g false), finTwoEquiv.symm (g true))
      left_inv := fun p => by simp [auxPair]
      right_inv := fun g => by funext c; cases c <;> simp [auxPair] }
  have h : ∀ (x y : Fin L → Bool) (l : List (Fin L)),
      ((l.map fun j => localF W.s 1 W.η (par W 1 0) (x j, y j) (2 * W.s W.η * b)).prod : Matrix (Fin 2 × Fin 2) _ ℂ) =
        ((l.map fun j => sectionK W (displacement W b) (x j) (y j)).prod).submatrix e e := by
    intro x y l
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, ← Matrix.submatrix_mul_equiv _ _ _ e]
      congr 1
      ext p q
      have h := sectionK_local W (2 * W.s W.η * b) (x j) (y j) (finTwoEquiv p.1, finTwoEquiv p.2)
        (finTwoEquiv q.1, finTwoEquiv q.2)
      simp only [Equiv.symm_apply_apply] at h
      exact h.symm
  ext x y
  rw [passP_apply, basicRow, plain, Matrix.of_apply, ← rename_trace e]
  exact congrArg Matrix.trace (h x y _)

/-! ### (3.17) -/

section first
variable {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0)
include hW hw

/-- **The first formula of (3.17)**, P_{2,L}(0; 0) = 1 (05_column.tex:18), for every L ≥ 1. -/
theorem passP_zero {L : ℕ} (hL : 1 ≤ L) : passP W 1 L 0 0 = 1 := by
  have h := passP_basic W L 0
  rw [mul_zero] at h
  rw [h, (ordinary_first hW hw hL).zero]

/-- **The second formula of (3.17)**, 2[1] ∂_λ P_{2,L}(0; 0) = LΔ - 𝐇_L^{per,0} (05_column.tex:19), for every L ≥ 2, where
[1] = s(η), Δ = c(η), and 𝐇_L^{per,0} is the operator of the periodic chain without twist, with the closing bond H_{L,1}(0).  For
L = 2 the bonds (1,2) and (2,1) are both counted. -/
theorem passP_deriv {Δ : ℝ} (hΔ : W.c W.η = Δ) {L : ℕ} (hL : 2 ≤ L) :
    DifferentiableAt ℂ (fun s => passP W 1 L 0 s) 0 ∧ (2 * W.s W.η) • deriv (fun s => passP W 1 L 0 s) 0 =
      ((L:ℂ) * (Δ:ℂ)) • (1 : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) - dimensionless 1 0 0 0 Δ 0 true L := by
  have hk : 2 * W.s W.η ≠ 0 := mul_ne_zero two_ne_zero hw
  have hb : (fun s => passP W 1 L 0 s) = fun s => basicRow L W ((2 * W.s W.η)⁻¹ * s) := by
    funext s
    rw [← passP_basic, mul_inv_cancel_left₀ hk]
  have hs : HasDerivAt (fun s : ℂ => (2 * W.s W.η)⁻¹ * s) (2 * W.s W.η)⁻¹ 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).const_mul (2 * W.s W.η)⁻¹
  have h1 (x y : Fin L → Bool) : HasDerivAt (fun s => basicRow L W ((2 * W.s W.η)⁻¹ * s) x y)
      (((2 * W.s W.η)⁻¹ • (ordinaryJ W : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)) x y) 0 := by
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm _ (ordinaryJ W x y)]
    exact ((ordinary_first (R := L) hW hw (by omega)).linear x y).comp_of_eq (0:ℂ) hs (mul_zero _).symm
  have h : HasDerivAt (fun s => passP W 1 L 0 s) ((2 * W.s W.η)⁻¹ • ordinaryJ W) 0 := by
    rw [hb]
    exact hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mpr fun y => h1 x y
  have hd : deriv (fun s => passP W 1 L 0 s) 0 = (2 * W.s W.η)⁻¹ • ordinaryJ W := by
    rw [deriv, h.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  refine ⟨HasFDerivAt.differentiableAt h.hasFDerivAt, ?_⟩
  rw [hd, smul_smul, mul_inv_cancel₀ hk, one_smul]
  exact Cumulant.generator_eq hW hw hΔ hL

end first

#print axioms passP_pass
#print axioms passP_basic
#print axioms passP_zero
#print axioms passP_deriv
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
