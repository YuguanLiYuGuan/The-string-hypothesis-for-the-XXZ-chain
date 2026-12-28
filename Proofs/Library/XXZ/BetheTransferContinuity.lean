/- Port of this project's lean/XXZ/BetheTransferContinuity.lean to Lean 4.36. -/
import XXZ.BetheInhomogeneousTransfer

/-! Convergence of the actual double-row transfer matrix when its site shifts
and spectral parameter vary simultaneously around an arbitrary lattice. -/
noncomputable section

open Filter
open scoped Topology
namespace XXZ.Bethe

variable {I : Type*} [DecidableEq I]

private theorem tendsto_localR_at {α : Type*} {f : Filter α} {v : α → ℂ} {v₀ η : ℂ}
    (a b : I) {w : α → SpinAmplitudes I} {w₀ : SpinAmplitudes I}
    (hv : Tendsto v f (𝓝 v₀)) (hw : ∀ y, Tendsto (fun p => w p y) f (𝓝 (w₀ y)))
    (x : I → Bool) :
    Tendsto (fun p => localR a b η (v p) (w p) x) f (𝓝 (localR a b η v₀ w₀ x)) := by
  by_cases same : x a = x b
  · simpa only [localR,ite_eq_left same, Function.comp_apply] using
      ((((Complex.continuous_sinh.tendsto _).comp (hv.add_const η)).div_const
        (Complex.sinh η)).mul (hw x))
  · simpa only [localR,ite_eq_right same, Function.comp_apply,swapSpin] using
      ((((Complex.continuous_sinh.tendsto _).comp hv).div_const (Complex.sinh η)).mul
        (hw x)).add (hw (x ∘ Equiv.swap a b))

theorem inhomogeneousSpinRow_tendsto_sites {α : Type*} {f : Filter α}
    {δ : α → I → ℂ} {δ₀ : I → ℂ} {u : α → ℂ} {u₀ η : ℂ} (a : I) (bs : List I)
    {w : α → SpinAmplitudes I} {w₀ : SpinAmplitudes I}
    (hδ : ∀ j, Tendsto (fun p => δ p j) f (𝓝 (δ₀ j))) (hu : Tendsto u f (𝓝 u₀))
    (hw : ∀ x, Tendsto (fun p => w p x) f (𝓝 (w₀ x))) (x : I → Bool) :
    Tendsto (fun p => inhomogeneousSpinRow a η (δ p) bs (u p) (w p) x)
      f (𝓝 (inhomogeneousSpinRow a η δ₀ bs u₀ w₀ x)) := by
  induction bs generalizing w w₀ x with
  | nil => exact hw x
  | cons b bs ih =>
    exact tendsto_localR_at a b (hu.sub (hδ b))
      (fun y => ih (fun z => tendsto_localR_at a b (hu.add (hδ b)) hw z) y) x

/-- Convergence in the physical sector basis at arbitrary limiting shifts. -/
theorem inhomogeneousSectorTransfer_tendsto_sites (L M : ℕ) (η : ℂ)
    {α : Type*} {f : Filter α} {δ : α → Fin L → ℂ} {δ₀ : Fin L → ℂ}
    {u : α → ℂ} {u₀ : ℂ} (hδ : ∀ j, Tendsto (fun p => δ p j) f (𝓝 (δ₀ j)))
    (hu : Tendsto u f (𝓝 u₀)) :
    Tendsto (fun p => inhomogeneousSectorTransfer L M η (δ p) (u p))
      f (𝓝 (inhomogeneousSectorTransfer L M η δ₀ u₀)) := by
  apply tendsto_pi_nhds.mpr
  intro s
  apply tendsto_pi_nhds.mpr
  intro t
  have lifted (j : Option (Fin L)) : Tendsto (fun p => Option.elim' (0 : ℂ) (δ p) j) f
      (𝓝 (Option.elim' (0:ℂ) δ₀ j)) := by
    cases j with
    | none => exact tendsto_const_nhds
    | some j => exact hδ j
  let bs := (List.ofFn (id : Fin L → Fin L)).map some
  have term (b : Bool) := inhomogeneousSpinRow_tendsto_sites (η:=η) none bs lifted hu
    (w:=fun _ => auxKet b (basisAmplitude t)) (fun _ => tendsto_const_nhds) (addAux b (sectorBits s))
  exact (term false).add (term true)

end XXZ.Bethe
