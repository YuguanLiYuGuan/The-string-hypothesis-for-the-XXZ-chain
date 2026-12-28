import XXZ.FcConclusion
import XXZ.FcFiniteSpan

/-! For the zero-field open double row, the dependence on the spectral
parameter separates from the site shifts at each local matrix. The same
holds for the eigenvalues on the family of solutions of (F), since the
eigenvector at a solution works for all positive spectral parameters. -/

noncomputable section
open Matrix
namespace XXZ.Step37
open Bethe Step33

namespace HasFiniteSpan
variable {α : Type*}

private theorem weight (η : ℂ) (d : α → ℂ) :
    HasFiniteSpan (fun (u : FcParameter) a => Complex.sinh (u.val + d a) / Complex.sinh η) := by
  simp only [Complex.sinh_add, div_eq_mul_inv]
  exact ((separated (fun u : FcParameter => Complex.sinh u.val) (fun a => Complex.cosh (d a))).add
    (separated (fun u : FcParameter => Complex.cosh u.val) (fun a => Complex.sinh (d a)))).mul
      (fixed (fun _ => (Complex.sinh η)⁻¹))

variable {I : Type*} [DecidableEq I]

private theorem localEntry (i j : I) (η : ℂ) (d : α → ℂ)
    (w : FcParameter → α → SpinAmplitudes I)
    (hw : ∀ x, HasFiniteSpan (fun u a => w u a x)) (x : I → Bool) :
    HasFiniteSpan (fun u a => localR i j η (u.val + d a) (w u a) x) := by
  by_cases h : x i = x j
  · simp only [localR, ite_eq_left h, add_assoc]
    exact (weight η (fun a => d a + η)).mul (hw x)
  · simp only [localR, ite_eq_right h, swapSpin]
    exact ((weight η d).mul (hw x)).add (hw (x ∘ Equiv.swap i j))

private theorem row (i : I) (η : ℂ) (δ : α → I → ℂ) (bs : List I)
    (w : FcParameter → α → SpinAmplitudes I)
    (hw : ∀ x, HasFiniteSpan (fun u a => w u a x)) (x : I → Bool) :
    HasFiniteSpan (fun u a => inhomogeneousSpinRow i η (δ a) bs u.val (w u a) x) := by
  induction bs generalizing w x with
  | nil => exact hw x
  | cons j bs ih =>
    let z := fun (u : FcParameter) (a : α) => localR i j η (u.val + δ a j) (w u a)
    have hz : ∀ x, HasFiniteSpan (fun u a => z u a x) :=
      localEntry i j η (fun a => δ a j) w hw
    simp only [inhomogeneousSpinRow, sub_eq_add_neg]
    exact localEntry i j η (fun a => -δ a j)
      (fun u a => inhomogeneousSpinRow i η (δ a) bs u.val (z u a)) (ih z hz) x

theorem entry {L M : ℕ} (η : ℂ) (δ : α → Fin L → ℂ) (s t : Sector L M) :
    HasFiniteSpan (fun (u : FcParameter) a =>
      inhomogeneousSectorTransfer L M η (δ a) u.val s t) := by
  have h (b : Bool) := row none η (fun a => Option.elim' 0 (δ a))
    ((List.ofFn (id : Fin L → Fin L)).map some) (fun _ _ => auxKet b (basisAmplitude t))
    (fun _ => fixed _) (addAux b (sectorBits s))
  exact (h false).add (h true)

/-- The nonzero coordinate of the eigenvector can vary with the solution.
Express selection of this coordinate as a sum over the finite sector. -/
theorem eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : FcParameter → α → Matrix ι ι ℂ) (t : FcParameter → α → ℂ)
    (hA : ∀ i j, HasFiniteSpan (fun u a => A u a i j))
    (h : ∀ a, ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ u, A u a *ᵥ v = t u a • v) :
    HasFiniteSpan t := by
  choose v hv he using h
  have hn (a : α) : ∃ i, v a i ≠ 0 := by
    by_contra! hz
    exact hv a (funext hz)
  choose k hk using hn
  let c := fun (i : ι) (a : α) => if i = k a then (v a i)⁻¹ else 0
  have eq : t = fun u a => ∑ i, (A u a *ᵥ v a) i * c i a := by
    funext u a
    simp [c, he, mul_ite, mul_assoc, hk]
  rw [eq]
  refine sum Finset.univ (fun i u a => (A u a *ᵥ v a) i * c i a) (fun i => ?_)
  exact (sum Finset.univ (fun j u a => A u a i j * v a j)
    (fun j => (hA i j).mul (fixed (fun a => v a j)))).mul (fixed (c i))

end HasFiniteSpan

/-- Select a simultaneous transfer eigenvector for each solution of (F). -/
theorem SiteData.tau_span {n : ℕ} {η : ℝ} (H : SiteData n η) :
    HasFiniteSpan (fun u (a : H.Solutions) => H.tau a.val.1 a.val.2 u) := by
  let δ := fun a : H.Solutions => H.shifts a.val.1
  exact HasFiniteSpan.eigenvalue
    (fun u a => inhomogeneousSectorTransfer (2*n) n η (δ a) u.val)
    (fun u a => H.tau a.val.1 a.val.2 u)
    (HasFiniteSpan.entry η δ)
    (fun a => H.bethe _ a.property.1 _ (a.property.2.trans (H.coords _ a.property.1).symm))

/-- For a common transfer eigenvector at each generic solution, varying
the positive spectral parameter produces a finite-dimensional span of
functions on the solutions. -/
theorem SiteData.tau_finite {n : ℕ} {η : ℝ} (H : SiteData n η) :
    ∃ V : Submodule ℂ (H.Solutions → ℂ), FiniteDimensional ℂ V ∧
      ∀ u : FcParameter, (fun a : H.Solutions => H.tau a.val.1 a.val.2 u) ∈ V := by
  obtain ⟨V,hV,h⟩ := H.tau_span
  exact ⟨V, Module.Finite.of_fg hV, h⟩

end XXZ.Step37
