import XXZ.Finite

/-! Zero-boundary-field double row with homogeneous normalization.
Each local six-vertex matrix is divided by sinh η. The outward row uses
u - δⱼ and the returning row uses u + δⱼ. -/

noncomputable section
namespace XXZ.Bethe

variable {I : Type*} [DecidableEq I]

/-- Local operators act on amplitudes in the spin-configuration basis. -/
abbrev SpinAmplitudes (I : Type*) := (I → Bool) → ℂ

def swapSpin (i j : I) (w : SpinAmplitudes I) : SpinAmplitudes I :=
  fun x => w (x ∘ Equiv.swap i j)

def localR (i j : I) (η u : ℂ) (w : SpinAmplitudes I) : SpinAmplitudes I :=
  fun x => if x i = x j then Complex.sinh (u+η)/Complex.sinh η*w x else
    Complex.sinh u/Complex.sinh η*w x + swapSpin i j w x

theorem swapSpin_twice (i j : I) (w : SpinAmplitudes I) : swapSpin i j (swapSpin i j w) = w := by
  funext x
  exact congrArg w (funext fun z => congrArg x (Equiv.swap_apply_self i j z))

/-- The local six-vertex operator, with composition as multiplication. -/
def spinR (a b : I) (η u : ℂ) : Function.End (SpinAmplitudes I) := localR a b η u

theorem spinR_symm (a b : I) (η u : ℂ) : spinR a b η u = spinR b a η u := by
  funext w x
  change (if x a = x b then _ else _ + w (x ∘ Equiv.swap a b)) =
    (if x b = x a then _ else _ + w (x ∘ Equiv.swap b a))
  rw [Equiv.swap_comm b a]
  by_cases h : x a = x b
  · simp only [h,if_pos rfl]
  · simp only [h,Ne.symm h,if_false]

def spinRow (a : I) (η : ℂ) : List I → ℂ → SpinAmplitudes I → SpinAmplitudes I
  | [], _, w => w
  | b::bs, u, w => localR a b η u (spinRow a η bs u (localR a b η u w))

def addAux (s : Bool) (x : I → Bool) : Option I → Bool
  | none => s
  | some i => x i

def auxKet (s : Bool) (w : SpinAmplitudes I) : SpinAmplitudes (Option I) :=
  fun x => if x none = s then w (x ∘ some) else 0

def partialTrace (Q : SpinAmplitudes (Option I) → SpinAmplitudes (Option I))
    (w : SpinAmplitudes I) (x : I → Bool) : ℂ :=
  Q (auxKet false w) (addAux false x) + Q (auxKet true w) (addAux true x)

def sectorBits {L M : ℕ} (s : Sector L M) : Fin L → Bool := fun j => decide (j ∈ s.1)

def basisAmplitude {L M : ℕ} (s : Sector L M) : SpinAmplitudes (Fin L) :=
  fun x => if x = sectorBits s then 1 else 0

/-- The newly added physical site encloses the previous double row,
with opposite shifts on the two occurrences of its R matrix. -/
def inhomogeneousSpinRow (a : I) (η : ℂ) (δ : I → ℂ) :
    List I → ℂ → SpinAmplitudes I → SpinAmplitudes I
  | [], _, w => w
  | b :: bs, u, w =>
      localR a b η (u - δ b)
        (inhomogeneousSpinRow a η δ bs u (localR a b η (u + δ b) w))

@[simp] theorem inhomogeneousSpinRow_zero (a : I) (η : ℂ) (bs : List I)
    (u : ℂ) (w : SpinAmplitudes I) :
    inhomogeneousSpinRow a η 0 bs u w = spinRow a η bs u w := by
  induction bs generalizing w with
  | nil => rfl
  | cons b bs ih =>
    simp only [inhomogeneousSpinRow, Pi.zero_apply, sub_zero, add_zero, ih, spinRow]

/-- Tracing over the two auxiliary spin values gives the physical transfer
matrix; δ is defined only on the L physical sites. -/
def inhomogeneousSectorTransfer (L M : ℕ) (η : ℂ) (δ : Fin L → ℂ) (u : ℂ) :
    Matrix (Sector L M) (Sector L M) ℂ :=
  fun s t => partialTrace
    (inhomogeneousSpinRow none η (Option.elim' 0 δ)
      ((List.ofFn (id : Fin L → Fin L)).map some) u)
    (basisAmplitude t) (sectorBits s)

end XXZ.Bethe
