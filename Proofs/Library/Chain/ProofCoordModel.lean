import ProofCoordPhysical
import ProofPolynomialVecInputs
noncomputable section
namespace XXZ.Annals55.Coordinate
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
variable {U V R : Type} {L M : ℕ}

theorem input_exp (i : U) : Mode coords (fun x : Space U V R => x.1.1 i) :=
  ⟨Poly.proj coords (.inl (.inl i)),Poly.proj coords (.inr (.inl i))⟩

theorem input_var (i : V) : Poly coords (fun x : Space U V R => x.1.2 i) :=
  Poly.proj coords (.inl (.inr i))

theorem input_root (i : R) : Mode coords (fun x : Space U V R => x.2 i) :=
  ⟨Poly.proj coords (.inr (.inr (.inl i))),Poly.proj coords (.inr (.inr (.inr i)))⟩

abbrev Tags (L M : ℕ) := Σ s : Sector L M, ↥s.val
abbrev Param (L : ℕ) (V : Type) := ((Option (Fin L) → ℂ) × (V → ℂ))
abbrev Total (L M : ℕ) (V : Type) := Space (Option (Fin L)) V (Tags L M)

def per (L : ℕ) : Param L Unit ≃ₗ[ℂ] Parameters L where
  toFun x := (2 * x.1 none,fun i => x.1 (some i),x.2 ())
  invFun p := (fun i => Option.elim i (p.1/2) p.2.1,fun _ => p.2.2)
  left_inv x := by
    apply Prod.ext
    · funext i; cases i <;> simp [Option.elim]
    · rfl
  right_inv p := by apply Prod.ext _ (by rfl); change 2 * (p.1 / 2) = p.1; ring
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' a x := by ext <;> simp [smul_eq_mul] <;> ring

def op (L : ℕ) : Param L Bool ≃ₗ[ℂ] Open.Parameters L where
  toFun x := (2 * x.1 none,fun i => x.1 (some i),x.2 false,x.2 true)
  invFun p := (fun i => Option.elim i (p.1/2) p.2.1,fun b => if b then p.2.2.2 else p.2.2.1)
  left_inv x := by
    apply Prod.ext
    · funext i; cases i <;> simp [Option.elim]
    · funext b; cases b <;> rfl
  right_inv p := by apply Prod.ext _ (by rfl); change 2 * (p.1 / 2) = p.1; ring
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' a x := by ext <;> simp [smul_eq_mul] <;> ring

def z (s : Sector L M) (x : Total L M V) (i : s.val) := x.2 ⟨s,i⟩

theorem per_inputs (l : List (Fin L)) (s : Sector L M) :
    Inputs coords (family l) s (fun x : Total L M Unit => (per L x.1,z s x)) := by
  constructor
  · change Mode coords (fun x : Total L M Unit => 2 * x.1.1 none / 2)
    simp only [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℂ) ≠ 0)]
    exact input_exp none
  · exact fun i => input_exp (some i)
  · intro i
    change Mode coords (fun x : Total L M Unit => x.2 ⟨s,i⟩)
    exact input_root (U:=Option (Fin L)) (R:=Tags L M) ⟨s,i⟩

theorem op_inputs (l : List (Fin L)) (s : Sector L M) :
    Inputs coords (Open.family l) s (fun x : Total L M Bool => (op L x.1,z s x)) := by
  constructor
  · change Mode coords (fun x : Total L M Bool => 2 * x.1.1 none / 2)
    simp only [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℂ) ≠ 0)]
    exact input_exp none
  · exact fun i => input_exp (some i)
  · intro i
    change Mode coords (fun x : Total L M Bool => x.2 ⟨s,i⟩)
    exact input_root (U:=Option (Fin L)) (R:=Tags L M) ⟨s,i⟩

variable [Fintype V] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
   [FiniteDimensional ℂ Y]
def singleProj (e : Param L V ≃ₗ[ℂ] Y) (s : Sector L M) :
    Total L M V →L[ℂ] Params Y s :=
  let p : Total L M V →ₗ[ℂ] Params Y s :=
    { toFun := fun x => (e x.1,z s x)
      map_add' := fun _ _ => Prod.ext (map_add e _ _) rfl
      map_smul' := fun _ _ => Prod.ext (map_smul e _ _) rfl }
  p.toContinuousLinearMap

def singleLift (e : Param L V ≃ₗ[ℂ] Y) (s : Sector L M) :
    Params Y s →L[ℂ] Total L M V := by
  classical
  let p : Params Y s →ₗ[ℂ] Total L M V :=
    { toFun := fun x => (e.symm x.1,fun i => if h : i.1 = s then x.2 (h ▸ i.2) else 0)
      map_add' := by
        intro a b
        apply Prod.ext (map_add e.symm _ _)
        funext i
        simp only [Prod.snd_add, Pi.add_apply]
        split <;> simp
      map_smul' := by
        intro a b
        apply Prod.ext (map_smul e.symm _ _)
        funext i
        simp only [Prod.smul_snd, Pi.smul_apply]
        split <;> simp }
  exact p.toContinuousLinearMap

theorem single_inverse (e : Param L V ≃ₗ[ℂ] Y) (s : Sector L M) (y : Params Y s) :
    singleProj e s (singleLift e s y) = y := by
  apply Prod.ext
  · exact e.apply_symm_apply _
  · funext i
    simp [singleProj,singleLift,z]

#print axioms single_inverse
#print axioms per_inputs
#print axioms op_inputs
end XXZ.Annals55.Coordinate
end
