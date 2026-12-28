import XXZ.PhaseFourHardyCompressed
import XXZ.PhaseFourHardyDiv
import XXZ.PhaseFourHardyRead
import XXZ.PhaseFourHardyDerivative

/-! The Hilbert-space construction on a finite cyclic cover. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)


local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {ι : Type} [Fintype ι]
local notation "F" => EuclideanSpace ℂ ι
local notation "Mat" => F →L[ℂ] F
variable {d : ℕ} {a : T} {V B : C(T,EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)}

structure Cycle (d : ℕ) (a : T) (V B : C(T,Mat)) : Prop where
  pos : 0 < d
  prim : IsPrimitiveRoot (fourier 1 a) d
  finite : (generator a V)^d = 1
  analytic : Preserves (generator a V)
  weight : Preserves (times B)
  regular : IsUnit (times B)
  reverse : ∀ x, times B x ∈ positive → x ∈ positive
  symmetry : ∀ t, star (B t) = B (-t)
  compat : ∀ t, B (t+a)*V t = star (V (-(t+a)))*B t

theorem up_commute (h : Cycle d a V B) (x : Loop F) :
    shift d (generator a V x) = generator a V (shift d x) := by
  rw [gen_shift,(plusminus h.prim).1,one_smul]

theorem down_commute (h : Cycle d a V B) (x : Loop F) :
    shift (-(d:ℤ)) (generator a V x) = generator a V (shift (-(d:ℤ)) x) := by
  rw [gen_shift,(plusminus h.prim).2,one_smul]

def value (Q : Loop F →L[ℂ] Loop F) : invariants Q →ₗ[ℂ] (ι → ℂ) where
  toFun x := (coef 0 x.val).ofLp
  map_add' x y := by simp
  map_smul' c x := by simp

set_option maxHeartbeats 1500000 in
def Cycle.sections (h : Cycle d a V B) : Sections (invariants (generator a V)) ι where
  form := compressed _ (form B)
  hermitian := compressed_self (form_self h.symmetry)
  invertible := compressed_unit h.pos h.finite (flip_unit.mul h.regular) (gen_adjoint h.compat)
  up := onFixed _ (up_commute h)
  down := onFixed _ (down_commute h)
  left := by
    intro x
    apply Subtype.ext
    change shift (-(d:ℤ)) (shift d x.val) = x.val
    rw [shift_add,neg_add_cancel,shift_zero]
  bounded := (onFixed_le _).trans (shift_le _)
  adj := onFixed_adjoint _ (form_shift _ _)
  P := analyticPart _
  N := zeroPart _
  closed := zero_closed
  sub := inf_le_left
  read := value _
  onto v := by
    obtain ⟨x,hx,he⟩ := onto h.pos h.finite h.analytic (WithLp.toLp 2 v)
    exact ⟨x,hx,congrArg WithLp.ofLp he⟩
  vanish x hx := by
    change (coef 0 x.val).ofLp = 0 ↔ _ ∧ coef 0 x.val = 0
    exact ⟨fun he => ⟨hx,PiLp.ext (congrFun he)⟩,fun he => by rw [he.2];rfl⟩
  divide x hx := by
    have hc := (fixed_iff _).mp x.property
    let y := shift (-(d:ℤ)) x.val
    have hm : y ∈ invariants (generator a V) := by
      rw [fixed_iff]
      exact (down_commute h x.val).symm.trans (congrArg (shift _) hc)
    refine ⟨⟨y,hm⟩,divide_positive h.prim (fun u hu => (h.analytic u hu).2)
      x.val hx.1 hx.2 hc,?_⟩
    apply Subtype.ext
    change shift d (shift (-(d:ℤ)) x.val) = x.val
    rw [shift_add,add_neg_cancel,shift_zero]
  center x hx y hy := by
    rw [pairing]
    change ⟪x.val,flip (times B y.val)⟫ = _
    rw [on_positive (x:=x.val) hx (h.weight y.val hy).1,(h.weight y.val hy).2,
      EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  annihilator y hy := by
    apply annihilate h.pos h.finite h.analytic (gen_adjoint h.compat) h.reverse y
    exact fun x hx => (pairing x y).symm.trans (hy x hx)

end XXZ.Step65.Hardy
end
