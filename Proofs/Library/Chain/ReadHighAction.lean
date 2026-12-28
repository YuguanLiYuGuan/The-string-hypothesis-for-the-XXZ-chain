import ReadHighLocal
import XXZ.PhaseFourSiteStripPartial

/-! We use matrix-valued amplitudes. The row is the extra height and each
column is independent. The two function arguments are the physical spin
and the number of down spins in the symmetric auxiliary tensor. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends.Reading
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 1400000
variable (c : Resonance.Model)

abbrev Amps (n : ℕ) := Bool → Fin (n+1) → Mat c.s

variable {n : ℕ}

def extra (e r : ℂ) (f : Amps c n) : Amps c n :=
  fun q i => ∑ p : Bool, step c e r q p * f p i

def physical (w : ℂ) (f : Amps c n) : Amps c n :=
  fun q i => ∑ p : Bool, ∑ j : Fin (n+1), Spin.L n (c.eta 0) w (i,q) (j,p) • f p j

def auxiliary (e v : ℂ) (f : Amps c n) : Amps c n :=
  fun q i => ∑ j, R c e v n i j * f q j

def firstR (e v : ℂ) (F : Bool → Amps c n) : Bool → Amps c n :=
  fun x q i => ∑ y : Bool, step c e v x y * F y q i

def lastL (u : ℂ) (F : Bool → Amps c n) : Bool → Amps c n :=
  fun x q i => mix c u x q (F x q i) (F q x i)

def total (x : Bool) (i : Fin (n+1)) : Fin (n+1+1) :=
  ⟨i.val+x.toNat, by cases x <;> simp; omega⟩

def separate (f : Amps c (n+1)) : Bool → Amps c n :=
  fun x q i => f q (total x i)

theorem separate_inj : Function.Injective (separate c (n:=n)) := by
  intro f g h
  funext q i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact congrFun (congrFun (congrFun h false) q) 0
  · exact congrFun (congrFun (congrFun h true) q) j

theorem split_extra (e r : ℂ) (f : Amps c (n+1)) :
    separate c (extra c e r f) = fun x => extra c e r (separate c f x) := rfl

theorem firstR_smul (e v z : ℂ) (F : Bool → Amps c n) :
    z • firstR c e v F = firstR c e v (z • F) := by
  funext x q i
  simp only [firstR,Pi.smul_apply,Finset.smul_sum,mul_smul_comm]

theorem extra_smul (e r z : ℂ) (f : Amps c n) :
    z • extra c e r f = extra c e r (z • f) := by
  funext q i
  simp only [extra,Pi.smul_apply,Finset.smul_sum,mul_smul_comm]

theorem auxiliary_smul (e v z : ℂ) (f : Amps c n) :
    z • auxiliary c e v f = auxiliary c e v (z • f) := by
  funext q i
  simp only [auxiliary,Pi.smul_apply,Finset.smul_sum,mul_smul_comm]

theorem disjoint_first (e v w : ℂ) (F : Bool → Amps c n) :
    firstR c e v (fun x => physical c w (F x)) =
    fun x => physical c w (firstR c e v F x) := by
  funext x q i
  simp only [firstR,physical,Fintype.sum_bool,Finset.mul_sum,mul_add,mul_smul_comm,
    smul_add,Finset.sum_add_distrib]
  abel

theorem disjoint_last (e v u : ℂ) (F : Bool → Amps c n) :
    (fun x => auxiliary c e v (lastL c u F x)) =
    lastL c u (fun x => auxiliary c e v (F x)) := by
  funext x q i
  by_cases h : x = q <;> simp only [auxiliary,lastL,mix,h,ite_true,ite_false,
    mul_add,mul_smul_comm,Finset.sum_add_distrib,Finset.smul_sum]

theorem first_exchange (e v u : ℂ) (F : Bool → Amps c n) :
    firstR c e v (fun x => extra c e (v+u) (lastL c u F x)) =
    lastL c u (fun x => extra c e (v+u) (firstR c e v F x)) := by
  funext x q i
  have h (y p : Bool) := congrArg (fun A : Mat c.s => A * F y p i) (local_exchange c e v u x q y p)
  have h₁ := h false false
  have h₂ := h false true
  have h₃ := h true false
  have h₄ := h true true
  cases x <;> cases q <;>
    simp only [firstR,extra,lastL,Fintype.sum_bool,mix,Bool.false_eq_true,Bool.true_eq_false,
      ite_true,ite_false,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_add,Matrix.mul_assoc]
        at h₁ h₂ h₃ h₄ ⊢ <;>
    linear_combination (norm:=abel) h₁ + h₂ + h₃ + h₄

#print axioms first_exchange
end XXZ.StringsIX.Highest.Ends.Reading
end
