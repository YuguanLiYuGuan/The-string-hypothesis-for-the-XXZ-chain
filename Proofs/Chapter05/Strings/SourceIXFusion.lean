import StringsIX.SourceIXSplit
import StringsIX.SourceIXInsert

/-! Fusion law before the scalar twist. The quantum determinant of the extra site multiplies only the lower trace. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Matrix 
open Step61.Site.Fusion.Spin hiding localAction
variable {ι : Type} [DecidableEq ι] (e v : ℂ) (u : ι → ℂ) (l : List ι)
  (m k : ℕ) (z : ℂ) (w : Fin c.s → SpinAmplitudes ι)

def fundamental :=
  attachStep c e v u l m false w + z • attachStep c e v u l m true w

theorem composition (hl : l.Nodup) (x : ι → Bool) (i : Fin c.s) :
    row c e v u l x m z (fundamental c e v u l m z w) i =
    pair c e v u l x m z w i false + pair c e v u l x m z w i true := by
  have ho (k : ℕ) : part c e v u l x m k (fundamental c e v u l m z w) =
      term c e v u l x m k false w + z • term c e v u l x m k true w := by
    rw [inserted c e v u l m k false w hl,inserted c e v u l m k true w hl]
    let f := attachStep c e v u l m false w
    let g := attachStep c e v u l m true w
    change operation c e v m k (Join.thermal c m k u l x (f+z • g)) =
      operation c e v m k (Join.thermal c m k u l x f) +
        z • operation c e v m k (Join.thermal c m k u l x g)
    rw [thermal_add,thermal_scalar]
    simp only [operation,Pi.add_apply,Matrix.mulVec_add,Pi.smul_apply,
      Matrix.mulVec_smul,Finset.smul_sum,sum_add_distrib]
  unfold row pair
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [ho,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Bool.toNat_false,Bool.toNat_true,
    Nat.add_zero,pow_succ]
  ring

theorem fusion (hl : l.Nodup) (x : ι → Bool) (i : Fin c.s) :
    row c e v u l x (m+1) z (fundamental c e v u l (m+1) z w) i =
      bulk (c.eta 0) u l (m+1) * row c e v u l x (m+2) z w i +
      z * detWeight c e (v+m*c.eta 0) * bulk (c.eta 0) u l (m+2) *
        row c e v u l x m z w i :=
  (composition c e v u l (m+1) z w hl x i).trans (split c e v u l x hl m z w i)

#print axioms composition
#print axioms fusion
end XXZ.StringsIX.Highest.Join
end
