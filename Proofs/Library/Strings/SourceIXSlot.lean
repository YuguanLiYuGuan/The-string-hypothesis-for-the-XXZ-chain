import StringsIX.SourceIXDecompose

/-! The extra height acts on a separate factor. Moving it past the thermal sites uses linearity only. -/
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
variable {ι : Type} [DecidableEq ι] (m k : ℕ) (u : ι → ℂ) (l : List ι)
  (x : ι → Bool)

def slotPass : SpinAmplitudes ι →ₗ[ℂ] Aux ι where
  toFun w := Step61.Site.Fusion.pass m (c.eta 0) u l (slot k w)
  map_add' f g := by
    rw [show slot k (f+g) = slot k f + slot k g from map_add (slotMap k) f g,pass_add]
  map_smul' z f := by
    rw [show slot k (z • f) = z • slot k f from map_smul (slotMap k) z f,pass_smul]
    rfl

def indexAction (A : Mat c.s) (w : Fin c.s → SpinAmplitudes ι) (i : Fin c.s) :=
  ∑ r : Fin c.s, A i r • w r

def thermal (w : Fin c.s → SpinAmplitudes ι) :=
  passOne c m u l x (fun i => slot k (w i))

theorem thermal_add (f g : Fin c.s → SpinAmplitudes ι) :
    thermal c m k u l x (f+g) = thermal c m k u l x f + thermal c m k u l x g := by
  funext j i
  exact congrFun (congrFun (map_add (slotPass c m k u l) (f i) (g i)) j) x

theorem thermal_scalar (t : ℂ) (f : Fin c.s → SpinAmplitudes ι) :
    thermal c m k u l x (t • f) = t • thermal c m k u l x f := by
  funext j i
  exact congrFun (congrFun (map_smul (slotPass c m k u l) t (f i)) j) x

theorem thermal_matrix (A : Mat c.s) (f : Fin c.s → SpinAmplitudes ι) (j : ℕ) :
    thermal c m k u l x (indexAction c A f) j = A *ᵥ thermal c m k u l x f j := by
  funext i
  change slotPass c m k u l (∑ r, A i r • f r) j x =
    ∑ r, A i r * slotPass c m k u l (f r) j x
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

#print axioms thermal_add
#print axioms thermal_scalar
#print axioms thermal_matrix
end XXZ.StringsIX.Highest.Join
end
