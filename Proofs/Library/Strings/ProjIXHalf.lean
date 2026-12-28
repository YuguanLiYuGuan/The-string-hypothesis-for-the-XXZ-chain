import StringsIX.ProjIXColumn
import StringsIX.SpinImpField
import StringsIX.SpinImpRows
import StringsIX.SpinImpBond

/-! Keep both physical indices of the thermal column. Its scalar
normalization is exactly the product over the paired local operators. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)


open Matrix Charge Charge.Grid Impurity

theorem same_weight (z : ℝ) (a : Bool) : spinWeight z a = Highest.weight z a := by
  rw [spin_field]
  cases a <;> simp [Highest.weight,Complex.ofReal_exp] <;> congr 1 <;> ring

theorem bare_half (x y : Fin n → Charge.Pair) (b : Variables n) (d a : Bool) :
    direct (entries (spins (weights c) b) x y) d a =
      half c b (Pi.single (groups n y) 1) d a (groups n x) := by
  let W := weights c
  let r := shifted W (ColumnTrace.shift W b) 1 0
  have ho : outsideList (List.finRange n) (groups n x) (groups n y) :=
    fun i h => False.elim (h (by simp))
  have hh := ordered_factor W 1 r (groups n x) (groups n y) (List.finRange n)
    (List.nodup_finRange n) (finTwoEquiv.symm d) (finTwoEquiv.symm a)
  rw [ite_eq_left ho] at hh
  rw [funext (spin_entries W b x y),rename_direct,funext (bare_packet W 1 0 b x y),
    direct_smul,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Charge.factor_two,inv_pow]
  change (normPair c n)⁻¹ * parts W 1 r (groups n x) (groups n y) (List.finRange n)
    (finTwoEquiv.symm d) (finTwoEquiv.symm a) = _
  rw [← hh,half,div_eq_inv_mul]
  cases d <;> cases a <;> rfl

theorem singled (b : Variables n) (x y : Fin n → Charge.Pair) (d a : Bool)
    (j k : Fin c.s) :
    half c b (fun t => (Pi.single (k,groups n y) 1 : Vec c n) (j,t)) d a (groups n x) =
      if j = k then direct (entries (spins (weights c) b) x y) d a else 0 := by
  split
  · subst j
    rw [bare_half]
    have hu : (fun t => (Pi.single (k,groups n y) 1 : Vec c n) (k,t)) =
        (Pi.single (groups n y) 1 : Singlet.State n → ℂ) := by
      funext t
      simp [Pi.single_apply]
    rw [hu]
  · rename_i h
    have he : (fun t => (Pi.single (k,groups n y) 1 : Vec c n) (j,t)) =
        (0:Singlet.State n → ℂ) := by
      funext t
      simp [h]
    rw [he]
    have ht := add_half c b d a 0 0 (groups n x) 1
    simpa using ht

#print axioms same_weight
#print axioms bare_half
#print axioms singled
end XXZ.StringsIX.Highest
end
