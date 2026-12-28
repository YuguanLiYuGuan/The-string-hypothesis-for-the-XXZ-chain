import StringsIX.CenterInsert
import StringsIX.VarIXUniform

/-! Identification of the truncated sum at cutoff L with the full
one-pass contribution to the endpoint trace. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 970000
variable (c : Model) {n i d l : ℕ}

open Bond
variable (r a : Bool)

def localOps (k : ℕ) := orient r (c.O a (k+1))

def index (r : Bool) (n : ℕ) : Equiv.Perm (Fin n) := if r then 1 else Fin.revPerm

def array : Translates :=
  fun n k i => atSites (order r n) (index r (n-k) i).val (c.O a (k+1))

theorem atSites_cast (l i : ℕ) (X : Physical d) (e : l+d+i = n) :
    atSites (order r n) i X = (e ▸ insertAt r l i (orient r X)) := by
  subst n
  exact atSites_orient r l i X

theorem array_inserted (n k : ℕ) (i : Fin (n-k)) :
    Inserted k (c.localOps r a k) i.val (c.array r a n k i) := by
  let j := (index r (n-k) i).val
  have hl : j < n-k := (index r (n-k) i).isLt
  have he : n-(k+1+j)+(k+1)+j = n := by omega
  refine ⟨r, n-(k+1+j),j,he,?_,atSites_cast r _ _ _ he⟩
  cases r <;> simp [offset,j,index,Fin.rev]
  omega

theorem sum_length (n k : ℕ) :
    ∑ i, c.array r a n k i =
    ∑ i ∈ range (n-k), atSites (order r n) i (c.O a (k+1)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => atSites (order r n) i (c.O a (k+1)))]
  exact Equiv.sum_comp (index r _) (fun i : Fin (n-k) => atSites (order r n) i.val (c.O a (k+1)))

theorem main_returns (n : ℕ) (μ : ℂ) :
    mainTerm (c.array r a n) n μ =
      c.returnOp a (order r n) - ((n:ℂ)*μ) • 1 := by
  rw [mainTerm,returnOp_lengths]
  simp_rw [c.sum_length r a n]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑ i ∈ range (n-k),
    atSites (order r n) i (c.O a (k+1)))]

#print axioms array_inserted
#print axioms sum_length
#print axioms main_returns
end XXZ.StringsIX.Resonance.Model
end
