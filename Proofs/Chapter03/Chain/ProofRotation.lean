import ProofRotationNorm
import ProofTraceXXZ
import ProofDivision

/-! The differentiated position is arbitrary. A cyclic relabelling makes
it the first site and preserves both weighted norms in the product state. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass.Periodic
open AnnalsGibbs Finset Matrix Product
open StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Opp (chainK chainError wordSite wordSite_append path path_length path_join
  chainK_append chainK_nil Both)
open scoped Matrix.Norms.L2Operator
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1200000
variable {L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ} {z Δ : ℝ}

/-- New site j is old site j+k modulo L. -/
def cycle (k : Fin L) : Equiv.Perm (Fin L) :=
  letI : NeZero L := ⟨Nat.ne_of_gt k.pos⟩
  Equiv.addRight k

theorem rotated_path (k : Fin L) (x y : Bits L) :
    path false (words (cycle k) x) (words (cycle k) y) = (path false x y).rotate k.val := by
  let _ : NeZero L := ⟨Nat.ne_of_gt k.pos⟩
  change List.ofFn (fun i : Fin L => (x (i+k),y (i+k))) =
    (List.ofFn fun i : Fin L => (x i,y i)).rotate k.val
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [List.getElem_rotate,List.getElem_ofFn,List.getElem_ofFn]
  have he : (⟨i, by simpa using hi⟩ : Fin L) + k =
      ⟨(i+k.val) % (List.ofFn fun j : Fin L => (x j,y j)).length, by
        rw [List.length_ofFn]; exact Nat.mod_lt _ k.pos⟩ := by
    apply Fin.ext
    simp [Fin.val_add]
  simp only [he]

theorem rotate_trace (H : Letter → ℂ → Matrix ι ι ℂ) (w : List Letter) {j : ℕ} (hj : j < w.length) :
    Matrix.trace (wordSite H 0 w j) = Matrix.trace (wordSite H 0 (w.rotate j) 0) := by
  obtain ⟨a,b,c,ha,hb,h⟩ : ∃ a b c : List Letter, a.length = j ∧ b.length = 1 ∧ w = a ++ b ++ c := by
    refine ⟨w.take j,(w.drop j).take 1,(w.drop j).drop 1,
      by simp [min_eq_left hj.le],by rw [List.length_take,List.length_drop,min_eq_left (by omega)],?_⟩
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  rw [h,← ha,wordSite_append _ _ _ _ _ hb,List.append_assoc,List.rotate_append_length_eq]
  have hs := wordSite_append H 0 [] b (c ++ a) hb
  simp only [List.nil_append,List.length_nil,chainK_nil,mul_one,chainK_append] at hs
  rw [List.append_assoc,hs,Matrix.trace_mul_comm,Matrix.mul_assoc]

/-- Trace of the term obtained by differentiating the k-th physical site. -/
def atSite (H : Letter → ℂ → Matrix ι ι ℂ) (k : Fin L) : Physical L :=
  ∑ i, siteR H 0 L false i i k

theorem atSite_entry (k : Fin L) (x y : Bits L) :
    atSite H k x y = Matrix.trace (wordSite H 0 (path false x y) k.val) := by
  simp only [atSite,Matrix.sum_apply,site_entry,Matrix.trace,Matrix.diag_apply]

theorem term_word (l n : ℕ) (x y : Bits (1+l+n)) :
    term H l n x y = Matrix.trace (wordSite H 0 (path false x y) 0) := by
  let p := Product.first false (1+l) n x
  let q := Product.first false (1+l) n y
  let a := path false (Product.first false 1 l p) (Product.first false 1 l q)
  let b := path false (Product.last false 1 l p) (Product.last false 1 l q)
  let c := path false (Product.last false (1+l) n x) (Product.last false (1+l) n y)
  have ha : a.length = 1 := path_length ..
  have h : path false x y = a ++ b ++ c := by
    rw [path_join (n:=1+l) (m:=n),path_join (n:=1) (m:=l)]
  have hs := wordSite_append H 0 [] a (b ++ c) ha
  simp only [List.nil_append,List.length_nil,chainK_nil,mul_one,chainK_append] at hs
  rw [h,List.append_assoc,hs,trace_entry]
  simp only [chainError,mul_zero,zero_smul,sub_zero]
  rfl

theorem atSite_rotate {l n : ℕ} (k : Fin (1+l+n)) :
    atSite H k = permute (cycle k) (term H l n) := by
  ext x y
  rw [atSite_entry,permute,Matrix.of_apply,term_word,rotated_path]
  exact rotate_trace H _ (by rw [path_length]; exact k.isLt)

theorem sum_sites (h : StringsIX.Returns.Smooth H) (L : ℕ) :
    HasDerivAt (Division.row H L) (∑ k : Fin L, atSite H k) 0 := by
  have he : Division.dot H L = ∑ k : Fin L, atSite H k := by
    simp only [Division.dot,atSite,← derC_zero,derC_sum h]
    rw [Finset.sum_comm]
  rw [← he]
  exact Division.row_deriv h L

theorem derivative_sites (W : Q.Weights) (m L : ℕ) (u : ℂ) :
    let H := localF W.s m W.η (AxisPair.par W m u)
    HasDerivAt (Steps.passP W m L u) (∑ k : Fin L, atSite H k) 0 := by
  let H := localF W.s m W.η (AxisPair.par W m u)
  have hs : StringsIX.Returns.Smooth H := fun a i j =>
    (PairAxis.localF_analytic (f:=W.s) (fun x => Differentiable.analyticAt
      (fun t => (W.deriv t).differentiableAt : Differentiable ℂ W.s) x)
      m W.η (AxisPair.par W m u) a i j).differentiableAt
  rw [show Steps.passP W m L u = Division.row H L from funext (Steps.passP_pass W m L u)]
  exact sum_sites hs L

theorem bound_at_site (h : Estimate H e f z Δ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ (l n : ℕ) (k : Fin (1+l+n)),
      Both (rootAt 0 z Δ) (atSite H k - permute (cycle k) (retained H e f l n))
        (C * (Real.exp (-γ*n) + Real.exp (-γ*l))) := by
  obtain ⟨C,γ,hC,hγ,hb⟩ := h
  refine ⟨C,γ,hC,hγ,fun l n k => ?_⟩
  rw [atSite_rotate]
  exact (permute_both _ (term H l n - retained H e f l n)).mpr (hb l n)

#print axioms rotate_trace
#print axioms atSite_rotate
#print axioms sum_sites
#print axioms derivative_sites
#print axioms bound_at_site
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass.Periodic
end
