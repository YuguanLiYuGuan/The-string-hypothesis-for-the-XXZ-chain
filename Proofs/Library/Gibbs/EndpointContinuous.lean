import AnnalsGibbs.EndpointCut
import AnnalsGibbs.NormQuotContinuous

/-! For a fixed length adapt Paper117B.Periodic.word_cont to variation
of both complex parameters. The only nonvanishing needed for continuity
of the quotient entries is that of the normalizing scalar at the centre.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix
open scoped Matrix.Norms.L2Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic
set_option maxHeartbeats 900000

variable {m M n : ℕ} {T : Type*} [TopologicalSpace T] {s : T} {η v : T → ℂ}

theorem word_joint (m : ℕ) (x y : Bits n) {A : ℂ × ℂ → EndSpace m}
    (hA : Continuous A) :
    Continuous (fun z => word m z.1 z.2 x y (A z)) := by
  induction n generalizing A with
  | zero => simpa only [word,LinearMap.id_apply] using hA
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    simp only [word_cons,LinearMap.comp_apply]
    have hs : Continuous (fun z : ℂ × ℂ => localAction z.1 z.2 (A z) a b) := by
      have he := (localAction_continuous m continuous_fst continuous_snd a b).comp
        (continuous_id.prodMk hA)
      exact he
    exact ih x y hs

def wordEntry (m : ℕ) (p : Equiv.Perm (Fin n)) (i j : Coord m) (z : ℂ × ℂ) :
    Physical n := Matrix.of fun x y =>
    coords m (word m z.1 z.2 (words p x) (words p y) (unit j)) i

theorem wordEntry_continuous (m : ℕ) (p : Equiv.Perm (Fin n)) (i j : Coord m) :
    Continuous (wordEntry m p i j) := by
  apply continuous_matrix
  intro x y
  have h := word_joint m (words p x) (words p y) (continuous_const (y:=unit j))
  simp only [wordEntry,Matrix.of_apply,coords,LinearMap.coe_mk,AddHom.coe_mk]
  by_cases hi : i.val.1 = i.val.2
  · simp only [ite_eq_left hi]
    exact (h.matrix_elem i.val.1 i.val.2).sub (h.matrix_elem 0 0)
  simp only [ite_eq_right hi,sub_zero]
  exact h.matrix_elem i.val.1 i.val.2

theorem entry_eq_wordEntry (m : ℕ) (a w : ℂ) (p : Equiv.Perm (Fin n)) (i j : Coord m) :
    entry m a w p i j = ((Spin.scalar m a w)^n)⁻¹ • wordEntry m p i j (a,w) := by
  ext x y
  simp only [entry,wordEntry,action,Matrix.of_apply,Matrix.smul_apply,map_smul,Pi.smul_apply]

theorem entry_continuousAt (ha : ContinuousAt η s) (hw : ContinuousAt v s)
    (hg : scalar m (η s) (v s) ≠ 0) (p : Equiv.Perm (Fin n)) (i j : Coord m) :
    ContinuousAt (fun z => entry m (η z) (v z) p i j) s := by
  have hf : Continuous (fun z : ℂ × ℂ => Spin.scalar m z.1 z.2) := by
    unfold Spin.scalar S
    fun_prop
  have g := hf.continuousAt.comp (ha.prodMk hw)
  have h : ContinuousAt (fun z => Spin.scalar m (η z) (v z)) s := g
  have hu := (wordEntry_continuous m p i j).continuousAt.comp (ha.prodMk hw)
  simp only [entry_eq_wordEntry]
  have hh := ((h.pow n).inv₀ (pow_ne_zero _ hg)).smul hu
  exact hh

theorem W_continuousAt (ha : ContinuousAt η s) (hw : ContinuousAt v s)
    (hg : scalar (M+1) (η s) (v s) ≠ 0) (r adj : Bool) (n : ℕ) (i j : Coord (M+1)) :
    ContinuousAt (fun z => W M (η z) (v z) r adj n i j) s := by
  have he := entry_continuousAt ha hw hg (order r n) i j
  cases adj
  · exact he
  · exact he.star

#print axioms word_joint
#print axioms wordEntry_continuous
#print axioms entry_eq_wordEntry
#print axioms entry_continuousAt
#print axioms W_continuousAt
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end
