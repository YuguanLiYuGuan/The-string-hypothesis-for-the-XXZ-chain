import StringsIX.VarIXInsert
import StringsIX.VarIXBulk

/-! From a single local matrix at each length to the family of translates.
The orientation determines which exterior identity is on the left.
The index i always denotes the leftmost physical site of the support. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n N m R k : ℕ} {B C γ : ℝ} {H : Product.State}
variable {δ D : ℝ} {A : Translates} {X : (k : ℕ) → Physical (k+1)}

/-- A translated matrix, allowing a choice of tensor order. -/
def Inserted (k : ℕ) (X : Physical (k+1)) (i : ℕ) (Y : Physical n) : Prop :=
  ∃ (r : Bool) (l t : ℕ) (e : l+(k+1)+t = n),
    offset r l t = i ∧ Y = (e ▸ insertAt r l t X)

theorem insert_length (r : Bool) (i : Fin (n-k)) :
    (if r then n-(i.val+k+1) else i.val) + (k+1) +
      (if r then i.val else n-(i.val+k+1)) = n := by
  cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

def translates (r : Bool) (X : (k : ℕ) → Physical (k+1)) : Translates :=
  fun n k i => insert_length r i ▸ insertAt r
    (if r then n - (i.val+k+1) else i.val)
    (if r then i.val else n - (i.val+k+1)) (X k)

theorem translates_inserted (r : Bool) (X : (k : ℕ) → Physical (k+1))
    (n k : ℕ) (i : Fin (n-k)) : Inserted k (X k) i.val (translates r X n k i) := by
  refine ⟨r,if r then n-(i.val+k+1) else i.val,
    if r then i.val else n-(i.val+k+1),insert_length r i,?_,rfl⟩
  cases r <;> simp [offset]

theorem Inserted.bounds {Y : Physical n} {i : ℕ} {U : Physical (k+1)}
    (h : Inserted k U i Y) (hH : ∀ n, IsSelfAdjoint (H n))
    (hc : 0 < C) (hcut : Cut (root H) C)
    (hU : ∀ x y, U x y ≠ 0 → Bethe.numberDown x = Bethe.numberDown y) :
    ActsOn n i (i+k) Y ∧ ‖Y‖ ≤ ‖U‖ ∧
      freeNorm (root H) Y ≤ C * freeNorm (root H) U ∧
      freeNorm (root H) Yᴴ ≤ C * freeNorm (root H) Uᴴ := by
  obtain ⟨r,l,t,e,hi,hy⟩ := h
  subst n i Y
  exact ⟨insert_support r l t hU,insert_norm r l t U,insert_freeNorm hH hc hcut r l t U⟩

/-- Local hypotheses on O at length k+1, before tensoring with identities. -/
structure LocalReturns (H : Product.State) (X : (k : ℕ) → Physical (k+1))
    (B δ : ℝ) : Prop where
  charge : ∀ k x y, X k x y ≠ 0 → Bethe.numberDown x = Bethe.numberDown y
  bound : ∀ k, ‖X k‖ ≤ B
  decay : ∀ k, freeNorm (root H) (X k) ≤ B * Real.exp (-δ*k)
  adjoint : ∀ k, freeNorm (root H) (X k)ᴴ ≤ B * Real.exp (-δ*k)

theorem LocalReturns.inserted (h : LocalReturns H X B δ) (hH : ∀ n, IsSelfAdjoint (H n))
    (hb : 0 ≤ B) (hd : 0 < D) (hcut : Cut (root H) D)
    (ha : ∀ (n k : ℕ) (i : Fin (n-k)), Inserted k (X k) i.val (A n k i)) :
    Returns H A ((1+D)*B) δ := by
  have he (n k : ℕ) (i : Fin (n-k)) := (ha n k i).bounds hH hd hcut (h.charge k)
  have hm (k : ℕ) : D * (B * Real.exp (-δ*k)) ≤ (1+D)*B * Real.exp (-δ*k) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hb) (Real.exp_pos _).le
  refine ⟨fun n k i => (he n k i).1,?_,?_,?_⟩
  · intro n k i
    exact ((he n k i).2.1.trans (h.bound k)).trans
      (le_mul_of_one_le_left hb (le_add_of_nonneg_right hd.le))
  · intro n k i
    exact (he n k i).2.2.1.trans ((mul_le_mul_of_nonneg_left (h.decay k) hd.le).trans (hm k))
  · intro n k i
    exact (he n k i).2.2.2.trans ((mul_le_mul_of_nonneg_left (h.adjoint k) hd.le).trans (hm k))

theorem LocalReturns.translates (h : LocalReturns H X B δ) (hH : ∀ n, IsSelfAdjoint (H n))
    (hb : 0 ≤ B) (hd : 0 < D) (hcut : Cut (root H) D) (r : Bool) :
    Returns H (translates r X) ((1+D)*B) δ :=
  h.inserted hH hb hd hcut (translates_inserted r X)

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.insert_length
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.translates_inserted
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Inserted.bounds
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.LocalReturns.inserted
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.LocalReturns.translates
end XXZ.AnnalsGibbs.Gibbs.Centered
end
