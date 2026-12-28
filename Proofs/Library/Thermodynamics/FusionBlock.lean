import XXZ.PhaseFourFusionTree

/-! Step 70 §3.1. The local hypotheses are the three strip estimates
on an arbitrary fixed enclosing block. No lower bound for Q is needed. -/
noncomputable section
open scoped Classical
namespace XXZ.Step70.Fusion
open Finset

structure Strip (f : Data) (x : ℤ → ℝ) (δ : ℝ) (i j : ℤ) : Prop where
  small : δ ≤ 1/64
  regular : ∀ b, i ≤ b → b ≤ j → f.Regular b
  product : ∀ a b, i ≤ a → b ≤ j → Allowed x a b → f.ProductBound δ a b
  left : ∀ a k b, i ≤ a → b ≤ j → Allowed x a b → Pivot x a k b → ‖f.cL a k b‖ ≤ δ
  right : ∀ a k b, i ≤ a → b ≤ j → Allowed x a b → Pivot x a k b → ‖f.cR a k b‖ ≤ δ

def Bad (f : Data) (x : ℤ → ℝ) (δ : ℝ) (d b : ℤ) :=
  Allowed x b (b+d) ∧ ¬f.Good δ b (b+d)

theorem count_le_one {x : ℤ → ℝ} (hx : Function.Injective x) {i j : ℤ} (ha : Allowed x i j)
    {f : Data} {δ : ℝ} (hs : Strip f x δ i j) {N : ℕ} {d : ℤ}
    (hi : i ≤ 0) (hj : N+d ≤ j+1) :
    ((range N).filter fun b : ℕ => Bad f x δ d b).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha' b hb'
  obtain ⟨am,ad,ag⟩ := mem_filter.mp ha'
  obtain ⟨bm,bd,bg⟩ := mem_filter.mp hb'
  rw [mem_range] at am bm
  have hstep (a k b : ℤ) (h1 : i ≤ a) (h2 : b ≤ j)
      (haa : Allowed x a b) (hk : Pivot x a k b) :
      (f.Good δ a k ∨ f.Good δ k b) ∧ (f.Good δ a b → f.Good δ a k ∧ f.Good δ k b) := by
    obtain ⟨hl,hr⟩ := hk.children haa
    have hu := hk.1
    have hv := hk.2.1
    exact f.propagate hs.small (hs.regular a h1 (by omega))
      (hs.regular k (by omega) (by omega)) (hs.regular b (by omega) h2)
      (hs.product a b h1 h2 haa) (hs.product a k h1 (by omega) hl)
      (hs.product k b (by omega) h2 hr) (hs.left a k b h1 h2 haa hk) (hs.right a k b h1 h2 haa hk)
  have he := (unique_bad hx ha hstep (a:=a) (b:=b) (d:=d)
    (by omega) (by omega) (by omega) (by omega) ad bd ag bg).1
  omega

/-- A finite enclosing interval always exists when all angular distances
are positive, distinct and arbitrarily close to zero in both tails. -/
theorem enclose (x : ℤ → ℝ) (hx : ∀ i, 0 < x i)
    (hl : ∀ ε > (0:ℝ), ∃ i < (0:ℤ), x i < ε)
    (hr : ∀ ε > (0:ℝ), ∀ j : ℤ, ∃ i > j, x i < ε)
    {b : ℤ} (hb : 0 ≤ b) :
    ∃ i j, i ≤ 0 ∧ b ≤ j ∧ Allowed x i j := by
  obtain ⟨k,hk,hmin⟩ := exists_min_image (Icc (0:ℤ) b) x ⟨0,mem_Icc.mpr ⟨le_rfl,hb⟩⟩
  obtain ⟨s,hs,hs'⟩ := hl (x k) (hx k)
  obtain ⟨t,ht,ht'⟩ := hr (x k) (hx k) b
  let l := (Icc s 0).filter (fun i => x i < x k)
  let r := (Icc b t).filter (fun j => x j < x k)
  have h1 : l.Nonempty := ⟨s,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hs.le⟩,hs'⟩⟩
  have h2 : r.Nonempty := ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨ht.le,le_rfl⟩,ht'⟩⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image l id h1
  obtain ⟨j,hj,hmi⟩ := exists_min_image r id h2
  obtain ⟨il,ix⟩ := mem_filter.mp hi
  obtain ⟨jr,jx⟩ := mem_filter.mp hj
  rw [mem_Icc] at il jr
  have hi' : i < 0 := lt_of_le_of_ne il.2 (fun h =>
    ix.not_ge (hmin i (mem_Icc.mpr ⟨h.ge,h.le.trans hb⟩)))
  refine ⟨i,j,il.2,jr.1,by omega,?_⟩
  intro a ai aj
  have h : x k ≤ x a := by
    by_contra! h
    rcases lt_or_ge a 0 with hn|hn
    · exact ai.not_ge (hmax a (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hn.le⟩,h⟩))
    rcases le_or_gt a b with ho|ho
    · exact h.not_ge (hmin a (mem_Icc.mpr ⟨hn,ho⟩))
    exact aj.not_ge (hmi a (mem_filter.mpr ⟨mem_Icc.mpr ⟨ho.le,by omega⟩,h⟩))
  exact ⟨ix.trans_le h,jx.trans_le h⟩

end XXZ.Step70.Fusion
