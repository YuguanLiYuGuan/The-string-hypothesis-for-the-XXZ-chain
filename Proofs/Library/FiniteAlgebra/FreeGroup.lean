import XXZ.PhaseThreeFreeSlots
import XXZ.PhaseThreeFreeMonomials

/-! Step 60, free point §§5–6. Group the spectral points in (8) by
single modes and the remaining pairs. Off the designated group a factor
of the row vanishes. On it, use the explicit single and derivative
formulas before inserting the first-order data from (5). -/
noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step60.Free
open Step33 Step34 Step37
variable {n c : ℕ} {p : Pairing n} {G : Block n c} {s : Fin G.a → Bool}

/-- The signed modes and their spectral parameters at one embedding,
for a fixed B and one choice of signs. The vacuum slots permit padding
by ones. -/
structure TestGroup (p : Pairing n) (G : Block n c) (s : Fin G.a → Bool) where
  single : Fin G.a → Fin (2*n)
  pair : Fin G.m → Fin (2*n)
  z : Fin G.a → ℂ
  y : Fin G.m → ℂ
  inj : Function.Injective single
  free : ∀ j, pair j ∉ univ.image single ∧ partner p (pair j) ∉ univ.image single
  cover : ∀ a, a ∈ univ.image single ∨ partner p a ∈ univ.image single ∨
    ∃ j, a = pair j ∨ a = partner p (pair j)
  hz : ∀ j, SpectralPoint p (single j) (z j)
  hy : ∀ j, SpectralPoint p (pair j) (y j)
  hw : ∀ j, signedNode p (single j) = signed (s j) (G.w j)
  hv : ∀ j, signedNode p (pair j) = G.v j
  vacuum : (∏ j, G.vacuum s j) =
    (∏ j, singleValue n (z j)) * (∏ j, vacuumSlope n (y j) * vacuumSlope n (-y j))

namespace TestGroup

variable (Q : TestGroup p G s) {F : FreeFrame p} {w : Word n}

def label := univ.image Q.single

def base (w : Word n) :=
  (∏ j, (eigenC p w).eval (Q.z j))^2 * (∏ j, pairValue p w (Q.y j))^2

private theorem mem_label (i : Fin G.a) : Q.single i ∈ Q.label :=
  mem_image_of_mem _ (mem_univ i)

theorem base_ne_iff (w : Word n) : Q.base w ≠ 0 ↔ singles p w = Q.label := by
  rw [base,mul_ne_zero_iff,pow_ne_zero_iff (by decide : 2 ≠ 0),pow_ne_zero_iff (by decide : 2 ≠ 0),
    prod_ne_zero_iff,prod_ne_zero_iff]
  constructor
  · rintro ⟨hs,hb⟩
    have hsub : Q.label ⊆ singles p w := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact ((Q.hz j).eval_ne_iff _).mp (hs j (mem_univ _))
    refine Subset.antisymm ?_ hsub
    intro a ha
    rcases Q.cover a with hx|hx|⟨j,hx|hx⟩
    · exact hx
    · exact False.elim (sep_singles_partner p w _ ha (hsub hx))
    · subst a
      have h' : partner p (partner p (Q.pair j)) ∈ singles p w := by rw [partner_partner]; exact ha
      exact False.elim (hb j (mem_univ _) (by
        rw [pairValue,(Q.hy j).neg.derivative_zero_of_partner _ h',mul_zero]))
    · subst a
      exact False.elim (hb j (mem_univ _) (by
        rw [pairValue,(Q.hy j).derivative_zero_of_partner _ ha,zero_mul]))
  · intro e
    refine ⟨fun j _ => ((Q.hz j).eval_ne_iff w).mpr (e.symm ▸ Q.mem_label j),?_⟩
    intro j _
    have ha : Q.pair j ∉ singles p w := by rw [e]; exact (Q.free j).1
    have hb : partner p (Q.pair j) ∉ singles p w := by rw [e]; exact (Q.free j).2
    exact mul_ne_zero ((Q.hy j).derivative_ne_of_pair _ ha hb)
      ((Q.hy j).neg.derivative_ne_of_pair _ hb (by rw [partner_partner];exact ha))

theorem entry_eq (i : Word n) (j : Fin G.d) (u v t : List ℂ)
    (hu : u.Perm (List.ofFn Q.z)) (hv : v.Perm (List.ofFn Q.y))
    (ht : t.Perm ((G.I j).toList.map Q.y)) :
    F.entry i u v t = Q.base (F.σ i) * ∏ k ∈ G.I j, F.linear i (Q.y k) := by
  rw [FreeFrame.entry,(hu.map _).prod_eq,(hv.map _).prod_eq,(ht.map _).prod_eq,
    List.map_ofFn,List.map_ofFn,List.prod_ofFn,List.prod_ofFn,List.map_map,Finset.prod_map_toList]
  simp only [Function.comp_def,prod_pow,base]

private theorem single_eval (hw : singles p w = Q.label) (i : Fin G.a) :
    (eigenC p w).eval (Q.z i) = singleValue n (Q.z i) * singleRatio G.w s i := by
  have hi : Q.single i ∈ singles p w := by rw [hw]; exact Q.mem_label _
  rw [(Q.hz i).eval_of_mem w hi,hw,label,←Finset.image_erase Q.inj,prod_image Q.inj.injOn]
  simp only [Q.hw,singleRatio]

private theorem ratios (v : ℂ) :
    (∏ k ∈ Q.label, ratio (signedNode p k) v) = rowRatio G.w s v := by
  rw [label,prod_image Q.inj.injOn]
  simp only [Q.hw,rowRatio]

private theorem pair_eval (hw : singles p w = Q.label) (j : Fin G.m) :
    pairValue p w (Q.y j) = (vacuumSlope n (Q.y j) * vacuumSlope n (-Q.y j)) *
      (rowRatio G.w s (G.v j) * rowRatio G.w s (-G.v j)) := by
  have ha : Q.pair j ∉ singles p w := by rw [hw];exact (Q.free j).1
  have hb : partner p (Q.pair j) ∉ singles p w := by rw [hw];exact (Q.free j).2
  have ht : signedNode p (partner p (Q.pair j)) = -G.v j := by
    rw [←Q.hv,signedNode,signedNode,node_partner,Complex.ofReal_neg,div_neg_eq_neg_div]
  rw [pairValue,(Q.hy j).derivative_of_not_mem w ha,
    (Q.hy j).neg.derivative_of_not_mem w hb,hw,Q.ratios,Q.ratios,Q.hv,ht,mul_mul_mul_comm]

include Q in
theorem ratio_ne (j : Fin G.m) : rowRatio G.w s (G.v j) ≠ 0 := by
  rw [←Q.hv,←Q.ratios]
  exact (Q.hy j).ratios_ne (Q.free j).1 (Q.free j).2

theorem base_eq (hw : singles p w = Q.label) :
    Q.base w = (∏ j, G.vacuum s j)^2 * (∏ i, singleRatio G.w s i)^2 *
      (∏ j, rowRatio G.w s (G.v j) * rowRatio G.w s (-G.v j))^2 := by
  simp only [base,Q.single_eval hw,Q.pair_eval hw,Q.vacuum,prod_mul_distrib]
  ring

def HasSlope (F : FreeFrame p) (i : Word n) (k : Fin G.d) : Prop :=
  ∀ j, F.linear i (Q.y j) = rowRatio G.w s (G.v j) *
    (G.offset s j + G.coeff j * G.ell k j)

theorem table_eq (i : Word n) (hw : singles p (F.σ i) = Q.label)
    (j k : Fin G.d) :
    G.table s j k =
      (Q.base (F.σ i) * ∏ r ∈ G.I j, rowRatio G.w s (G.v r)) *
        monomialTable (fun k r => G.offset s r + G.coeff r * G.ell k r) G.I j k := by
  simp only [Block.table,Block.small,Matrix.of_apply,monomialTable,monomialRow,
    rowFactor,Q.base_eq hw]
  ring

theorem entry_table (i : Word n) (hw : singles p (F.σ i) = Q.label)
    (j k : Fin G.d) (h : Q.HasSlope F i k) :
    Q.base (F.σ i) * (∏ r ∈ G.I j, F.linear i (Q.y r)) = G.table s j k := by
  rw [Q.table_eq i hw j k]
  unfold HasSlope at h
  simp only [h,prod_mul_distrib,monomialTable,monomialRow,Matrix.of_apply,mul_assoc]

theorem table_det_ne (hw : ∀ _i : Fin G.d, ∃ w, singles p w = Q.label)
    (hcoeff : ∀ j, G.coeff j ≠ 0)
    (hmon : ∀ u v : Fin G.m → ℂ, (∀ j, v j ≠ 0) →
      (monomialTable (fun k j => u j + v j * G.ell k j) G.I).det ≠ 0) :
    (G.table s).det ≠ 0 := by
  choose w he using hw
  let b := fun i => Q.base (w i) * ∏ r ∈ G.I i, rowRatio G.w s (G.v r)
  let M := monomialTable (fun k r => G.offset s r + G.coeff r * G.ell k r) G.I
  have eq : G.table s = Matrix.of (fun i k => b i * M i k) := by
    apply Matrix.ext
    intro i k
    simp only [b,M,Matrix.of_apply,Block.table,Block.small,rowFactor,Q.base_eq (he i),
      monomialTable,monomialRow]
    ring
  rw [eq,Matrix.det_mul_column]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero ((Q.base_ne_iff _).mpr (he i)) (prod_ne_zero_iff.mpr fun j _ => Q.ratio_ne j))
    (hmon _ _ hcoeff)

end TestGroup
end XXZ.Step60.Free
