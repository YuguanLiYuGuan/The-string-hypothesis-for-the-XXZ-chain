import AnnalsGibbs.ReorderMean

/-! Continuity at finite length. The proof uses the local matrix entry
formula from XXZ.PhaseFourSiteStripConnected, Spin.L_continuous. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 700000

variable {T : Type} [TopologicalSpace T] {M N L : ℕ}
    {η v : T → ℂ} {a : T → Weight M}

theorem row_continuous (hη : Continuous η) (hv : Continuous v)
    (σ : Equiv.Perm (Fin L)) (i j : Fin (M+1)) :
    Continuous fun t => row M (η t) (v t) σ i j := by
  apply continuous_matrix
  intro x y
  let Y := fun k : Fin L => fun t => block M (η t) (v t) (words σ x k) (words σ y k)
  have hY (k : Fin L) : Continuous (Y k) := by
    apply continuous_matrix
    intro r s
    exact Spin.L_continuous hη hv (r,words σ x k) (s,words σ y k)
  have h := continuous_list_prod (f:=Y) (List.ofFn id).reverse (fun k _ => hY k)
  simp only [List.map_reverse, List.map_ofFn, Function.comp_def, id_eq] at h
  simp only [row_entry, single]
  exact h.matrix_elem i j

theorem transfer_continuous (L : ℕ) (hη : Continuous η) (hv : Continuous v)
    (ha : ∀ i j, Continuous fun t => a t i j) :
    Continuous fun t => transfer L (η t) (v t) (a t) := by
  unfold transfer
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (ha i j).smul ((row_continuous hη hv Fin.revPerm i j).mul (row_continuous hη hv 1 j i))

namespace Data

structure Family (d : T → Data M N) : Prop where
  valid : ∀ t, (d t).Valid
  eta : Continuous fun t => (d t).η
  point : Continuous fun t => (d t).v
  scalar : Continuous fun t => (d t).g
  ne : ∀ t, (d t).g ≠ 0
  coeff : Continuous fun t => (d t).c
  first : ∀ i j, Continuous fun t => (d t).a i j
  second : ∀ i j, Continuous fun t => (d t).b i j

variable {d : T → Data M N}

theorem Family.bound [CompactSpace T] (h : Family d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s, ‖(d t).weight s‖ ≤ C :=
  weight_bound h.valid h.eta h.point h.coeff h.first h.second

theorem Family.apply (h : Family d) (x : State L) :
    Continuous fun t => op ((d t).normalizedProduct L) x := by
  have hg := (h.scalar.pow L).inv₀ (fun t => pow_ne_zero _ (h.ne t))
  have ha := transfer_continuous (a:=fun t => (d t).a) L h.eta (h.point.add h.eta) h.first
  have hb := transfer_continuous (a:=fun t => (d t).b) L h.eta h.point h.second
  have hP : Continuous fun t => (d t).normalizedProduct L :=
    (h.coeff.mul (hg.pow 2)).smul (ha.mul hb)
  have hE : Continuous (fun p : Product.Physical L × State L => op p.1 p.2) := by
    unfold op
    exact Matrix.continuous_uncurry_toEuclideanCLM (n:=Bits L) (𝕜:=ℂ)
  have hC := hE.comp (hP.prodMk (continuous_const (y:=x)))
  simp only [Function.comp_def] at hC
  exact hC

end Data
#print axioms row_continuous
#print axioms transfer_continuous
#print axioms Data.Family.bound
#print axioms Data.Family.apply
end XXZ.AnnalsGibbs.Inversion.Reorder
end
