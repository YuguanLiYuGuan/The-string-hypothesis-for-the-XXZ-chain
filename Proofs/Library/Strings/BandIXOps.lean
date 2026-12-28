import StringsIX.BandIXTerms

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Metric
namespace SeriesEnd
variable {W : Q.Weights} {b z Δ ρ C K x y : ℝ} {a : ℂ} {d n m k l : ℕ}
variable {r : Bool} {P Q : ChainOp} {D F : Square (Fin d) ℂ} {X Y H : JointOp d}

theorem Bound.congr (hx : Bound k X x) (h : ∀ᶠ n in atTop, X n = Y n) :
    Bound k Y x := hx.weaken h le_rfl

theorem Bound.le (hx : Bound k X x) (h : x ≤ y) : Bound k X y :=
  hx.weaken (Eventually.of_forall fun _ => rfl) h

theorem Bound.real (hx : Bound k X x) (s : ℝ) : Bound k (s • X) (|s| *x) := by
  have ht := hx.smul (s:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at ht
  refine ht.congr ?_
  filter_upwards with n
  simp [Complex.real_smul]

theorem Bound.sub (hx : Bound k X x) (hy : Bound k Y y) : Bound k (X-Y) (x+y) := by
  simpa [sub_eq_add_neg] using hx.add (hy.smul (-1))

theorem Bound.mul (hx : Bound k X x) (hy : Bound k Y y) : Bound k (X*Y) (x*y) := by
  induction hx with
  | zero => rw [zero_mul,zero_mul]; exact .zero
  | add _ _ i j => rw [add_mul,add_mul]; exact (i.add j)
  | smul z _ ih => rw [smul_mul_assoc,mul_assoc]; exact .smul _ ih
  | weaken _ h hl ih =>
    refine ih.weaken ?_ (mul_le_mul_of_nonneg_right hl hy.nonneg)
    filter_upwards [h] with n hn
    rw [Pi.mul_apply,Pi.mul_apply,hn]
  | @pure P Q D hp hq hd =>
    rw [one_mul]
    induction hy with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ i j => rw [mul_add]; exact (i.add j)
    | smul z _ ih => rw [mul_smul_comm]; exact .smul _ ih
    | weaken _ h hl ih =>
      refine ih.weaken ?_ hl
      filter_upwards [h] with n hn
      rw [Pi.mul_apply,Pi.mul_apply,hn]
    | @pure P' Q' D' hp' hq' hd' =>
      exact (Bound.pure (hp.mul hp') (hq.mul hq') (hd.mul hd')).congr
        ((atom_mul (P:=P) (Q':=Q') hq.side hp'.side D D').mono fun _ he => he.symm)

theorem bound_one (d k : ℕ) : Bound k (1:JointOp d) 1 := by
  rw [←atom_id]
  exact .pure .one .one (small_one d)

theorem bound_sum {ι : Type} (s : Finset ι) (F : ι → JointOp d) (f : ι → ℝ)
    (h : ∀ i ∈ s, Bound k (F i) (f i)) :
    Bound k (∑ i ∈ s, F i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

#print axioms Bound.congr
#print axioms Bound.le
#print axioms Bound.real
#print axioms Bound.sub
#print axioms Bound.mul
#print axioms bound_one
#print axioms bound_sum
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
