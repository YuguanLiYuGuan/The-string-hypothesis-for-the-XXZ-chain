import StringsIX.OppIXCutIncrements
import StringsIX.OppIXVarMean

/-! In eq:local the finite insertions have differing supports.
Tensoring the shorter one with an identity on its right leaves
its physical matrix unchanged at every common placement. The
one-point estimate then identifies the two ordinary central limits,
even though the numbers of sites to the right differ by one.

The proof uses Cluster.bulk_tendsto in this project. The ultrafilter
limit states of PhyslibAlpha/CondensedMatter/QuasiLocal/LimitState.lean
(leanprover-community/physlib 84e094269cbc53917165a6cf2834faabf0e6ddad,
Apache-2.0, Lean 4.37.1) do not give convergence along the whole
sequence or its rate. No Physlib dependency is added. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open Centered Centered.Cluster Opp
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 500000
variable {b w z Δ B C γ δ : ℝ} {H : Product.State} {n k : ℕ}
  {F Y : (k : ℕ) → Physical (k+1)}

theorem attach_right (i : Fin (n-(k+1))) (X : Physical (k+1)) :
    attach false i (Product.join false X (1:Physical 1)) =
      attach (k:=k) false (n:=n) ⟨i.val,by omega⟩ X := by
  suffices h : pack (attach false i (Product.join false X (1:Physical 1))) =
      pack (attach (k:=k) false (n:=n) ⟨i.val,by omega⟩ X) from
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  rw [pack_attach,pack_attach]
  change cat (cat (empty i.val) (cat (pack X) (empty 1))) (empty (n-(i.val+(k+1)+1))) =
    cat (cat (empty i.val) (pack X)) (empty (n-(i.val+k+1)))
  rw [← cat_assoc,cat_assoc,cat_empty,show 1+(n-(i.val+(k+1)+1)) = n-(i.val+k+1) by omega]

theorem attach_subtract (i : Fin (n-k)) (X Z : Physical (k+1)) :
    attach false i (X-Z) = attach false i X - attach false i Z := by
  have h {m : ℕ} (e : m=n) (A B : Physical m) :
      (e ▸ (A-B) : Physical n) = (e ▸ A) - (e ▸ B) := by cases e; rfl
  unfold Cluster.attach
  rw [← h]
  congr 1
  ext x y
  simp only [insertAt,Product.join,Matrix.of_apply,Matrix.sub_apply,mul_sub,sub_mul]

theorem translates_diff_right (i : Fin (n-(k+1))) (F : (k : ℕ) → Physical (k+1)) :
    translates false (diffF F) n (k+1) i =
      translates false F n (k+1) i - translates false F n k ⟨i.val,by omega⟩ := by
  change attach false i (diffF F (k+1)) = _
  rw [diffF_succ,attach_subtract,attach_right]
  rfl

/-- Keep the same left endpoint when comparing successive lengths. -/
theorem shorter_tendsto (hg : 0 < γ)
    (hf : OnePoint H (translates false F) (bulkMean H (translates false F)) C γ)
    (k : ℕ) :
    Tendsto (fun N : ℕ => mean (H (N+(k+2)+N))
      (translates false F (N+(k+2)+N) k ⟨N,by omega⟩))
      atTop (𝓝 (bulkMean H (translates false F) k)) := by
  refine bulk_tendsto hg (translates_inserted false F) hf k
    (s:=fun N => N+(k+2)+N) (j:=fun N => ⟨N,by omega⟩) ?_
  intro m
  filter_upwards [eventually_ge_atTop m] with N hN
  omega

theorem bulkMean_append_right (hg : 0 < γ)
    (hf : OnePoint H (translates false F) (bulkMean H (translates false F)) C γ)
    (hy : Y (k+1) = Product.join false (F k) (1:Physical 1)) :
    bulkMean H (translates false Y) (k+1) = bulkMean H (translates false F) k := by
  suffices h : Tendsto (central H (translates false Y) (k+1))
      atTop (𝓝 (bulkMean H (translates false F) k)) from h.limUnder_eq
  apply (shorter_tendsto hg hf k).congr'
  filter_upwards with N
  change _ = mean (H (N+(k+2)+N)) (attach false (n:=N+(k+2)+N) (k:=k+1) ⟨N,by omega⟩ (Y (k+1)))
  rw [hy,attach_right]
  rfl

theorem bulkMean_diffF (hg : 0 < γ)
    (hf : OnePoint H (translates false F) (bulkMean H (translates false F)) C γ)
    (k : ℕ) :
    bulkMean H (translates false (diffF F)) (k+1) =
      bulkMean H (translates false F) (k+1) - bulkMean H (translates false F) k := by
  have h₁ := central_tendsto hg (translates_inserted false F) hf (k+1)
  have h₂ := shorter_tendsto hg hf k
  suffices h : Tendsto (central H (translates false (diffF F)) (k+1))
      atTop (𝓝 (bulkMean H (translates false F) (k+1) - bulkMean H (translates false F) k))
      from h.limUnder_eq
  apply (h₁.sub h₂).congr'
  filter_upwards with N
  simp only [central,translates_diff_right,mean,Matrix.mul_sub,trace_sub]

theorem bulkMean_sum_diffF (hg : 0 < γ)
    (hf : OnePoint H (translates false F) (bulkMean H (translates false F)) C γ)
    (k : ℕ) :
    (∑ i : Fin (k+1), bulkMean H (translates false (diffF F)) i.val) =
      bulkMean H (translates false F) k := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,bulkMean_diffF hg hf]
    abel

#print axioms XXZ.StringsIX.Resonance.Model.attach_right
#print axioms XXZ.StringsIX.Resonance.Model.attach_subtract
#print axioms XXZ.StringsIX.Resonance.Model.translates_diff_right
#print axioms XXZ.StringsIX.Resonance.Model.shorter_tendsto
#print axioms XXZ.StringsIX.Resonance.Model.bulkMean_append_right
#print axioms XXZ.StringsIX.Resonance.Model.bulkMean_diffF
#print axioms XXZ.StringsIX.Resonance.Model.bulkMean_sum_diffF
end XXZ.StringsIX.Resonance.Model
end
