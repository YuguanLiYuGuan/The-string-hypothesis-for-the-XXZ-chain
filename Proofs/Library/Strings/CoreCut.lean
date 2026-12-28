import StringsIX.CoreSign
import StringsIX.CoreWord

/-! The cut and its first variation, including boundary rows. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Filter hiding join
variable {S : Product.State} {B C K : ℝ}


theorem split_pass (c : Model) (r : Bool) (i j : c.Height) (n m : ℕ) (z : ℂ) :
    c.normPass (order r (n+m)) i j z =
      ∑ l, join r (c.normPass (order r n) l j z) (c.normPass (order r m) i l z) := by
  ext x y
  rw [c.pass_entry,letters_split]
  simp only [run,List.map_append,List.prod_append,Matrix.mul_apply,Matrix.sum_apply,join,
    Matrix.of_apply,c.pass_entry]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem split₀ (c : Model) (r : Bool) (i j : c.Height) (n m : ℕ) :
    c.run₀ r i j (n+m) = ∑ l, join r (c.run₀ r l j n) (c.run₀ r i l m) :=
  c.split_pass r i j n m 0

theorem split₁ (c : Model) (r : Bool) (i j : c.Height) (n m : ℕ) :
    c.run₁ r i j (n+m) = ∑ l, (join r (c.run₁ r l j n) (c.run₀ r i l m) +
        join r (c.run₀ r l j n) (c.run₁ r i l m)) := by
  ext x y
  change deriv (fun z => c.normPass _ i j z x y) 0 = _
  simp only [c.split_pass r i j n m, Matrix.sum_apply, join, Matrix.of_apply,Matrix.add_apply]
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun l _ =>
    (c.diff_pass (order r n) l j (Product.first r n m x) (Product.first r n m y)).hasDerivAt.mul
    (c.diff_pass (order r m) i l (Product.last r n m x)
      (Product.last r n m y)).hasDerivAt)).deriv

def fee (S : Product.State) (r : Bool) (A : Physical n) :=
  freeNorm S (if r then Aᴴ else A)

theorem fee_nonneg (r : Bool) (A : Physical n) : 0 ≤ fee S r A := Real.sqrt_nonneg _

theorem fee_of_norm {b w Δ : ℝ} (r : Bool) (A : Physical n) :
    fee (rootAt b w Δ) r A ≤ ‖A‖ := by
  unfold fee
  split
  · exact (norm_gibbs (free_self _ _ _ _) Aᴴ).trans (Matrix.l2_opNorm_conjTranspose _).le
  exact norm_gibbs (free_self _ _ _ _) A

theorem fee_sum {ι : Type} [Fintype ι] {r : Bool} {Y : ι → Physical n}
    (hb : 0 ≤ B) (h : ∀ i, fee S r (Y i) ≤ B) :
    fee S r (∑ i, Y i) ≤ Fintype.card ι * B := by
  cases r
  · exact ScalarQuotient.freeNorm_sum Y hb h
  change freeNorm S (∑ i, Y i)ᴴ ≤ _
  rw [Matrix.conjTranspose_sum]
  exact ScalarQuotient.freeNorm_sum (fun i => (Y i)ᴴ) hb h

theorem fee_add (r : Bool) (A Y : Physical n) :
    fee S r (A+Y) ≤ fee S r A + fee S r Y := by
  cases r
  · exact triangle A Y
  change freeNorm S (A+Y)ᴴ ≤ _
  rw [conjTranspose_add]
  exact triangle _ _

theorem fee_join {r : Bool} {A : Physical n} {Y : Physical m} (hk : 0 ≤ K)
    (h : Cut S K) (ha : fee S r A ≤ B) (hy : fee S r Y ≤ C) :
    fee S r (join r A Y) ≤ √K * B * C := by
  have H : fee S r (join r A Y) ≤ √K * fee S r A * fee S r Y := by
    cases r
    · exact weighted_cut hk h false A Y
    change freeNorm S (join true A Y)ᴴ ≤ _
    rw [join_adjoint]
    exact weighted_cut hk h true Aᴴ Yᴴ
  exact H.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)) hy
    (fee_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) ((fee_nonneg _ _).trans ha)))

theorem start_norm {i j : c.Height} (hi : ¬c.innerHeight i) (n : ℕ) (r : Bool) :
    ‖c.run₀ r i j n‖ ≤ 1 := by
  unfold innerHeight at hi
  push Not at hi
  obtain ⟨a,rfl⟩ := hi
  rw [run₀,c.pass_start,Matrix.one_apply]
  split
  · rw [one_smul,CStarRing.norm_of_mem_unitary (c.sign_unit a n)]
  simp

#print axioms split₀
#print axioms split₁
#print axioms fee_join
#print axioms start_norm
end XXZ.StringsIX.Resonance.Model
end
