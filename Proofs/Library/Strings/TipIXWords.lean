import StringsIX.BandIXTerms
import StringsIX.WardIXDecay
import StringsIX.ClusterIXMean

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
variable {r : Bool} {P Q : ChainOp}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {F J : Cluster.Transfer E} {U : Cluster.Flow E G} {V : ℂ → Cluster.Flow E G}
open Bethe

theorem Word.norm_le (hp : Word r k P) (n : ℕ) : ‖P n‖ ≤ 1 := by
  induction hp with
  | one => simp
  | site _ a b => exact E_norm _ _ a b
  | mul _ _ h j =>
    rw [Pi.mul_apply]
    exact (norm_mul_le _ _).trans ((mul_le_mul h j (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem Word.degree (hp : Word r k P) :
    ∃ c : ℝ, ∀ n, k ≤ n → totalSz n * P n - P n * totalSz n = (c:ℂ) • P n := by
  induction hp with
  | one => exact ⟨0,fun n _ => by simp⟩
  | @site i hi a b =>
    refine ⟨spinZ a - spinZ b,fun n hn => ?_⟩
    have hs : Impurity.site r i n < n := by unfold Impurity.site; split <;> omega
    exact E_charge (⟨_,hs⟩ : Fin n) a b
  | mul _ _ h j =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨w,hw⟩ := j
    refine ⟨u+w,fun n hn => ?_⟩
    rw [Pi.mul_apply,Complex.ofReal_add,add_smul,←smul_mul_assoc,←mul_smul_comm,
      ←hu n hn,←hw n hn,sub_mul,mul_sub]
    simp only [Matrix.mul_assoc]
    abel

theorem Word.neutral (hp : Word r k P) :
    Cluster.Preserves (P k) ∧ Seam.Grade P 0 ∨ ∃ c : ℝ, Seam.Grade P c ∧ c ≠ 0 := by
  obtain ⟨c,hc⟩ := hp.degree
  have hh : Seam.Grade P c := (eventually_ge_atTop k).mono hc
  by_cases h : c = 0
  · subst c
    have hs : Commute (totalSz k) (P k) := sub_eq_zero.mp (by simpa using hc k le_rfl)
    exact .inl ⟨preserves_of_commute (totalSz_numberDown hs),hh⟩
  exact .inr ⟨c,hh,h⟩

theorem Word.product (hp : Word false k P) (hq : Word true k Q) (hl : 2*k ≤ l) :
    pack (P l * Q l) = cat (cat (pack (P k)) (empty (l-2*k))) (pack (Q k)) := by
  have hP : pack (P l) = cat (pack (P k)) (empty (l-2*k+k)) := by
    have e : l = k+(l-2*k+k) := by omega
    exact (congrArg (fun m => pack (P m)) e).trans (congrArg pack (hp.form le_rfl _))
  have hQ : pack (Q l) = cat (empty (k+(l-2*k))) (pack (Q k)) := by
    have e : l = k+(k+(l-2*k)) := by omega
    exact (congrArg (fun m => pack (Q m)) e).trans
      ((congrArg pack (hq.form le_rfl _)).trans (cat_rev _ _))
  rw [← cat_empty,← cat_assoc] at hP
  exact split_product _ _ hP hQ

#print axioms Word.norm_le
#print axioms Word.degree
#print axioms Word.neutral
#print axioms Word.product
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
