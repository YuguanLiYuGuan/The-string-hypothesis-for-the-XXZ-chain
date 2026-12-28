import StringsIX.TipIXWords
import StringsIX.BandIXDisk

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
variable {L : ℂ → E →L[ℂ] ℂ} {R : ℂ → E}
variable {A : ℂ → E →L[ℂ] E} {t : ℂ}

theorem Word.zero (hp : Word r 0 P) : P = 1 := by
  generalize he : 0 = j at hp
  induction hp with
  | one => rfl
  | site => omega
  | mul _ _ p q => rw [p,q,one_mul]

theorem disk_end (hK : 0 ≤ K)
    (hp : Word false k P) (hq : Word true k Q)
    (hh : 0 < k → Cluster.Preserves (P k) → Cluster.Preserves (Q k) →
      Disk b ρ (fun t R => mean (freeExponent t z Δ R) (P R * Q R)) (K^k)) :
    Disk b ρ (fun t R => mean (freeExponent t z Δ R) (P R * Q R)) (K^k) := by
  by_cases hk : k = 0
  · subst k
    rw [hp.zero,hq.zero,pow_zero]
    refine ⟨fun _ => 1,differentiableOn_const _,by simp,fun t _ => ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with n
    rw [Pi.one_apply,one_mul,mean,mul_one,mean_one (free_self _ _ _ _)]
  rcases hp.neutral with ⟨hx,h₀⟩ | ⟨c,hc,hn⟩
  · rcases hq.neutral with ⟨hy,_⟩ | ⟨d,hd,hn⟩
    · exact hh (Nat.pos_of_ne_zero hk) hx hy
    refine ⟨fun _ => 0,differentiableOn_const _,fun _ _ => ?_,fun t _ => ?_⟩
    · rw [norm_zero]; positivity
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Seam.zero_mean (h₀.mul hd) (by simpa using hn) t z Δ] with n he
    exact he.symm
  refine ⟨fun _ => 0,differentiableOn_const _,fun _ _ => ?_,fun t _ =>
    XXZ.StringsIX.EndSpin.charged hp.side hq.side hc hn _ _ _⟩
  rw [norm_zero]
  positivity

#print axioms Word.zero
#print axioms disk_end
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
