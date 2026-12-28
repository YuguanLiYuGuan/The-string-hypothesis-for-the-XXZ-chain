import AFOAverage
import StringsIX.ClusterIXTensor
import StringsIX.MuIXPhysical
import StringsIX.HighestIXJets
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Matrix Finset Product Gibbs Gibbs.Bond Gibbs.Centered Metric Filter
open Distinct.ColumnTrace.Charge.Grid
open StringsIX.Resonance StringsIX.Resonance.Model
open AxPass.Periodic Annals55.Truncation
open scoped Matrix.Norms.L2Operator Topology Real
variable {L : ℕ} {z Δ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ}

open Step61.Site.Fusion.Spin.Pass (Bits words)
open StringsIX.Resonance.Opp (chainK wordSite chainError)
open AxPass
set_option maxHeartbeats 680000

open StringsIX
open StringsIX.Resonance.Opp (diffF transport)
open Gibbs.Centered.Cluster
variable {W : Q.Weights} {d l n k : ℕ}


def jet (z Δ : ℝ) (k : ℕ) (X : Product.Physical L) :=
  iteratedDeriv k (observable z Δ X) 0

theorem obs_smooth (z Δ : ℝ) (X : Product.Physical L) (k : ℕ) :
    ContDiffAt ℂ k (observable z Δ X) 0 := by
  have hd : amp (freeExponent 0 z Δ L) (gen Δ L) 1 0 = 1 := by
    rw [amp, zero_smul, NormedSpace.exp_zero, one_mul, mean, mul_one, mean_one (free_self 0 z Δ L)]
  exact (((amp_diff _ _ X).analyticAt _).div ((amp_diff _ _ _).analyticAt _) (by rw [hd]; exact one_ne_zero)).contDiffAt

theorem jet_sub (z Δ : ℝ) (k : ℕ) (X Y : Product.Physical L) :
    jet z Δ k (X-Y) = jet z Δ k X - jet z Δ k Y := by
  have hs : observable z Δ (X-Y) = fun b => observable z Δ X b - observable z Δ Y b := by
    funext b
    rw [observable, observable, observable, ← sub_div, amp_sub]
  unfold jet
  rw [hs,iteratedDeriv_fun_sub (obs_smooth z Δ X k) (obs_smooth z Δ Y k)]

def pad (n : ℕ) (X : Product.Physical (l+1)) :=
  Product.join false (transport (Nat.add_comm l 1) X) (1 : Product.Physical n)

theorem pack_pad (n : ℕ) (X : Product.Physical (l+1)) :
    pack (pad n X) = cat (pack X) (empty n) := by
  have ht {i j : ℕ} (h : i = j) (Y : Product.Physical i) :
      pack (transport h Y) = pack Y := by subst j; rfl
  change cat (pack (transport (Nat.add_comm l 1) X)) (empty n) = _
  rw [ht]

theorem jet_pack {a b : ℕ} {X : Product.Physical a} {Y : Product.Physical b}
    (h : pack X = pack Y) :
    jet z Δ k X = jet z Δ k Y := by
  obtain ⟨h1,h2⟩ := Sigma.mk.inj h
  subst b
  rw [eq_of_heq h2]

theorem jet_succ (z Δ : ℝ) (k n : ℕ) (F : (l : ℕ) → Product.Physical (l+1)) (l : ℕ) :
    jet z Δ k (pad n (diffF F (l+1))) =
      jet z Δ k (pad n (F (l+1))) - jet z Δ k (pad (n+1) (F l)) := by
  have ht {i j : ℕ} (h : i = j) (X Y : Product.Physical i) :
      transport h (X-Y) = transport h X - transport h Y := by subst j; rfl
  have hp (X Y : Product.Physical (l+1+1)) :
      pad n (X-Y) = pad n X - pad n Y := by
    unfold pad
    rw [ht]
    ext a b
    simp only [Product.join, Matrix.of_apply, Matrix.sub_apply, sub_mul]
  rw [Opp.diffF_succ, hp, jet_sub]
  refine congrArg (_ - ·) (jet_pack ?_)
  rw [pack_pad,pack_pad]
  change cat (cat (pack (F l)) (empty 1)) (empty n) = _
  rw [cat_assoc,cat_empty, Nat.add_comm 1 n]

end XXZ.AnnalsGibbs.TBA.Bridge.Division
