import ProofBondLocal
import ProofBondEmbedMean

/-! thermal/05_column.tex 83–84. Finite-volume stabilization for every
insertion on l+1 sites and the actual periodic generator. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Filter Metric
open scoped Topology
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond Matrix XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {R k l : ℕ} {U V S : Finset (Fin R)} {X : Product.Physical R}

open Bethe XXZ.AnnalsGibbs.Distinct.ColumnTrace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid

theorem stable (z Δ : ℝ) (X : Product.Physical (l + 2*k + 1))
    (hX : supported (univ.filter fun i => k ≤ i.val ∧ i.val ≤ k+l) X)
    (hn : l + 2*k + 2 < R) (c : ℂ) :
    iteratedDeriv k (fun b : ℂ => mean z Δ (embed (show l+2*k+1 ≤ R by omega) X)
      univ (fun _ => b*c)) 0 =
    iteratedDeriv k (fun b : ℂ => mean z Δ X (core _ (l+2*k+1)) (fun _ => b*c)) 0 := by
  have hr : l+2*k+1 ≤ R := by omega
  have he : supported (block R k l 0) (embed hr X) := by
    simpa [block] using embed_support hr k l hX
  refine (buffer z Δ hn he (fun _ => c)).trans ?_
  have h : (fun b : ℂ => mean z Δ (embed hr X) (core R (l+2*k+1)) (fun _ => b*c)) =
      (fun b : ℂ => mean z Δ X (core _ (l+2*k+1)) (fun _ => b*c)) :=
    funext fun b => embed_mean hr X z Δ (b*c)
  exact congrArg (fun f => iteratedDeriv k f 0) h

variable {W : Q.Weights} {Δ : ℝ}
def inserted (W : Q.Weights) (z : ℝ) (X : Product.Physical R) (b : ℂ) :=
  expected z (X * NormedSpace.exp (b • ordinaryJ W)) /
    evaluate R z (b • ordinaryJ W)

theorem physical_mean (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (z : ℝ) (X : Product.Physical R) (hr : 2 ≤ R) :
    inserted W z X = fun b : ℂ => mean z Δ X univ (fun _ => b * (scale Δ : ℂ)) := by
  funext b
  have h : H Δ univ (fun _ : Fin R => b * (scale Δ : ℂ)) = b • ordinaryJ W := by
    rw [H,← Finset.smul_sum,unitTerm_sum hW hw hΔ hr]
    have e : (scale Δ)⁻¹ • (ordinaryJ W : Product.Physical R) =
        (((scale Δ)⁻¹:ℝ):ℂ) • ordinaryJ W := by
      ext i j
      simp [Complex.real_smul]
    rw [e,smul_smul,Complex.ofReal_inv,mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos Δ).ne'),mul_one]
  simp only [inserted,mean,Z,evaluate,h]

theorem periodic (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (z : ℝ) (X : Product.Physical (l+2*k+1))
    (hX : supported (univ.filter fun i => k ≤ i.val ∧ i.val ≤ k+l) X)
    (hn : l + 2*k + 2 < R) :
    iteratedDeriv k (inserted W z (embed (show l+2*k+1 ≤ R by omega) X)) 0 =
    iteratedDeriv k (fun b : ℂ => mean z Δ X (core _ (l+2*k+1))
      (fun _ => b * (scale Δ : ℂ))) 0 := by
  rw [physical_mean hW hw hΔ z _ (by omega)]
  exact stable z Δ X hX hn _

#print axioms stable
#print axioms physical_mean
#print axioms periodic
end XXZ.StringsIX.FiniteDifference.Bonds
end
