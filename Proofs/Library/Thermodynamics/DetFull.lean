import XXZ.PhaseFourDetExchange
import XXZ.PhaseThreeRadiusWronskian

/-! Step 65 (4) on the actual spin space, for every positive real η.
All three families of blocks use one common basis. The auxiliary Q,T
are recovered through real_basis_wronskian. There is no regularity
claim at a root of unity. -/
noncomputable section
open Matrix Complex
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Fixed.Comparison
open Arithmetic.Exterior.Wronskian (inBasis inBasis_apply)
variable {n : ℕ} {η : ℝ}

abbrev JointBasis (n : ℕ) := Module.Basis (Word n) ℂ (Word n → ℂ)

def W (b : JointBasis n) : FcMat n := (Pi.basisFun ℂ (Word n)).toMatrix b

theorem W_apply (b : JointBasis n) (i j : Word n) : W b i j = b j i := by
  simp [W,Module.Basis.toMatrix_apply]

theorem W_ne (b : JointBasis n) : (W b).det ≠ 0 :=
  (isUnit_det_of_right_inverse ((Pi.basisFun ℂ (Word n)).toMatrix_mul_toMatrix_flip b)).ne_zero

def blocks {L : ℕ} (b : JointBasis n) (M : Word n → Odd.Mat L) : Odd.Block (Word n) L :=
  fun a c => inBasis b (fun i => M i a.1 c.1) a.2 c.2

theorem blocks_action {L : ℕ} (b : JointBasis n) (M : Word n → Odd.Mat L) :
    Odd.Action (W b) (blocks b M) M := by
  intro i j a t
  simp only [blocks,W_apply]
  have h := congrFun (inBasis_apply b (fun k => M k i j) t) a
  exact h.trans (mul_comm _ _)

structure Data (n : ℕ) (η : ℝ) where
  basis : JointBasis n
  x : Word n → Index n → ℂ
  e : Word n → ℕ → ℂ
  τ : Word n → FcParameter → ℂ
  site_eq : ∀ i, site n (cosh η) (x i) = Polynomial.X^(2*n)
  transfer : ∀ i k, (transferCoeff n k).map (Series.eval (2*cosh η)) *ᵥ basis i = e i k • basis i
  physical : ∀ i (u : FcParameter), Step60.Fusion.T n η u.val *ᵥ basis i = τ i u • basis i
  solves : ∀ i, SolvesOnRay n η (τ i) (Q n (x i))

theorem data_lines (n : ℕ) (hη : 0 < η) :
    ∃ (d : Data n η) (p : Word n → Line n),
      ∀ i, (p i).η = η ∧ (p i).v = d.basis i ∧ (p i).w = d.x i := by
  obtain ⟨b,τ,x,hb,hx⟩ := real_basis_wronskian n hη
  choose c hc using fun i k => hb _ (normalizedCharge_mem n k η) i
  rw [ofReal_mul,ofReal_ofNat,ofReal_cosh] at hb
  have hm (k : ℕ) : (transferCoeff n k).map (Series.eval (2*cosh η)) ∈
      fcAlgebra n (2*cosh η) := Algebra.subset_adjoin ⟨k,rfl⟩
  choose e he using fun i k => hb _ (hm k) i
  exact ⟨⟨b,x,e,τ,fun i => (hx i).1,he,fun i => (hx i).2.2,fun i => (hx i).2.1⟩,
    fun i => ⟨η,hη,b i,b.ne_zero i,τ i,x i,c i,(hx i).1,(hx i).2.1,(hx i).2.2,hc i⟩,
    fun _ => ⟨rfl,rfl,rfl⟩⟩

namespace Data
variable (d : Data n η)
def spinB := blocks d.basis (fun i => B (d.x i))
def spinJ := blocks d.basis (fun i => J (cosh η) (d.x i))

theorem exchange (hη : 0 < η) (i : Word n) :
    Exchange (cosh η) (d.x i) (Series.eigenRow n (2*cosh η) (d.e i)) :=
  Ray.exchange hη (d.site_eq i)
    (Ray.tq hη (d.basis.ne_zero i) (d.transfer i) (d.physical i) (d.solves i))

theorem transfer_action :
    Odd.Action (W d.basis) ((Series.matrix n).map (Series.eval (2*cosh η)))
      (fun i => Odd.G (2*n) (Series.eigenRow n (2*cosh η) (d.e i)) (Series.param (2*cosh η))) := by
  apply Series.act
  intro k
  ext i j
  rw [Matrix.mul_diagonal,W_apply,Matrix.mul_apply]
  simp only [W_apply]
  have h := congrFun (d.transfer j k) i
  exact h.trans (mul_comm _ _)

theorem det_B_ne (hη : 0 < η) : d.spinB.det ≠ 0 := by
  rw [spinB,(blocks_action _ _).det (W_ne _)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    (det_B _ _ (Ray.z_ne hη) (d.site_eq i)).2

theorem det (hη : 0 < η) :
    Series.eval (2*cosh η) (Series.matrix n).det * d.spinB.det =
      nu (cosh η) ^ ((2*n)*Fintype.card (Word n)) * d.spinJ.det := by
  rw [RingHom.map_det,RingHom.mapMatrix_apply,d.transfer_action.det (W_ne _),spinB,spinJ,
    (blocks_action _ _).det (W_ne _),(blocks_action _ _).det (W_ne _),
    ← Finset.prod_mul_distrib]
  simp_rw [fun i => (d.exchange hη i).det (Ray.z_ne hη)]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,←pow_mul]

end Data

theorem real_det (n : ℕ) (hη : 0 < η) :
    ∃ d : Data n η, d.spinB.det ≠ 0 ∧
      Series.eval (2*cosh η) (Series.matrix n).det * d.spinB.det =
        nu (cosh η) ^ ((2*n)*Fintype.card (Word n)) * d.spinJ.det := by
  obtain ⟨d,_,_⟩ := data_lines n hη
  exact ⟨d,d.det_B_ne hη,d.det hη⟩

end XXZ.Step65.Det
