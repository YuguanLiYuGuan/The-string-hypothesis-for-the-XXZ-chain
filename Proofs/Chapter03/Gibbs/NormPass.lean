import AnnalsGibbs.NormStep

/-! Iterate the one-site identity and then trace.
Uses Mathlib Analysis/InnerProductSpace/PiL2 and Analysis/CStarAlgebra/Matrix. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

def gram (J : EndSpace m → EndSpace m → Mat I) (η v : ℂ) (G : EndSpace m)
    (y z : Bits n) : Mat I := ∑ x, J (action m η v x y G) (action m η v x z G)

structure Identity (η v : ℂ) (J : EndSpace m → EndSpace m → Mat I)
    (W : Bool → Bool → Mat I) : Prop where
  unit : ∀ b c, ∑ d, W b d * (W c d)ᴴ = if b=c then 1 else 0
  intertwine : ∀ Z Y b c, ∑ a, J (K η v a b Z) (K η v a c Y) =
    ∑ d, W b d * J Z Y * (W c d)ᴴ

variable {J : EndSpace m → EndSpace m → Mat I} {W : Bool → Bool → Mat I}

theorem Identity.recursion (h : Identity η v J W) (G : EndSpace m) (y z : Bits n)
    (b c : Bool) :
    gram J η v G (sn y b) (sn z c) = ∑ d, W b d * gram J η v G y z * (W c d)ᴴ := by
  unfold gram
  rw [sn_sum]
  simp only [action_sn,h.intertwine,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem val_le (A : Mat I) (x : I → ℂ) :
    (val A x x).re ≤ ‖A‖ * (val 1 x x).re := by
  let u := (EuclideanSpace.equiv I ℂ).symm x
  let v := (EuclideanSpace.equiv I ℂ).symm (A *ᵥ x)
  have hv : val A x x = inner ℂ u v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hu : (val 1 x x).re = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ), EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm,val,one_mulVec]
    rfl
  rw [hv,hu]
  apply (Complex.re_le_norm _).trans
  apply (norm_inner_le_norm u v).trans
  have hx : ‖v‖ ≤ ‖A‖ * ‖u‖ := Matrix.l2_opNorm_mulVec A u
  exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (by ring)

theorem Identity.test (h : Identity η v J W) (G : EndSpace m) (r : Bits n → I → ℂ) :
    (∑ y, ∑ z, val (gram J η v G y z) (r y) (r z)).re ≤
    ‖J G G‖ * ∑ y, (val 1 (r y) (r y)).re := by
  induction n with
  | zero =>
    simp [gram,action,word]
    exact val_le _ _
  | succ n ih =>
    let x (y : Bits n) (b : Bool) := r (sn y b)
    let t (d : Bool) (y : Bits n) := stepVec W (x y) d
    have hs (y z : Bits n) :
        ∑ b, ∑ c, val (gram J η v G (sn y b) (sn z c)) (x y b) (x z c) =
          ∑ d, val (gram J η v G y z) (t d y) (t d z) := by
      simp only [h.recursion]
      exact step_id W _ (x y) (x z)
    have he (y : Bits n) : (∑ b, ∑ z, val (gram J η v G (sn y b) z) (x y b) (r z)) =
        ∑ d, ∑ z : Bits n, val (gram J η v G y z) (t d y) (t d z) := by
      simp_rw [sn_sum (n:=n)]
      rw [Finset.sum_comm]
      exact (sum_congr rfl (fun z _ => hs y z)).trans Finset.sum_comm
    rw [sn_sum]
    change (∑ y : Bits n, ∑ b, ∑ z, val (gram J η v G (sn y b) z) (x y b) (r z)).re ≤ _
    simp_rw [he]
    rw [Finset.sum_comm,Complex.re_sum]
    apply (sum_le_sum (s:=univ) (fun d _ => ih (t d))).trans_eq
    rw [← Finset.mul_sum, Finset.sum_comm, sn_sum (n:=n) (f:=fun y => (val 1 (r y) (r y)).re)]
    exact congrArg _ (sum_congr rfl fun y _ => step_energy h.unit (x y))

#print axioms Identity.test
end XXZ.AnnalsGibbs.Product.PassNorm
end
