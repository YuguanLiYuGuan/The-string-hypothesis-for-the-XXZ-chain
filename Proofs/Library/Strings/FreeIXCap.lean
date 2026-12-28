import StringsIX.SpinImpFirst

/-! A fixed singlet projection cuts the closing bond. Its derivative
contributes half the scalar shift at the initial site. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cut
open Complex Finset Filter Matrix
open scoped Topology
set_option maxHeartbeats 1100000
variable {n R : ℕ}
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
variable {W : Q.Weights}

def cap (W : Q.Weights) : Block :=
  (1/2:ℂ) • (sectionK W 0 false false + sectionK W 0 true true)

theorem cap_fixes (hW : Physical W) (hw : W.s W.η ≠ 0) :
    cap W *ᵥ sing = sing := by
  rw [cap,smul_mulVec,add_mulVec,ordinary_sing hW hw,ordinary_sing hW hw]
  simp only [↓reduceIte,one_smul]
  rw [←two_smul ℂ,smul_smul,one_div,inv_mul_cancel₀ (by norm_num),one_smul]

theorem cap_at_zero (hW : Physical W) (hw : W.s W.η ≠ 0)
    (x y : Spins R) (l : List (Fin R)) :
    Matrix.trace (line W 0 x y l * cap W) = same x y l := by
  simp only [cap,Matrix.mul_smul,mul_add,contract (line_sing hW hw x y l),
    Matrix.trace_smul,Matrix.trace_add,ordinary_trace hW hw,delta,↓reduceIte,smul_eq_mul]
  ring

theorem cap_raw (hw : W.s W.η ≠ 0) (j k : Bool) :
    2*W.s W.η * Matrix.trace (dot (fun a => sectionK W a j k) * cap W) =
      W.c W.η/2 * delta j k := by
  have hh : xxz (W.c W.η) j k false false + xxz (W.c W.η) j k true true =
      W.c W.η * delta j k := by
    cases j <;> cases k <;> simp [xxz,delta]
  rw [cap,Matrix.mul_smul,mul_add,Matrix.trace_smul,Matrix.trace_add,smul_eq_mul,
    ←mul_assoc,mul_comm _ ((1:ℂ)/2),mul_assoc, mul_add (2*W.s W.η),
    local_bond W hw,local_bond W hw,hh]
  ring

theorem step (hW : Physical W) (hw : W.s W.η ≠ 0)
    (x y : Spins R) (i : Fin R) (l : List (Fin R)) :
    2*W.s W.η * Matrix.trace (dot (fun a => line W a x y (i::l)) * cap W) =
    W.c W.η/2 * same x y (i::l) + insertions W x y i l := by
  let C := dot (fun a => line W a x y l)
  have h := (regular_K W (x i) (y i)).dot_mul (regular_line W x y l)
  have e : Matrix.trace (sectionK W 0 (x i) (y i) * C * cap W) =
      Matrix.trace (C * sectionK W 0 (x i) (y i)) := by
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,contract ((cap_fixes hW hw).trans (one_smul ℂ sing).symm),one_smul,
      Matrix.trace_mul_comm]
  have he : line W 0 x y l * cap W = same x y l • cap W := by
    simp only [cap,Matrix.mul_smul,mul_add,contract (line_sing hW hw x y l),smul_add]
    rw [smul_comm (1/2:ℂ) (same x y l) (sectionK W 0 false false),smul_comm (1/2:ℂ) (same x y l) (sectionK W 0 true true)]
  simp only [line_cons,h,add_mul,Matrix.trace_add]
  rw [e,Matrix.mul_assoc,he,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    mul_add,mul_left_comm,cap_raw hw]
  change _ + _ = W.c W.η/2 * (delta (x i) (y i) * same x y l) + _
  unfold insertions C
  ring

#print axioms cap_fixes
#print axioms cap_at_zero
#print axioms cap_raw
#print axioms step
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cut
end
