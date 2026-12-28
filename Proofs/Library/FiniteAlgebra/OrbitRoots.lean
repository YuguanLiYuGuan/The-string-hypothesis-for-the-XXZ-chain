import XXZ.PhaseThreeOrbitTrace
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The arithmetic hypotheses of the full-orbit formulas reduce to
coprimality of numerator and denominator. -/
noncomputable section
open Complex Polynomial Finset
open scoped Real
namespace XXZ.Step60.Fusion
open Step37 FcWronskian
variable {m d : ℕ}

def angle (d m : ℕ) : ℂ := π*I*((d:ℂ)/m)

theorem angle_re (d m : ℕ) : (angle d m).re = 0 := by
  rw [angle, show (d:ℂ)/m=(((d:ℝ)/m:ℝ):ℂ) by push_cast; rfl]
  simp

theorem angle_eq (hm : 0 < m) (d : ℕ) :
    (m:ℂ)*angle d m = (d:ℂ)*π*I := by
  have h : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold angle;field_simp

theorem angle_regular (hm : 0 < m) (hd : d.Coprime m) (k : ℕ) (hk : 0 < k) (hl : k < m) :
    sinh ((k:ℂ) * angle d m) ≠ 0 := by
  intro h
  rw [sinh,div_eq_zero_iff] at h
  have e := sub_eq_zero.mp (h.resolve_right two_ne_zero)
  apply (isPrimitiveRoot_exp_of_coprime d m hm.ne' hd).pow_ne_one_of_pos_of_lt hk.ne' hl
  rw [← exp_nat_mul, show (k:ℂ)*(2*π*I*((d:ℂ)/m))=k*angle d m + k*angle d m by
    unfold angle;ring,exp_add]
  exact (congrArg (fun z => z * exp ((k:ℂ)*angle d m)) e).trans
    (by rw [← exp_add,neg_add_cancel,exp_zero])

theorem orbit_complete (hm : 0 < m) (hd : d.Coprime m) {v : ℂ} (hv : 0 < v.re) :
    ∏ i : Fin m, (X - C (s (v+(i.val:ℂ)*angle d m))) =
      orbitZ m - C ((orbitZ m).eval (s v)) :=
  orbit_nodal hm (orbit_nodes (angle_re d m) (angle_regular hm hd) hv)
    (fun _ => orbitZ_shift (angle_eq hm d) v _)

theorem ratio_at_angle {n : ℕ} {τ : ℂ → ℂ} {q r : ℂ[X]}
    (hm : 2 ≤ m) (hd : d.Coprime m)
    (hq : solves n (angle d m) τ q) (hr : solves n (angle d m) τ r) (hr' : r ≠ 0)
    (h : q.natDegree+r.natDegree < 2*n) :
    ∃ A B : ℂ[X], B ≠ 0 ∧ q * B.comp (orbitZ m) = r * A.comp (orbitZ m) :=
  hq.ratio hr hr' h hm (angle_re d m) (angle_eq (by omega) d) (angle_regular (by omega) hd)

end XXZ.Step60.Fusion

