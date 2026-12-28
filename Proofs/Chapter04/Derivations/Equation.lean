import AFOKernel
import Bridge.Uncond
/-! 4.9, lines 502–509. Differentiate the equation first, then transpose. -/
noncomputable section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Classical Real Topology ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane.Direct

variable {α : ℝ} {J j : ℕ}

theorem field_equation (h : Complete α J) (hj : 1 ≤ j) (hj' : j ≤ J) (b z x : ℝ) :
    DL α b z j x = KP α J (fun i => DH α b z i) j x := by
  have hjJ : (j:ℕ∞) ≤ J := by exact_mod_cast hj'
  have eq (y : ℝ) : lE α b y j x = (if j = 1 then ampl α b * sP α x else 0) +
      KP α J (fun i => hE α b y i) j x := by
    rw [h.isLen.eq_len]
    exact lE_eq h.pos h.le_half b y hj (by rwa [← h.isLen.eq_len]) x
  apply (DL_spec h hj hj' b z x).unique
  simp_rw [eq]
  have cut (p : Prop) [Decidable p] (f : ℝ → ℝ) (d : ℝ) (hf : p → HasDerivAt f d z) :
      HasDerivAt (fun y => if p then f y else 0) (if p then d else 0) z := by
    by_cases hp : p
    · simp only [ite_eq_left hp]; exact hf hp
    · simp only [ite_eq_right hp]; exact hasDerivAt_const _ _
  have h₁ := cut (2 ≤ j)
    (fun y => (row α j).σ * (row α (j-1)).σ * conv (sP (row α j).c) (hE α b y (j-1)) x)
    ((row α j).σ * (row α (j-1)).σ * conv (sP (row α j).c) (DH α b z (j-1)) x)
    fun he => (DH_conv h (j:=j-1) (by omega) (by omega)
      (half_sP (h.isLen.c_pos hj hjJ)) b z x).const_mul _
  have h₂ := cut ((j:ℕ∞) < J)
    (fun y => conv (sP (row α (j+1)).c) (hE α b y (j+1)) x)
    (conv (sP (row α (j+1)).c) (DH α b z (j+1)) x) fun he =>
      DH_conv h (j:=j+1) (by omega) (by exact_mod_cast he : j < J)
        (half_sP (h.isLen.c_pos (by omega) (h.isLen.succ_le he))) b z x
  have h₃ := cut (row α j).sw
    (fun y => conv (dP (row α j).c (row α j).d) (hE α b y j) x)
    (conv (dP (row α j).c (row α j).d) (DH α b z j) x)
    fun he => DH_conv h hj hj' (half_dP (h.isLen.c_pos hj hjJ) he.1) b z x
  exact ((h₁.add h₂).add h₃).const_add (if j = 1 then ampl α b * sP α x else 0)

def pairing (α b z : ℝ) (J : ℕ) :=
  ∑ i ∈ Finset.range J,
    ((∫ x, (tot α b z (i+1)).fn x * DH α b z (i+1) x) -
      ∫ x, (hole α b z (i+1)).fn x * DL α b z (i+1) x)

/-- First equality in the paper. No cancellation using H = qT yet. -/
theorem first_pairing (h : Complete α J) (b z : ℝ) :
    HasDerivAt (fun y => Pr α b y) (pairing α b z J) z := by
  have h0 := (eqComp h.isLen b z).pair h.isLen (DH α b z) (J-1)
    (by rw [Nat.sub_add_cancel h.one_le])
  rw [Nat.sub_add_cancel h.one_le, ite_eq_right (lt_irrefl _), sub_zero] at h0
  have he : pairing α b z J = ∫ x, sP α x * DH α b z 1 x := by
    rw [← h0]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hj : i+1 ≤ J := Finset.mem_range.mp hi
    have hl : 1 ≤ i+1 := by omega
    simp only [TE, holes_eq h.isLen b z hl (by exact_mod_cast hj),
      field_equation h hl hj]
  have hp := (DH_conv h le_rfl h.one_le (half_sP h.pos) b z 0).sub_const (b * eStar α)
  rw [conv_zero α (DH α b z 1)] at hp
  rw [he]
  exact hp.congr_of_eventuallyEq (Eventually.of_forall fun y => Pr_eq α b y)

/-- Second equality: only the explicit derivative in the last row survives. -/
theorem second_pairing (h : Complete α J) (b z : ℝ) :
    pairing α b z J = ∫ x, response α b z J x := by
  rw [← last_only h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hj : i+1 ≤ J := Finset.mem_range.mp hi
  have hl : 1 ≤ i+1 := by omega
  have hp := planeSol h.pos h.le_half b z
  rw [← h.isLen.eq_len] at hp
  rw [← integral_sub
    (mul_bdd_int (tot α b z (i+1)).integrable ((half_sP h.pos).bm (DH α b z (i+1))))
    (mul_bdd_int (hole α b z (i+1)).integrable ((half_sP h.pos).bm (DL α b z (i+1))))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he : (hole α b z (i+1)).fn x =
      qP α z (i+1) (lE α b z (i+1) x) * (tot α b z (i+1)).fn x :=
    hp.hole _ hl (by exact_mod_cast hj) x
  dsimp only [response]
  rw [he, DH_apply _ _ _ hl]
  ring

theorem field_via_rows (h : Complete α J) (b z : ℝ) :
    HasDerivAt (fun y => Gibbs.Bond.pressure b (Real.cos (π * α)) y)
      (∫ x, response α b z J x) z := by
  rw [← second_pairing h]
  exact (first_pairing h b z).congr_of_eventuallyEq
    (Eventually.of_forall (Bridge.pressure_easyPlane h.pos h.le_half b))

#print axioms field_via_rows
end XXZ.AnnalsGibbs.TBA.Plane.Direct
