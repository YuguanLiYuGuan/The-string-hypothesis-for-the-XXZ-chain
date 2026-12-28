import AnnalsGibbs.ClaudeTBAIrr
import AnnalsGibbs.ClaudeTBAGapD

/-!
The equilibrium densities at irrational angles as an input of (5.3) and (1.6).  For an infinite table, that is, for
irrational α with 0 < α ≤ 1/2 (`inf_of_irrational`), and for all real b and z, the solution of (4.22) has positive
densities T_r and ρ_r and holes with integrable transforms.  The functions I_{D_j} of (4.28) are determined for |y| < πc_j
by their values and normal derivatives at y = 0, and they are equal to JD there.  Hence a measure that is invariant under
complex conjugation, has at most the mass ν(b,z) and satisfies (5.3) for all rows is the right side of (1.6) with the
equilibrium densities.  For z ≤ 0 the mass ν(b,z) is determined by P_z = ν - 1/2.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth

variable {α : ℝ} {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} {μ : Measure Cyl} {I J : ℕ → ℝ → ℝ → ℝ}

/-! ### Primitives in the height -/

/-- The functions JD vanish at y = 0 and have the derivatives π C_{y/π} X_{D_j}(x) for |y| < πc_j. -/
theorem prim_J (hL : IsLen α Λ) (hr : Reg Λ H) : Prim Λ α H (JD α H) where
  zero _ _ _ x := Jf_zero _ x
  deriv j h1 h2 x y hy := by
    have hd : Decay (π * (row α j).c) (XDh α H j) := by
      rw [XDh_eq hL hr h1 h2]
      exact XD_decay hL h1 h2 (hr.upto h2) (hr.ft j h1 h2)
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (mulS_deriv hd hy x)
    exact h3.congr_deriv (Complex.re_ofReal_mul _ _)

/-- The functions I_{D_j} are determined by their values and derivatives. -/
theorem prim_unique (hI : Prim Λ α H I) (hJ : Prim Λ α H J) {j : ℕ} (h1 : 1 ≤ j) (hj : (j:ℕ∞) ≤ Λ) (x : ℝ) {y : ℝ}
    (hy : |y| < π * (row α j).c) : I j x y = J j x y := by
  have hb : 0 < π * (row α j).c := (abs_nonneg y).trans_lt hy
  have h2 : ∀ v ∈ Ioo (-(π * (row α j).c)) (π * (row α j).c), HasDerivAt (fun y => I j x y - J j x y) 0 v := fun v hv =>
    ((hI.deriv j h1 hj x v (abs_lt.2 hv)).sub (hJ.deriv j h1 hj x v (abs_lt.2 hv))).congr_deriv (sub_self _)
  have h3 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun v hv => (h2 v hv).differentiableAt.differentiableWithinAt) (fun v hv => (h2 v hv).deriv)
    (abs_lt.1 hy : y ∈ Ioo (-(π * (row α j).c)) (π * (row α j).c)) (⟨by linarith, hb⟩ : (0:ℝ) ∈ Ioo _ _)
  beta_reduce at h3
  rw [hI.zero j h1 hj, hJ.zero j h1 hj, sub_self] at h3
  exact sub_eq_zero.1 h3

/-! ### The equilibrium densities -/

theorem eq_holes (hL : IsLen α Λ) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ) :
    Plane.holes Λ (TE α b z) (rhoE Λ α b z) (tauE Λ α b z) j = (hole α b z j).fn :=
  funext fun x => holes_eq hL b z h1 h2 x

/-- The holes of the solution of (4.22) at (b,z). -/
def hE (Λ : ℕ∞) (α b z : ℝ) : ℕ → ℝ → ℝ := Plane.holes Λ (TE α b z) (rhoE Λ α b z) (tauE Λ α b z)

/-- The holes of the solution of (4.22) are continuous, bounded and integrable with integrable transforms. -/
theorem eq_reg (hL : IsLen α Λ) (b z : ℝ) : Reg Λ (hE Λ α b z) where
  ci j h1 h2 := by
    unfold hE
    rw [eq_holes hL b z h1 h2]
    exact ⟨(hole α b z j).fn.continuous, (hole α b z j).integrable, ‖(hole α b z j).fn‖,
      fun x => (hole α b z j).fn.norm_coe_le_norm x⟩
  ft j h1 h2 := by
    unfold hE
    rw [eq_holes hL b z h1 h2]
    exact ft_integrable (solution_si hL.pos hL.le_half b z h1 (hL.eq_len ▸ h2)).2.1

/-- The densities T_r and ρ_r of the solution of (4.22) are positive. -/
theorem eq_pos (hL : IsLen α Λ) (b z : ℝ) :
    ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ x, 0 < TE α b z r x ∧ 0 < rhoE Λ α b z r x := fun r h1 h3 x => by
  have h2 := (pos_all hL.pos hL.le_half b z r h1 (hL.eq_len ▸ h3) x).1
  exact ⟨h2, mul_pos h2 (thE_mem Λ α b z r x).1⟩

theorem eq_prim_J (hL : IsLen α Λ) (b z : ℝ) : Prim Λ α (hE Λ α b z) (JD α (hE Λ α b z)) := prim_J hL (eq_reg hL b z)

/-- The functions I_{D_j} of (4.28): harmonic for |y| < πc_j, zero at y = 0, with ∂_y I_{D_j}(x,0) = π X_{D_j}(x). -/
theorem eq_prim (hL : IsLen α Λ) (b z : ℝ)
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (h0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ x, I j x 0 = 0)
    (hd : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) :
    Prim Λ α (hE Λ α b z) I where
  zero := h0
  deriv j h1 h2 x y hy := by
    have e : XDh α (hE Λ α b z) j = fun κ => XD α κ (fun i => ft (hole α b z i).fn κ) j :=
      funext fun κ => XD_congr_le α κ (fun i hi hi' => by
        unfold hE; rw [hh_of _ _ hi, eq_holes hL b z hi (le_trans (by exact_mod_cast hi') h2)]) h1
    rw [e]
    exact (prop_4_6_continuation hL.pos hL.le_half b z h1 (hL.eq_len ▸ h2) (hI j h1 h2) (h0 j h1 h2) (hd j h1 h2)).1 x y hy

/-- **(1.6) at irrational angles with the equilibrium densities, from (5.3).**  Let α be irrational, 0 < α ≤ 1/2, and let I_{D_j}
be the functions of (4.28) for the solution of (4.22) at (b,z).  Let μ be a finite measure on the cylinder with its two ends,
invariant under complex conjugation, of mass at most ν(b,z), and let its potential satisfy (5.3) for the lengths D_j of
all rows.  Then μ is the right side of (1.6), without mass at the ends. -/
theorem strings_irrational [IsFiniteMeasure μ] (hL : IsLen α ⊤) (b z : ℝ)
    (hI : ∀ j, 1 ≤ j → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (h0 : ∀ j, 1 ≤ j → ∀ x, I j x 0 = 0)
    (hd : ∀ j, 1 ≤ j → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0)
    (hμ : μ.map reflCyl = μ) (hm : μ.real univ ≤ nuE ⊤ α b z) (h : Diff ⊤ α I μ) :
    μ = (Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl) :=
  strings_of_diff hL (eqComp hL b z) (eq_reg hL b z) (eq_prim hL b z (fun j h1 _ => hI j h1) (fun j h1 _ => h0 j h1) fun j h1 _ => hd j h1) hμ hm h

/-! ### The field -/

/-- If P_z(b,z) = ν - 1/2 at a field z ≤ 0, the equilibrium at (b,z) has the particle number ν.  This fails for z > 0,
because P is even in z and the particle numbers of an infinite table are at most 1/2. -/
theorem nuE_field (hL : IsLen α ⊤) (b : ℝ) {z ν : ℝ} (hz : z ≤ 0) (h : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) :
    nuE ⊤ α b z = ν := by
  have := (hasDerivAt_Pr_z_inf hL b hz).unique h
  linarith

/-- For irrational α, 0 < α ≤ 1/2, and every 0 < ν ≤ 1/2 there is a unique z ≤ 0 with P_z(b,z) = ν - 1/2. -/
theorem field_irrational (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (b : ℝ) {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/2) :
    ∃! z, z ≤ 0 ∧ HasDerivAt (fun z => Pr α b z) (ν - 1/2) z :=
  exists_unique_field (inf_of_irrational h0 h hi) b hν hν'

#print axioms prim_J
#print axioms prim_unique
#print axioms eq_reg
#print axioms eq_pos
#print axioms eq_prim_J
#print axioms eq_prim
#print axioms strings_irrational
#print axioms nuE_field
#print axioms field_irrational
end XXZ.AnnalsGibbs.TBA.Ang
end
