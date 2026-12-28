import AnnalsGibbs.ClaudeTBAMainF
import AnnalsGibbs.ClaudeTBAMainH
import AnnalsGibbs.ClaudeTBAMomEx
import AnnalsGibbs.ClaudeTBAJump
import AnnalsGibbs.ClaudeTBALimRes

/-!
Statement file for Proposition 4.6 (08_easyplane.tex, l. 156-170), second part: the functions X_{D_j} of (4.28), the harmonic
functions I_{D_j} of (3.16) and the relations (4.35), (4.36), for 0 < α ≤ 1/2.

The rows are the stages `pair α j` = (u_j, A_j, σ_j, v_j, B_j) of Definition 1.1, c_j = B_j, d_j = A_j - B_j, D_j = u_j + v_j.
In (4.28) H_i stands for the transform of the i-th hole density.  That the finite chain leads to these functions, the
limit (3.15), is not asserted here.  `NormalData`, the conditions (3.16), is defined in `ClaudeTBAMainH`.  The source (4.30) is in
`ClaudeTBAMainF4`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Main
open Plane

/-! ### The multipliers of (4.28) -/

/-- The Fourier transform ĥ(k) = ∫ e^{ikx}h(x)dx. -/
def trP (h : ℝ → ℝ) (k : ℝ) : ℂ := ∫ x : ℝ, Complex.exp (k * x * Complex.I) * h x

/-- C_c(k) = cosh(πck). -/
def chP (c k : ℝ) : ℝ := Real.cosh (π * c * k)

/-- S_c(k) = sinh(πck)/sinh(πk), with the value c at k = 0. -/
def shP (c k : ℝ) : ℝ := if k = 0 then c else Real.sinh (π * c * k) / Real.sinh (π * k)

/-- (4.28): R_j^♭ = S_α/C_α - Σ_{i<j} δ_i σ_iH_i/(C_{c_i}C_{d_i}), δ_i = 1 for 0 < d_i < c_i and 0 otherwise. -/
def RflatP (α k : ℝ) (F : ℕ → ℂ) (j : ℕ) : ℂ := shP α k / chP α k - ∑ i ∈ Finset.Ico 1 j,
  if 0 < (pair α i).A - (pair α i).B ∧ (pair α i).A - (pair α i).B < (pair α i).B then
    (pair α i).σ * F i / (chP (pair α i).B k * chP ((pair α i).A - (pair α i).B) k) else 0

/-- (4.28): f_{D_j} = C_{d_j}R_j^♭ - σ_jH_j/C_{c_j}. -/
def fDP (α k : ℝ) (F : ℕ → ℂ) (j : ℕ) : ℂ :=
  chP ((pair α j).A - (pair α j).B) k * RflatP α k F j - (pair α j).σ * F j / chP (pair α j).B k

/-- (4.28): X_{D_j} = f_{D_j} + σ_jS_{d_j}. -/
def XDP (α k : ℝ) (F : ℕ → ℂ) (j : ℕ) : ℂ := fDP α k F j + (pair α j).σ * shP ((pair α j).A - (pair α j).B) k

/-- The function f at the lengths u_j and v_j of stage j: initially f_{1,0} = -S_{1-α} and f_{1,π} = S_α, afterwards f_{D_j} at
the new length D_j and the old value at v_j, in the order of Definition 1.1. -/
def fuvP (α k : ℝ) (F : ℕ → ℂ) : ℕ → ℂ × ℂ
  | 0 => (0, 0)
  | 1 => (-(shP (1-α) k), shP α k)
  | n+2 => if (pair α (n+1)).A - (pair α (n+1)).B < (pair α (n+1)).B then ((fuvP α k F (n+1)).2, fDP α k F (n+1))
      else (fDP α k F (n+1), (fuvP α k F (n+1)).2)

/-- X_{u_j} = f_{u_j} + σ_jS_{A_j}. -/
def XuP (α k : ℝ) (F : ℕ → ℂ) (j : ℕ) : ℂ := (fuvP α k F j).1 + (pair α j).σ * shP (pair α j).A k

/-- X_{v_j} = f_{v_j} - σ_jS_{c_j}. -/
def XvP (α k : ℝ) (F : ℕ → ℂ) (j : ℕ) : ℂ := (fuvP α k F j).2 - (pair α j).σ * shP (pair α j).B k

/-- C_{y/π} applied to the function with the transform Φ: (2π)⁻¹ ∫ cosh(yκ)Φ(κ)e^{-iκx}dκ. -/
def mulP (Φ : ℝ → ℂ) (y x : ℝ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ κ : ℝ, (Real.cosh (y * κ) : ℂ) * Φ κ * Complex.exp (-(κ * x * Complex.I))

/-- X is the bounded continuous integrable function on ℝ whose transform is the multiplier X_{D_j} of (4.28) for the hole
densities H. -/
structure IsXP (α : ℝ) (H : ℕ → ℝ → ℝ) (j : ℕ) (X : ℝ → ℝ) : Prop where
  cont : Continuous X
  int : Integrable X
  bdd : ∃ C, ∀ x, |X x| ≤ C
  tr : ∀ k : ℝ, trP X k = XDP α k (fun i => trP (H i) k) j

/-! ### Comparison with the library -/

section Compare
variable {α : ℝ}

theorem RflatP_eq (k : ℝ) (F : ℕ → ℂ) (j : ℕ) : RflatP α k F j = Rb α k F j := by
  unfold RflatP Rb
  refine congrArg₂ (· - ·) rfl ?_
  have h1 : ∑ i ∈ Finset.Ico 1 j, (if 1 ≤ i ∧ (row α i).sw then
      (row α i).σ * F i / (Ch (row α i).c k * Ch (row α i).d k) else 0 : ℂ) = ∑ i ∈ Finset.range j, if 1 ≤ i ∧ (row α i).sw then
      (row α i).σ * F i / (Ch (row α i).c k * Ch (row α i).d k) else 0 := by
    refine Finset.sum_subset (fun i hi => Finset.mem_range.2 (Finset.mem_Ico.1 hi).2) fun i hi h2 => ?_
    have h3 := Finset.mem_range.1 hi
    refine ite_eq_right fun h4 => h2 (Finset.mem_Ico.2 ⟨h4.1, h3⟩)
  rw [← h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h2 := (Finset.mem_Ico.1 hi).1
  obtain ⟨-, e2, e3, -, e5⟩ := pair_eq α i h2
  rw [e2, e3, e5]
  exact if_congr ⟨fun h => ⟨h2, h⟩, fun h => h.2⟩ rfl rfl

theorem fDP_eq (k : ℝ) (F : ℕ → ℂ) {j : ℕ} (hj : 1 ≤ j) : fDP α k F j = fD α k F j := by
  obtain ⟨-, e2, e3, -, e5⟩ := pair_eq α j hj
  unfold fDP fD Step.d
  rw [RflatP_eq, e2, e3, e5]; rfl

theorem XDP_eq (k : ℝ) (F : ℕ → ℂ) {j : ℕ} (hj : 1 ≤ j) : XDP α k F j = XD α k F j := by
  obtain ⟨-, e2, e3, -, e5⟩ := pair_eq α j hj
  unfold XDP XD Step.d
  rw [fDP_eq k F hj, e2, e3, e5]; rfl

theorem XDP_congr (k : ℝ) {F F' : ℕ → ℂ} {j : ℕ} (hj : 1 ≤ j) (h : ∀ i, 1 ≤ i → i ≤ j → F i = F' i) :
    XDP α k F j = XDP α k F' j := by
  unfold XDP fDP RflatP
  rw [h j hj le_rfl, Finset.sum_congr rfl fun i hi => by
    rw [h i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2.le]]

theorem fuvP_eq (k : ℝ) (F : ℕ → ℂ) : ∀ j, fuvP α k F j = fUV α k F j
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    obtain ⟨-, e2, -, -, e5⟩ := pair_eq α (n+1) (Nat.succ_pos n)
    unfold fuvP fUV Step.d
    rw [e2, e5, fuvP_eq k F (n+1), fDP_eq k F (Nat.succ_pos n)]

theorem fuvP_congr (k : ℝ) {F F' : ℕ → ℂ} : ∀ j, (∀ i, 1 ≤ i → i < j → F i = F' i) → fuvP α k F j = fuvP α k F' j
  | 0 => fun _ => rfl
  | 1 => fun _ => rfl
  | n+2 => fun h => by
    have e1 : fDP α k F (n+1) = fDP α k F' (n+1) := by
      have := XDP_congr (α := α) k (Nat.succ_pos n) fun i h1 h2 => h i h1 (by omega)
      exact add_right_cancel this
    unfold fuvP
    rw [fuvP_congr k (n+1) fun i h1 h2 => h i h1 (by omega), e1]

theorem XuvP_eq (k : ℝ) (F : ℕ → ℂ) {j : ℕ} (hj : 1 ≤ j) : XuP α k F j = XU α k F j ∧ XvP α k F j = XV α k F j := by
  obtain ⟨-, e2, e3, -, e5⟩ := pair_eq α j hj
  unfold XuP XvP XU XV
  rw [fuvP_eq, e2, e3, e5]
  exact ⟨rfl, rfl⟩

variable (h0 : 0 < α) (h : α ≤ 1/2) {b z : ℝ} {l T H : ℕ → ℝ → ℝ}
include h0 h

theorem XDP_lib (hS : Equil α b z l T H) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) (k : ℝ) :
    XDP α k (fun i => trP (H i) k) j = XD α k (fun i => ft (hole α b z i).fn k) j := by
  rw [← XDP_eq k _ h1]
  refine XDP_congr k h1 fun i h3 h4 => ?_
  rw [(hS.eq_lib h0 h h3 (le_trans (by exact_mod_cast h4) h2)).2.2]
  rfl

theorem isXP_lib (hS : Equil α b z l T H) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) :
    IsXP α H j (XDf α (fun i => (hole α b z i).fn) j) ∧
      ∀ X, IsXP α H j X → X = XDf α (fun i => (hole α b z i).fn) j := by
  obtain ⟨c1, c2⟩ := (fX_ft h0 h b z h1 h2).2
  have a1 : IsXP α H j (XDf α (fun i => (hole α b z i).fn) j) :=
    ⟨c1.cont, c1.int, c1.bdd, fun k => by rw [XDP_lib h0 h hS h1 h2]; exact congrFun c2 k⟩
  exact ⟨a1, fun X hX => ft_inj ⟨hX.cont, hX.int, hX.bdd⟩ c1 fun k => (hX.tr k).trans (a1.tr k).symm⟩

theorem normalData_iff (hS : Equil α b z l T H) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) {X : ℝ → ℝ} (hX : IsXP α H j X)
    (I : ℝ → ℝ → ℝ) : NormalData (π * (pair α j).B) X I ↔ Ang.DataRow α b z j I := by
  rw [(isXP_lib h0 h hS h1 h2).2 X hX, (pair_eq α j h1).2.2.2.2]
  exact ⟨fun h => ⟨h.harm, h.zero, h.normal⟩, fun h => ⟨h.harm, h.zero, h.normal⟩⟩

end Compare

/-! ### Statements -/

section Statements
variable {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {b z : ℝ} {l T H : ℕ → ℝ → ℝ}
include h0 h

/-- **Proposition 4.6 (prop:planeP), (4.28)** (08_easyplane.tex, l. 162-169 and 327-332).  Let l, T, H solve (4.22) at b, z and
let j be a row, c_j = B_j.  There is exactly one bounded continuous integrable function X with the transform X_{D_j}.  In the
strip |y| < πc_j there is a harmonic function I with I(x,0) = 0 and π⁻¹∂_yI(x,0) = X(x), (3.16), and every such function satisfies
∂_yI(x,y) = π(C_{y/π}X_{D_j})(x), where the right-hand side is real and continuous for |y| ≤ πc_j, up to the edges. -/
theorem proposition_4_6_X (hS : Equil α b z l T H) {j : ℕ} (h1 : 1 ≤ j) (h2 : Reached α j) :
    ∃ X : ℝ → ℝ, IsXP α H j X ∧ (∀ X', IsXP α H j X' → X' = X) ∧ (∃ I, NormalData (π * (pair α j).B) X I) ∧
      ∃ D : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) {p | |p.2| ≤ π * (pair α j).B} ∧
        (∀ x y, |y| ≤ π * (pair α j).B → (D x y : ℂ) = π * mulP (fun κ => XDP α κ (fun i => trP (H i) κ) j) y x) ∧
        ∀ I, NormalData (π * (pair α j).B) X I → ∀ x y, |y| < π * (pair α j).B → HasDerivAt (I x) (D x y) y := by
  have hr := (reached_iff h0 h j).1 h2
  obtain ⟨a1, a2⟩ := isXP_lib h0 h hS h1 hr
  obtain ⟨b1, b2, b3, b4, b5⟩ := Ang.second_identity_easyPlane h0 h b z h1 hr
  have e1 : (fun κ => XDP α κ (fun i => trP (H i) κ) j) = fun κ => XD α κ (fun i => ft (hole α b z i).fn κ) j :=
    funext fun κ => XDP_lib h0 h hS h1 hr κ
  have e2 := (pair_eq α j h1).2.2.2.2
  rw [e1]
  refine ⟨_, a1, a2, ⟨_, (normalData_iff h0 h hS h1 hr a1 _).2 b1⟩,
    fun x y => π * (Smooth.mulC (fun κ => XD α κ (fun i => ft (hole α b z i).fn κ) j) y x).re, ?_, fun x y hy => ?_,
    fun I hI x y hy => ?_⟩
  · rw [e2]
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn b5)
  · rw [e2] at hy
    change _ = (π : ℂ) * Smooth.mulC _ y x
    rw [Complex.ofReal_mul]
    exact congrArg _ (Complex.ext rfl (b4 x y hy).symm)
  · have hI' := (normalData_iff h0 h hS h1 hr a1 I).1 hI
    rw [e2] at hy
    refine (b3 x y hy).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with v hv
    exact b2 I hI' x v hv

/-- **(4.35), (4.36)** and the initial values in (4.28) (08_easyplane.tex, l. 169 and 377-393).  Let T, ρ be a competitor, H_i its
hole densities, everything understood for the transforms at the real point k.  For the two strings of length one X = 0.  In
an ordinary row j, 2C_cX_{D_j} - X_{u_j} - X_{D_{j+1}} = 2σ_jρ_j, where D_{j+1} = D_j + v_j.  In the last row J,
σS_c + C_cX_{D_J} - X_{u_J} = σ(2T_J - H_J) and σS_c - C_cX_{D_J} + X_{v_J} = σH_J, where D_J = s for α = p/s. -/
theorem equations_4_35_4_36 {ρ : ℕ → ℝ → ℝ} (C : CompetesP α T ρ) (k : ℝ) {F : ℕ → ℂ}
    (hF : ∀ i, F i = trP (holeP α T ρ i) k) :
    XuP α k F 1 = 0 ∧ XvP α k F 1 = 0 ∧
    (∀ j, 1 ≤ j → Reached α (j+1) → (pair α (j+1)).u + (pair α (j+1)).v = (pair α j).u + (pair α j).v + (pair α j).v ∧
      2 * chP (pair α j).B k * XDP α k F j - XuP α k F j - XDP α k F (j+1) = 2 * (pair α j).σ * trP (ρ j) k) ∧
    ∀ J, StopsAt α J →
      (pair α J).σ * shP (pair α J).B k + chP (pair α J).B k * XDP α k F J - XuP α k F J =
        (pair α J).σ * (2 * trP (T J) k - F J) ∧
      (pair α J).σ * shP (pair α J).B k - chP (pair α J).B k * XDP α k F J + XvP α k F J = (pair α J).σ * F J := by
  have hL := isLen_len h0 h
  have C' := (competesP_iff h0 h).1 C
  have e1 : ∀ i, 1 ≤ i → Reached α i → F i = Fh (len α) T ρ (lastP α ρ) k i := fun i h1 h2 => by
    rw [hF, holeP_eq h0 h h1 h2, Fh_of _ _ _ _ _ h1]; rfl
  have hr : ∀ {i j : ℕ}, i ≤ j → Reached α j → Reached α i := fun h1 h2 m h3 h4 => h2 m h3 (by omega)
  have e2 : ∀ j, 1 ≤ j → Reached α j → XDP α k F j = XD α k (Fh (len α) T ρ (lastP α ρ) k) j := fun j h1 h2 => by
    rw [← XDP_eq k _ h1]
    exact XDP_congr k h1 fun i h3 h4 => e1 i h3 (hr h4 h2)
  have e3 : ∀ j, 1 ≤ j → Reached α j → XuP α k F j = XU α k (Fh (len α) T ρ (lastP α ρ) k) j ∧
      XvP α k F j = XV α k (Fh (len α) T ρ (lastP α ρ) k) j := fun j h1 h2 => by
    rw [← (XuvP_eq k _ h1).1, ← (XuvP_eq k _ h1).2]
    unfold XuP XvP
    rw [fuvP_congr k j fun i h3 h4 => e1 i h3 (hr h4.le h2)]
    exact ⟨rfl, rfl⟩
  have h1' := X_one (α := α) k F
  refine ⟨((XuvP_eq k F le_rfl).1).trans h1'.1, ((XuvP_eq k F le_rfl).2).trans h1'.2, fun j h1 h2 => ⟨?_, ?_⟩, fun J hJ => ?_⟩
  · have h3 := next_length α h1
    rw [(pair_eq α (j+1) (Nat.succ_pos j)).1, (pair_eq α (j+1) (Nat.succ_pos j)).2.2.2.1, (pair_eq α j h1).1,
      (pair_eq α j h1).2.2.2.1]
    exact h3
  · have h3 : (j:ℕ∞) < len α := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) ((reached_iff h0 h (j+1)).1 h2)
    have h4 := C'.jump_row hL k h1 h3
    rw [e2 j h1 (hr (Nat.le_succ j) h2), e2 (j+1) (Nat.succ_pos j) h2, (e3 j h1 (hr (Nat.le_succ j) h2)).1,
      (pair_eq α j h1).2.2.1, (pair_eq α j h1).2.2.2.2]
    exact h4
  · have hJ' := (stopsAt_iff h0 h J).1 hJ
    have h2 : Reached α J := hJ.2.1
    have h4 := C'.jump_terminal hJ' hJ'.isLen.eq_len.symm k
    rw [e2 J hJ.1 h2, (e3 J hJ.1 h2).1, (e3 J hJ.1 h2).2, (pair_eq α J hJ.1).2.2.1, (pair_eq α J hJ.1).2.2.2.2, hF J,
      holeP_eq h0 h hJ.1 h2]
    exact h4

omit h0 h in
/-- **(4.37)** (08_easyplane.tex, l. 391-396): in the last row J, with H_J = T_J - ρ_+ + ρ_- and W = T_J - ρ_+ - ρ_-,
T_J - H_J/2 = ρ_+ + W/2 and H_J/2 = ρ_- + W/2. -/
theorem equation_4_37 {J : ℕ} (hJ : StopsAt α J) (T ρ : ℕ → ℝ → ℝ) (x : ℝ) :
    T J x - holeP α T ρ J x / 2 = ρ J x + (T J x - ρ J x - ρ (J+1) x) / 2 ∧
      holeP α T ρ J x / 2 = ρ (J+1) x + (T J x - ρ J x - ρ (J+1) x) / 2 := by
  have e : holeP α T ρ J x = T J x - ρ J x + ρ (J+1) x := by
    unfold holeP; rw [ite_eq_right (by rw [hJ.2.2]; exact lt_irrefl _)]
  rw [e]; constructor <;> ring

end Statements

#print axioms proposition_4_6_X
#print axioms equations_4_35_4_36
#print axioms equation_4_37
end XXZ.AnnalsGibbs.TBA.Main
end
