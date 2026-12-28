import AnnalsGibbs.BondSite

/-! Contributions to the exponent -b 𝐇 + z(N-L/2). False denotes spin up.
The exchange is written in both orders of raising and lowering, with
opposite phases. The field is assigned once to each site. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {n d : ℕ}

def Sz (n i : ℕ) := (1/2:ℝ) • (E n i false false - E n i true true)

def phase (φ : ℝ) := Complex.exp (φ * Complex.I)

def pair (b Δ φ : ℝ) (n i j : ℕ) : Physical n :=
  b • (star (phase φ) • (E n i false true * E n j true false) +
       phase φ • (E n i true false * E n j false true) +
       (2*Δ) • (Sz n i * Sz n j - (1/4:ℝ) • (1 : Physical n)))

def pairBound (b Δ : ℝ) := |b| * (1 + 1 + |2*Δ| * (1*1 + 1/4*1))

theorem Sz_star (n i : ℕ) : star (Sz n i) = Sz n i := by
  simp only [Sz,star_smul,star_trivial,star_sub,E_star]

def Away (A : Physical n) (i : ℕ) := ∀ a b, Commute A (E n i a b)

theorem Away.Sz_comm {i : ℕ} {A : Physical n} (hi : Away A i) :
    Commute A (Sz n i) := ((hi _ _).sub_right (hi _ _)).smul_right _

theorem Away.pair_comm {i j : ℕ} {A : Physical n} (hi : Away A i) (hj : Away A j)
    (b Δ φ : ℝ) : Commute A (pair b Δ φ n i j) := by
  exact ((((hi _ _).mul_right (hj _ _)).smul_right _).add_right
    (((hi _ _).mul_right (hj _ _)).smul_right _) |>.add_right
    (((hi.Sz_comm.mul_right hj.Sz_comm).sub_right
      ((Commute.one_right _).smul_right _)).smul_right _)).smul_right _

theorem Sz_away {i j : ℕ} (h : i ≠ j) : Away (Sz n i) j :=
  fun a b => (Away.Sz_comm (A:=E n j a b) (fun _ _ => E_commute h.symm _ _ _ _)).symm

theorem pair_away {i j k : ℕ} (hi : i ≠ k) (hj : j ≠ k) (b Δ φ : ℝ) :
    Away (pair b Δ φ n i j) k :=
  fun a c => (Away.pair_comm (A:=E n k a c)
    (fun _ _ => E_commute hi.symm _ _ _ _) (fun _ _ => E_commute hj.symm _ _ _ _) b Δ φ).symm

theorem pair_star (b Δ φ : ℝ) {i j : ℕ} (h : i ≠ j) :
    star (pair b Δ φ n i j) = pair b Δ φ n i j := by
  simp only [pair,star_smul,star_trivial,star_add,star_mul,star_star,star_sub,
    E_star,Sz_star,star_one]
  rw [(E_commute h.symm false true true false).eq,
    (E_commute h.symm true false false true).eq,
    (Sz_away h.symm).Sz_comm.eq,add_comm (phase φ • _)]

theorem Sz_norm (n i : ℕ) : ‖Sz n i‖ ≤ 1 := by
  rw [Sz,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := (norm_sub_le _ _).trans (add_le_add (E_norm n i false false) (E_norm n i true true))
  linarith

theorem pair_norm (b Δ φ : ℝ) (n i j : ℕ) :
    ‖pair b Δ φ n i j‖ ≤ pairBound b Δ := by
  have hp : ‖phase φ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  unfold pair pairBound
  rw [norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) (abs_nonneg b)
  · rw [norm_smul,norm_star,hp,one_mul]
    refine (norm_mul_le _ _).trans ?_
    simpa only [one_mul] using mul_le_mul (E_norm n i false true) (E_norm n j true false)
      (norm_nonneg _) zero_le_one
  · rw [norm_smul,hp,one_mul]
    refine (norm_mul_le _ _).trans ?_
    simpa only [one_mul] using mul_le_mul (E_norm n i true false) (E_norm n j false true)
      (norm_nonneg _) zero_le_one
  · rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul (Sz_norm _ _) (Sz_norm _ _) (norm_nonneg _) zero_le_one))
      ?_)) (abs_nonneg _)
    rw [norm_smul,Real.norm_eq_abs,norm_one,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]

def field (z : ℝ) (n i : ℕ) := (-z) • Sz n i

theorem field_norm (z : ℝ) (n i : ℕ) : ‖field z n i‖ ≤ |z| := by
  rw [field,norm_smul,norm_neg,Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_left (Sz_norm n i) (abs_nonneg z)

theorem field_star (z : ℝ) (n i : ℕ) : star (field z n i) = field z n i := by
  simp only [field,star_smul,star_trivial,Sz_star]

theorem field_away {i j : ℕ} (h : i ≠ j) (z : ℝ) : Away (field z n i) j :=
  fun _ _ => (Sz_away h _ _).smul_left _

theorem Away.field_comm {i : ℕ} {A : Physical n} (hi : Away A i) (z : ℝ) :
    Commute A (field z n i) := hi.Sz_comm.smul_right _

#print axioms pair_star
#print axioms pair_norm
#print axioms Away.pair_comm
#print axioms field_star
#print axioms field_norm
end XXZ.AnnalsGibbs.Gibbs.Bond
end
