import AnnalsGibbs.TerminalLift

/-! At the last endpoint the weight in the map pack is wt m η 0 = 1.
The first auxiliary index is nonzero, so taking the quotient by the
scalar matrices leaves this entry unchanged. We use this endpoint to
write the shorter normalized row as a sum of scalar quotient entries
up to a diagonal factor acting on physical inputs.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Terminal
open Matrix Finset Complex
open scoped Real
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Product.ScalarQuotient
set_option maxHeartbeats 950000
variable {M n q : ℕ} {η v : ℂ} {α : ℝ}

def output (i : Fin (M+1)) : Coord (M+1) :=
  ⟨(i.succ,0),fun h => Fin.succ_ne_zero i (Prod.mk.inj h).1⟩

theorem read_fromPair (hp : Interior (M+1) η) (F : Before (M+1)) (i : Fin (M+1)) :
    read true F i = fromPair hp F (output i) := by
  obtain ⟨G,rfl⟩ := (Inversion.Reorder.Interior.pack_bijective hp).2 F
  rw [fromPair_pack]
  simp [read,source,edge,pack,coords,output,wt]

theorem read_entry (hp : Interior (M+1) η) (v : ℂ) (F : Before (M+1))
    (σ : Equiv.Perm (Fin n)) (i : Fin (M+1)) (x y : Bits n) :
    (∑ k, fromPair hp F k • entry (M+1) η v σ (output i) k) x y =
      ((Spin.scalar (M+1) η v)^n)⁻¹ *
        read true (combined (M+1) (M+1) η v (words σ x) (words σ y) *ᵥ F) i := by
  obtain ⟨G,rfl⟩ := (Inversion.Reorder.Interior.pack_bijective hp).2 F
  have he := congrFun (entry_action (M+1) η v σ x y G) (output i)
  rw [fromPair_pack,read_fromPair hp,combined_pack_interior hp,fromPair_pack]
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,Product.action,map_smul,
    Pi.smul_apply,smul_eq_mul] at he
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans he

def phase (q : ℕ) (y : Bits n) := (((-1:ℂ)^q)^n)⁻¹ * sign q true y

theorem phase_norm (q : ℕ) (y : Bits n) : ‖phase q y‖ = 1 := by
  simp [phase,sign_norm,norm_pow]

theorem phase_weight (ha : (M+2:ℝ)*α = q*π) (hv : sinh v ≠ 0) (y : Bits n) :
    ((Spin.scalar (M+1) (MetricForm.Line.anisotropy α) v)^n)⁻¹ *
      weight M (MetricForm.Line.anisotropy α) v true y =
      ((sinh v)^n)⁻¹ * phase q y := by
  rw [scalar_root ha,weight_root ha,mul_pow,pow_right_comm (sinh v) 2 n,phase]
  field_simp

open Step61.Site.Fusion.Spin.MetricForm.Line (anisotropy)

def diagonal (q : ℕ) (σ : Equiv.Perm (Fin n)) : Product.Physical n :=
  Matrix.diagonal fun y => phase q (words σ y)

/-- Coefficients depend only on the angle and on the input auxiliary
basis vector. In particular they are independent of n, v and σ. -/
theorem row_expansion (ha : (M+2:ℝ)*α = q*π) (hp : Interior (M+1) (anisotropy α))
    (j : Fin (M+1)) :
    ∃ c : Coord (M+1) → ℂ, ∀ v : ℂ, sinh v ≠ 0 → S (anisotropy α) v (M+1) ≠ 0 →
      ∀ n (σ : Equiv.Perm (Fin n)) (i : Fin (M+1)),
      (((sinh v)^n)⁻¹ • Pass.row M (anisotropy α) (v+anisotropy α) σ i j) * diagonal q σ =
        ∑ k, c k • entry (M+1) (anisotropy α) v σ (output i) k := by
  obtain ⟨F,hF,hJ⟩ := kernel_onto ha 0 (Pi.single j 1)
  have hj : read true F = Pi.single j 1 := congrArg Prod.snd hJ
  refine ⟨fromPair hp F,?_⟩
  intro v hv hs n σ i
  ext x y
  rw [read_entry hp,read_combined hs hF,hj,Matrix.mulVec_single_one,Pi.smul_apply,
    smul_eq_mul,← mul_assoc,phase_weight ha hv,diagonal,Matrix.mul_diagonal,
    Matrix.smul_apply,smul_eq_mul,row_entry]
  simp only [Matrix.col_apply]
  ring

#print axioms read_fromPair
#print axioms read_entry
#print axioms phase_norm
#print axioms phase_weight
#print axioms row_expansion
end XXZ.AnnalsGibbs.Terminal
end
