import AnnalsGibbs.SpinCluster
import AnnalsGibbs.ShiftRate

/-! The two correlation estimates have different hypotheses. The first
uses the published finite-interval theorem. The second follows from the
normalized trace over the replaced interval and the XXZ conjugation bound. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000
variable {n l d k : ℕ} {r : Bool} {H : Product.State}


theorem acts_adjoint {x y : ℕ} {X : Physical n} (h : ActsOn n x y X) :
    ActsOn n x y Xᴴ := by
  refine ⟨fun i hi hn => away_adjoint (h.1 i hi hn),?_⟩
  have he := congrArg star h.2.eq
  simp only [star_mul,star_sum,Sz_star] at he
  rw [Matrix.star_eq_conjTranspose] at he
  exact he.symm

/-- The second inequality in eq:cluster in the order AB. -/
theorem finite_intervals (h : UniformClustering) (b z Δ : ℝ) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧
      ∀ (n x y a t m : ℕ) (A B : Physical n), x ≤ y → a ≤ t → x < n → a < n →
        ActsOn n x y A → ActsOn n a t B → (y + m < a ∨ t + m < x) →
        let ρ := state (freeExponent b z Δ n)
        ‖(ρ * (A*B)).trace - (ρ*A).trace * (ρ*B).trace‖ ≤
          C^((y+1-x)+(t+1-a)+1) * ‖A‖ * ‖B‖ * Real.exp (-γ*m) := by
  obtain ⟨C,γ,hC,hγ,hc⟩ := intervalDecay_of_uniform h b z Δ
  refine ⟨C,γ,hC,hγ,?_⟩
  intro n x y a t m A B hxy hat hx ha hA hB hg
  simpa only [connected,conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose] using
    hc n x y a t m Aᴴ B hxy hat hx ha (acts_adjoint hA) hB hg

def insertion (H : Product.State) (r : Bool) (d n : ℕ) (i : Site d n) : Physical n :=
  let S := root H n
  let R := interval (root H) r d n i
  S⁻¹ * (R * Rᴴ) * S⁻¹

theorem insertion_eq (hh : IsSelfAdjoint (H n)) (i : Site d n) :
    insertion H r d n i = 1 - centred H r d n i := by
  have hs : (root H n)ᴴ = root H n := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp (root_unit hh)
  simp only [centred,insertion,hs,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hi,one_mul,Matrix.mul_nonsing_inv _ hi,sub_sub_cancel]

theorem insertion_covariance {s : Bool} (hh : IsSelfAdjoint (H n)) (i : Site d n) (j : Site l n) :
    let ρ := state (H n)
    let A := insertion H r d n i
    let B := insertion H s l n j
    (ρ * (A*B)).trace - (ρ*A).trace * (ρ*B).trace =
      (ρ * ((centred H r d n i)ᴴ * centred H s l n j)).trace := by
  have ht : (state (H n)).trace = 1 := by
    apply Complex.ext
    · exact state_trace hh
    · exact (Complex.nonneg_iff.mp (state_pos hh).posSemidef.trace_nonneg).2.symm
  simp only [insertion_eq hh,centred_star,Matrix.mul_sub,Matrix.sub_mul,one_mul,mul_one,
    trace_sub,centred_mean hh,ht]
  ring

theorem finite_insertions (b z Δ : ℝ) (r s : Bool) (hd : d ≤ n) (hl : l ≤ n)
    (i : Site d n) (j : Site l n) (m : ℕ)
    (hgap : start r i+d+m < start s j ∨ start s j+l+m < start r i) :
    let H := freeExponent b z Δ
    let ρ := state (H n)
    let A := insertion H r d n i
    let B := insertion H s l n j
    ‖(ρ * (A*B)).trace - (ρ*A).trace * (ρ*B).trace‖ ≤
      shiftCost (controlSize b z Δ d) d * shiftError (controlSize b z Δ l) l 0 * (2:ℝ)⁻¹ ^ m := by
  dsimp only
  rw [insertion_covariance (s:=s) (free_self _ _ _ _) i j]
  apply (separated_centred b z Δ hd hl i j m hgap).trans_eq
  rw [inv_pow,← div_eq_mul_inv,eq_div_iff (by positivity),mul_assoc,shiftError_mul]

#print axioms acts_adjoint
#print axioms finite_intervals
#print axioms insertion_eq
#print axioms insertion_covariance
#print axioms finite_insertions

end XXZ.AnnalsGibbs.Gibbs.Bond
end
