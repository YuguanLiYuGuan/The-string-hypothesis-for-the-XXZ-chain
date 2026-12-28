import AFBJoint
import ProofAttainRegimes
import StringsIX.SelectSpectrum
import AnnalsGibbs.EFamilyVII

/-! Annals 2ceadfc, 02_spectrum.tex:72–89. The descending list of sites
is used for both end conditions. For open ends b is the outside field g₊
and d is the inside field g₋. In the periodic case b is the twist φ.
The energy identities apply to the same columns at zero displacement. -/

noncomputable section
namespace XXZ.Annals55.BetheFrame.Inhomogeneous
open Matrix Complex
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Frame Values Coeff line_witness line_support)
open Gibbs.Bond (liftVector lift_unit)
open scoped Real ComplexConjugate
set_option maxHeartbeats 1200000

variable {L M : ℕ} {l : List (Fin L)} {hl : l.Nodup} {hall : ∀ i, i ∈ l}
  {per : Bool} {z : ℂ} {t b d Δ : ℝ} {ξ : Fin L → ℝ}
  {V : Frame L M} {w : Values L M} {q : Coeff L M}

/-- Every joint eigenvalue agrees at all u with one column of the basis. -/
theorem JointBasis.real_solution (h : JointBasis per hl hall z ξ t b d V w q)
    {v : EuclideanSpace ℂ (Sector L M)} (hv : v ≠ 0) {f : ℂ → ℂ}
    (hf : ∀ u, transfer per M l z (shifts ξ) t b d u *ᵥ v.ofLp = f u • v.ofLp) :
    ∃ i, w i = f ∧ (equation per M z (shifts ξ) t b d f).RealSolution (q i) := by
  obtain ⟨i, hi⟩ := line_witness V hv
  have hw : w i = f := funext fun u =>
    line_support (B:=V) (f:=fun j => w j u) (v:=v) (fun j => (h.1 j).1 u) (hf u) i hi
  exact ⟨i, hw, hw ▸ (h.1 i).2⟩

/-- For homogeneous sites the very same basis diagonalizes the reduced
Hamiltonian. Energy.open_family also treats the case Δ = 0. -/
theorem JointBasis.energy (h : JointBasis per (noDup true L) (memOrder true L) z ξ t b d V w q)
    (hL : 2 ≤ L) (hξ : ξ = 0) (ht : z = 0 → t = 1)
    (he : Limit.s z (I*t) ≠ 0) (hΔ : Limit.c z (I*t) = Δ) (i : Sector L M) :
    ∃ e : ℝ, Gibbs.Bond.reduced Δ (if per then 0 else d) (if per then 0 else b)
      (if per then b else 0) per L *ᵥ (liftVector (spinBasis V i)).ofLp =
      (e:ℂ) • (liftVector (spinBasis V i)).ofLp := by
  have h0 : shifts ξ = 0 := by ext; simp [shifts,hξ]
  have hi := (h.1 i).1
  simp only [h0, transfer_zero] at hi
  have hu := lift_unit (spinBasis V) i
  rw [spinBasis, OrthonormalBasis.map_apply] at hu ⊢
  cases per
  · refine Energy.open_family hL ht he hΔ hu (fun u => ⟨w i u, ?_⟩)
    exact lift_eigenvalue (Limit.opFull (Energy.chain L) z (I*t) (Limit.ratio z t b) (Limit.ratio z t d) u)
      (fun N => Limit.openTransfer N (Energy.chain L) z t b d u)
      (fun _ => Limit.op_restrict _ _ _ _ _ _) (hi u)
  · refine Energy.periodic_family hL ht he hΔ hu (fun u => ⟨w i u, ?_⟩)
    exact lift_eigenvalue (Limit.perFull (Energy.chain L) z (I*t) (Q.twist b) u)
      (fun N => Limit.periodicTransfer N (Energy.chain L) z t b u)
      (fun _ => Limit.per_restrict _ _ _ _ _) (hi u)

/-- Lemma 2.1 for all real site parameters in the three physical regimes.
The conclusion supplies the normalized regular Bethe approximation in
JointBasis, all joint eigenvalues including coincidences, and the
Hamiltonian assertion at homogeneous sites. -/
theorem lemma_2_1 (per : Bool) (hL : 2 ≤ L) (hM : M ≤ L)
    (ξ : Fin L → ℝ) (b d : ℝ)
    (regime : (z = 1 ∧ 0 < t ∧ t < π ∧ Δ = Real.cos t) ∨
      (z = I ∧ 0 < t ∧ Δ = Real.cosh t) ∨ (z = 0 ∧ t = 1 ∧ Δ = 1)) :
    ∃ (V : Frame L M) (w : Values L M) (q : Coeff L M),
      JointBasis per (noDup true L) (memOrder true L) z ξ t b d V w q ∧
      (∀ (v : EuclideanSpace ℂ (Sector L M)), v ≠ 0 → ∀ f : ℂ → ℂ,
        (∀ u, transfer per M (Energy.chain L) z (shifts ξ) t b d u *ᵥ v.ofLp = f u • v.ofLp) →
        ∃ i, w i = f ∧ (equation per M z (shifts ξ) t b d f).RealSolution (q i)) ∧
      (ξ = 0 → ∀ i, ∃ e : ℝ, Gibbs.Bond.reduced Δ (if per then 0 else d) (if per then 0 else b)
        (if per then b else 0) per L *ᵥ (liftVector (spinBasis V i)).ofLp =
        (e:ℂ) • (liftVector (spinBasis V i)).ofLp) := by
  have h : (conj z = z ∨ conj z = -z) ∧ (z = 0 → t = 1) ∧
      Limit.s z (I*t) ≠ 0 ∧ Limit.c z (I*t) = Δ := by
    rcases regime with ⟨rfl, h0, hπ, rfl⟩ | ⟨rfl, h0, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨Or.inl (map_one _), by simp, ?_, ?_⟩
      · rw [s_one]; exact plane_nonzero h0 hπ
      · simp [Limit.c, mul_comm I, Complex.cosh_mul_I, Complex.ofReal_cos]
    · refine ⟨Or.inr conj_I, by simp [I_ne_zero], ?_, ?_⟩
      · rw [Limit.s_I,mul_comm,Complex.sin_mul_I,← ofReal_sinh]
        exact mul_ne_zero (ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr h0).ne') I_ne_zero
      · rw [Limit.c_I,mul_comm,Complex.cos_mul_I,Complex.ofReal_cosh]
    · exact ⟨Or.inl (map_zero _), fun _ => rfl, by simp [Limit.s_zero,I_ne_zero],
        by simp [Limit.c_zero]⟩
  obtain ⟨hz,ht,he,hΔ⟩ := h
  obtain ⟨V,w,q,hV⟩ := common_basis per hM (noDup true L) (memOrder true L) hz he ξ b d
  exact ⟨V,w,q,hV,fun _ hv _ hf => hV.real_solution hv hf,fun hξ => hV.energy hL hξ ht he hΔ⟩

#print axioms JointBasis.real_solution
#print axioms JointBasis.energy
#print axioms lemma_2_1
end XXZ.Annals55.BetheFrame.Inhomogeneous
end
