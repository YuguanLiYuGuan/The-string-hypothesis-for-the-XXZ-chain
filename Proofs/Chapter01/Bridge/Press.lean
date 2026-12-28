import StringsIX.ThermoPress
import AnnalsGibbs.BondModel
import AnnalsGibbs.ClaudeTBAGapD18

/-!
The physical pressure p(b,z) = lim L⁻¹ log Tr e^{-b𝐇 + z(N-L/2)} of the two formalizations is the same function.

`Chain.physH`, `Chain.Zp` and `Chain.press` (`ClaudeTBAPress`, `ClaudeTBAGapD18`) are compared with `Gibbs.Bond.hamiltonian`,
`Gibbs.partition` of `Gibbs.Bond.exponent` and `Gibbs.Bond.pressure` (`AnnalsGibbs.BondModel`, `AnnalsGibbs.GibbsWeight`,
`StringsIX.ThermoPress`).  The partition functions of a chain of L = n + 2 sites are equal for every J ≠ 0, all end fields and
twists and both kinds of ends (`Zp_partition`), and the pressures are equal for all real Δ, b, z (`press_eq`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter
open scoped Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge
open Gibbs

/-- A matrix at one site. -/
theorem site_tensor {n : ℕ} (j : Fin n) (m : Matrix Bool Bool ℂ) :
    Chain.site j m = Bond.tensor (fun k => if k.val = j.val then m else 1) := by
  ext σ τ
  unfold Chain.site Bond.tensor
  rw [Matrix.of_apply]
  by_cases h : ∀ i, i ≠ j → σ i = τ i
  · rw [ite_eq_left h, Finset.prod_eq_single j]
    · simp
    · intro b _ hb
      have : b.val ≠ j.val := fun e => hb (Fin.ext e)
      have e : (if b.val = j.val then m else 1) = (1 : Matrix Bool Bool ℂ) := ite_eq_right this
      change (if b.val = j.val then m else 1) (σ b) (τ b) = 1
      rw [e, h b hb, Matrix.one_apply_eq]
    · exact fun h1 => absurd (Finset.mem_univ _) h1
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hs⟩ := h
    have : i.val ≠ j.val := fun e => hi (Fin.ext e)
    have e : (if i.val = j.val then m else 1) = (1 : Matrix Bool Bool ℂ) := ite_eq_right this
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    change (if i.val = j.val then m else 1) (σ i) (τ i) = 0
    rw [e, Matrix.one_apply_ne hs]

theorem site_E {n : ℕ} (j : Fin n) (a b : Bool) : Chain.site j (Matrix.single a b 1) = Bond.E n j a b := site_tensor j _

theorem sp_E {n : ℕ} (j : Fin n) : Chain.sp j = Bond.E n j false true := by
  rw [← site_E]
  unfold Chain.sp
  congr 1
  ext a b
  cases a <;> cases b <;> simp [Chain.pauliX, Chain.pauliY, Matrix.single, one_add_one_eq_two]

theorem sm_E {n : ℕ} (j : Fin n) : Chain.sm j = Bond.E n j true false := by
  rw [← site_E]
  unfold Chain.sm
  congr 1
  ext a b
  cases a <;> cases b <;> simp [Chain.pauliX, Chain.pauliY, Matrix.single, one_add_one_eq_two]

theorem sz_E {n : ℕ} (j : Fin n) : Chain.sz j = Bond.Sz n j := by
  unfold Bond.Sz Chain.sz
  rw [← site_E, ← site_E]
  ext σ τ
  rw [Matrix.smul_apply, Matrix.sub_apply]
  unfold Chain.site
  by_cases h : ∀ i, i ≠ j → σ i = τ i
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    cases σ j <;> cases τ j <;> simp [Chain.pauliZ, Matrix.single]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; simp

theorem num_E (n : ℕ) : Chain.num n = Bond.centeredNumber n := by
  unfold Chain.num Bond.centeredNumber
  rw [Finset.sum_range]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => sz_E j)

theorem bond_E {n : ℕ} (Δ φ : ℝ) (j k : Fin n) : Chain.bond Δ φ j k = Bond.interactionEnergy Δ φ n j k := by
  unfold Chain.bond Bond.interactionEnergy
  rw [sp_E, sm_E, sp_E, sm_E, sz_E, sz_E]
  have e1 : star (Bond.phase φ) = Complex.exp (-(Complex.I * φ)) := by
    unfold Bond.phase
    change (starRingEnd ℂ) _ = _
    rw [← Complex.exp_conj]; congr 1; simp [mul_comm]
  have e2 : Bond.phase φ = Complex.exp (Complex.I * φ) := by unfold Bond.phase; rw [mul_comm]
  rw [e1, e2]
  ext σ τ
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

theorem physH_E (J h hL hR Δ φ : ℝ) (per : Bool) (n : ℕ) :
    Chain.physH J h hL hR Δ φ per n = Bond.hamiltonian J h hL hR Δ φ per (n+2) := by
  unfold Chain.physH Bond.hamiltonian Bond.endEnergy
  rw [ite_eq_left (by omega : 2 ≤ n+2), num_E, show n+2-1 = n+1 from rfl, Finset.sum_range]
  have e : ∀ (r : ℝ) (A : Matrix (Chain.Conf (n+2)) (Chain.Conf (n+2)) ℂ), (r : ℂ) • A = r • A := fun r A => by
    ext σ τ
    simp [Matrix.smul_apply, Complex.real_smul]
  have en : ∀ (r : ℝ) (A : Matrix (Chain.Conf (n+2)) (Chain.Conf (n+2)) ℂ), (-(r : ℂ)) • A = (-r) • A := fun r A => by
    rw [← e, Complex.ofReal_neg]
  rw [e, e, e, en, en]
  simp only [bond_E, sz_E]
  rfl

/-- **The partition functions of the two formalizations are equal**, for every J ≠ 0, all fields, twists and ends, L = n+2. -/
theorem Zp_partition {J : ℝ} (hJ : J ≠ 0) (h hL hR φ : ℝ) (per : Bool) (Δ b z : ℝ) (n : ℕ) :
    Chain.Zp J h hL hR φ per Δ b z n = Gibbs.partition (Bond.exponent b z Δ (hL/J) (hR/J) φ per (n+2)) := by
  rw [Bond.exponent_eq J h hL hR b z Δ φ per hJ]
  unfold Chain.Zp Gibbs.partition Bond.dimensionless Chain.bH
  rw [physH_E, num_E]
  have e : ∀ (r : ℝ) (A : Matrix (Chain.Conf (n+2)) (Chain.Conf (n+2)) ℂ), (r : ℂ) • A = r • A := fun r A => by
    ext σ τ
    simp [Matrix.smul_apply, Complex.real_smul]
  have e1 : (-2 / (J:ℂ)) = ((-2/J : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (-(b:ℂ)) = ((-b : ℝ) : ℂ) := by push_cast; rfl
  rw [e1, e2, e, e, e, e]

/-- **The two pressures are equal** for all real Δ, b, z. -/
theorem press_eq (Δ b z : ℝ) : Chain.press Δ b z = Bond.pressure b Δ z := by
  have h1 := Chain.press_tendsto one_ne_zero 0 0 0 (fun _ => 0) false Δ b z
  have h2 := (Bond.pressure_xxz b Δ z (0/1) (0/1) 0 false).comp (tendsto_add_atTop_nat 2)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  unfold Chain.freeE
  rw [Zp_partition one_ne_zero]
  rfl

#print axioms Zp_partition
#print axioms press_eq
end XXZ.AnnalsGibbs.TBA.Bridge
end
