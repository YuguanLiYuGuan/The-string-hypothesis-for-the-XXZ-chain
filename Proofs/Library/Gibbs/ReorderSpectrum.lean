import AnnalsGibbs.ReorderMean

/-! Proposition 3.2. Normalize the two products by the same edge factors.
For the remainder, use the finite fusion identity only at regular values
of Q. Extend the eigenvector equation by continuity. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 850000

variable {M N L : ℕ}

/-- Each edge contributes the power 2L. Its boundary factor has no L dependence. -/
theorem edge_product (m L : ℕ) (η v a b : ℂ) :
    (a * Complex.sinh v ^ (2*L)) * (b * S η v (m+1) ^ (2*L)) =
      (a*b) * (scalar m η v ^ L)^2 := by
  rw [Spin.scalar, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm L]
  ring

namespace Data
variable {d : Data M N} {x : State L} {a b r : ℂ}

theorem eigen (hr : r = d.c⁻¹ * (d.g^L)^2)
    (ha : op (transfer L d.η (d.v+d.η) d.a) x = a • x)
    (hb : op (transfer L d.η d.v d.b) x = b • x) :
    op (d.normalizedProduct L) x = (a*b/r) • x := by
  have he : op (d.normalizedProduct L) =
      (d.c * ((d.g^L)⁻¹)^2) •
        (op (transfer L d.η (d.v+d.η) d.a) * op (transfer L d.η d.v d.b)) := by
    rw [normalizedProduct]
    simp only [op, map_smul, map_mul]
  rw [he, smul_apply]
  change (d.c * ((d.g^L)⁻¹)^2) • op (transfer L d.η (d.v+d.η) d.a)
    (op (transfer L d.η d.v d.b) x) = _
  rw [hb, map_smul, ha, smul_smul, smul_smul]
  congr 1
  rw [hr, div_eq_mul_inv, mul_inv, inv_inv, inv_pow]
  ring

theorem p_eigen {d : Data M M} {q h : ℕ → ℂ}
    (hr : h 0 * h (M+1) = d.c⁻¹ * (d.g^L)^2)
    (ha : op (transfer L d.η (d.v+d.η) d.a) x = F q h 1 (M+2) • x)
    (hb : op (transfer L d.η d.v d.b) x = F q h 0 (M+1) • x) :
    op (d.normalizedProduct L) x = normalized q h (M+1) • x := by
  rw [normalized, mul_comm (F q h 0 _)]
  exact eigen hr ha hb

/-- The four eigenvalue formulas for D=M+2 are used at regular points.
The data q,h may depend on the sampled vector and on the spectral point. -/
def Regular (d : Data M (M+2)) (x : State L) (P : ℂ) : Prop :=
  ∃ q h : ℕ → ℂ, (∀ j ≤ M+3, q j ≠ 0) ∧ h 0 * h (M+2) ≠ 0 ∧
    h 0 * h (M+2) = d.c⁻¹ * (d.g^L)^2 ∧
    op (transfer L d.η (d.v+d.η) d.a) x = F q h 1 (M+2) • x ∧
    op (transfer L d.η d.v d.b) x = F q h 0 (M+3) • x ∧
    P = normalized q h (M+2)

theorem remainder_eigen {d : Data M (M+2)} {P : ℂ} (h : d.Regular x P) :
    op (d.normalizedProduct L) x = (P-1) • x := by
  obtain ⟨q,h,hq,hh,hr,ha,hb,rfl⟩ := h
  rw [ordinary (by omega) (hq 0 (by omega)) (hq 1 (by omega))
    (hq (M+2) (by omega)) (hq (M+3) le_rfl) hh]
  exact eigen hr ha hb

/-- The closure step uses continuity of the normalized operator acting on
the vector and of P, without extending a quotient term by term at its poles. -/
theorem remainder_dense {T : Type} [TopologicalSpace T]
    {e : T → Data M (M+2)} {P : T → ℂ}
    (hd : Dense {z | (e z).Regular x (P z)})
    (hc : Continuous fun z => op ((e z).normalizedProduct L) x)
    (hp : Continuous P) (z : T) :
    op ((e z).normalizedProduct L) x = (P z-1) • x := by
  have he : Set.EqOn (fun z => op ((e z).normalizedProduct L) x)
      (fun z => (P z-1) • x) {z | (e z).Regular x (P z)} :=
    fun _ hz => remainder_eigen hz
  exact he.closure hc ((hp.sub continuous_const).smul continuous_const) (hd z)

end Data
#print axioms edge_product
#print axioms Data.eigen
#print axioms Data.p_eigen
#print axioms Data.remainder_eigen
#print axioms Data.remainder_dense
end XXZ.AnnalsGibbs.Inversion.Reorder
end
