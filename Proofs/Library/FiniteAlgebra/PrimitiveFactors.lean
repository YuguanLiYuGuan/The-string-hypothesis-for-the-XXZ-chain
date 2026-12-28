import XXZ.PhaseThreePrimitiveExtract

/-! The clearing factors used in Step 26 §3. In polynomial form a
negative spectral power is represented by Y ± q^a, so at q = 0 the
product tends to exactly the power of Y recorded by offset. -/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused
variable {n : ℕ}

def Factor.poly (d : Factor) (p : Line n) : ℂ[X] :=
  let a := C (p.q^(d.k+1))
  if d.inverse then
    if d.negative then X - a else X + a
  else
    if d.negative then 1 - a * X else 1 + a * X

def clearPoly (p : Line n) (D : List Factor) : ℂ[X] :=
  (D.map (fun d => d.poly p)).prod

theorem Factor.coe_poly (d : Factor) (p : Line n) :
    (d.poly p : PowerSeries ℂ) = d.series p := by
  unfold poly series
  dsimp only
  split_ifs <;> simp

theorem Factor.degree (d : Factor) (p : Line n) : (d.poly p).natDegree ≤ 1 := by
  have h := (natDegree_C_mul_le (p.q^(d.k+1)) X).trans_eq natDegree_X
  unfold poly
  dsimp only
  split_ifs
  · exact (natDegree_sub_le ..).trans (max_le (by simp) (by simp))
  · exact (natDegree_add_le ..).trans (max_le (by simp) (by simp))
  · exact (natDegree_sub_le ..).trans (max_le (by simp) h)
  · exact (natDegree_add_le ..).trans (max_le (by simp) h)

theorem clearPoly_append (p : Line n) (D E : List Factor) :
    clearPoly p (D++E) = clearPoly p D * clearPoly p E := by simp [clearPoly]

theorem clearPoly_series (p : Line n) (D : List Factor) :
    (clearPoly p D : PowerSeries ℂ) = clearing p D := by
  induction D with
  | nil => simp [clearPoly,clearing]
  | cons d D ih =>
    change ((d.poly p * clearPoly p D : ℂ[X]) : PowerSeries ℂ) = d.series p * clearing p D
    rw [coe_mul,Factor.coe_poly,ih]

theorem clearPoly_degree (p : Line n) (D : List Factor) : (clearPoly p D).natDegree ≤ D.length := by
  induction D with
  | nil => simp [clearPoly]
  | cons d D ih =>
    change (d.poly p * clearPoly p D).natDegree ≤ D.length + 1
    rw [add_comm D.length]
    exact natDegree_mul_le.trans (Nat.add_le_add (d.degree p) ih)

theorem clearPoly_limit {p : ℕ → Line n} (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (D : List Factor) (z : ℂ) :
    Tendsto (fun i => (clearPoly (p i) D).eval z) atTop (𝓝 (z^(offset D))) := by
  induction D with
  | nil => simp [clearPoly,offset]
  | cons d D ih =>
    have h := hq.pow (d.k+1)
    rw [zero_pow (Nat.succ_ne_zero d.k)] at h
    have hh : Tendsto (fun i => (d.poly (p i)).eval z) atTop (𝓝 (if d.inverse then z else 1)) := by
      unfold Factor.poly
      dsimp only
      split_ifs
      · simpa using (tendsto_const_nhds (x := z)).sub h
      · simpa using (tendsto_const_nhds (x := z)).add h
      · simpa using (tendsto_const_nhds (x := (1:ℂ))).sub (h.mul_const z)
      · simpa using (tendsto_const_nhds (x := (1:ℂ))).add (h.mul_const z)
    have he : z^offset (d::D) = (if d.inverse then z else 1) * z^offset D := by
      cases hd : d.inverse <;> simp [offset,hd,pow_succ,mul_comm]
    rw [he]
    change Tendsto (fun i => (d.poly (p i)*clearPoly (p i) D).eval z) _ _
    simp only [eval_mul]
    exact hh.mul ih

end XXZ.Step61.Fixed.Comparison.Fused
