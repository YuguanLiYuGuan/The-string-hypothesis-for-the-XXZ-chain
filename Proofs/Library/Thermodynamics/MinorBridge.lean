import XXZ.PhaseFourMinorCostKernel
import XXZ.PhaseFourMinorCost

/-! Low rank expansion at the sampling points implies the finite bounds
used to compare the full determinant with the two Gram volumes. -/
noncomputable section
open Real Matrix
namespace XXZ.Step70.Volume
variable {m N : Type} [Fintype m] [DecidableEq m] [Fintype N] [DecidableEq N]
    {J I : Matrix N N ℂ} {U T : Matrix N m ℂ} {V H : Matrix m N ℂ}
    {S G F : Matrix m m ℂ} {n b : ℕ} {w : m → ℝ} {B C P q K : ℝ} {r : ℕ}

structure Coordinates (n b : ℕ) (C B : ℝ) (w : m → ℝ) (J : Matrix N N ℂ)
    (U : Matrix N m ℂ) (V : Matrix m N ℂ) : Prop where
  dim : Fintype.card N = 2*n
  size : Fintype.card m+2*b = Fintype.card N
  weights : ∀ i, 0 ≤ w i
  global_bound : Entry J (price C n * price C n)
  local_bound : Entry (V*J*U) (poly B n * poly B n)
  target : ∀ i a, ‖V i a‖ ≤ poly B n*price C n*exp (C*n*w i)
  source : ∀ a i, ‖U a i‖ ≤ poly B n*price C n*exp (C*n*w i)
  inverses : ∃ (I : Matrix N N ℂ) (H : Matrix m N ℂ) (T : Matrix N m ℂ),
    J*I=1 ∧ H*U=1 ∧ V*T=1 ∧
    Entry I (price C n * price C n) ∧ Entry H (scale B n) ∧ Entry T (scale B n)

theorem Coordinates.toConditions (h : Coordinates n b C B w J U V)
    (h₀ : F*S=1) (hp : Entry F (poly P n))
    (he : Entry (S+G-(V*J*U)) (1/(16*(n:ℝ)^2*poly P n)))
    (hs : ∀ k, Series.Decomp G (r*k) 1 q (K*(1/2)^k))
    (hn : 0 < (n:ℝ)) (ha : 0 ≤ P) (hC : 1 ≤ B) (h₁ : 1 ≤ log n)
    (hlog : (r:ℝ)*((P+3) / log 2 + 1) ≤ log n)
    (hk : 16*K ≤ n) (hK : 0 ≤ K) (hq : q ≤ poly B n)
    (hl : 2*poly P n ≤ poly B n)
    (hsize : B*(log n)^2 ≤ (Fintype.card m:ℝ)) : Conditions n b C B w J U V := by
  have hd := h.size.trans h.dim
  have hm : (Fintype.card m:ℝ) ≤ 2*n := by exact_mod_cast (show Fintype.card m ≤ 2*n by omega)
  obtain ⟨s,W,Z,R,hr,hR,hW,hZ,hF⟩ := truncate hn (exp_pos (P*log n)) le_rfl ha hm
    h₀ hp he le_rfl hC h₁ hlog hk hK hs
  obtain ⟨I,H,T,hI,hH,hT,hI',hH',hT'⟩ := h.inverses
  have hh : 1 ≤ poly B n := by
    unfold poly; rw [one_le_exp_iff];exact mul_nonneg (by linarith) (by linarith)
  exact ⟨h.dim,h.size,h.weights,h.global_bound,h.local_bound,h.target,h.source,
    I,H,T,s,W,Z,R,by exact_mod_cast hr.trans hsize,hr,hI,hH,hT,hR,hI',hH',hT',
    fun i j => (hW i j).trans hh, fun i j => (hZ i j).trans hq,
    fun i j => (hF i j).trans hl⟩

end XXZ.Step70.Volume
end
