import XXZ.PhaseThreeTangentMark
import XXZ.PhaseThreePrimitiveInterpolate

/-! Normalize coefficient differences and endpoint differences together.
The compactness step uses the same finite dimensional sphere as BetheJointStability. -/
noncomputable section
open Filter Finset Polynomial
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor
open XXZ.Step37 hiding order
open Comparison FusionPhysicalFrozenGrid FusionPhysicalFrozenRows
open FusionPhysicalFrozenShift (height)
open FusionPhysicalFrozenHoleCounts (level)

variable {n : ℕ} {p t : ℕ → Line n}

def Sheet.reindex (s : Sheet p) {φ : ℕ → ℕ} (hs : StrictMono φ) : Sheet (p ∘ φ) where
  f := s.f
  b := s.b
  germ := {
    roots := s.germ.roots ∘ φ
    representation := hs.tendsto_atTop.eventually s.germ.representation
    leading := fun i => (s.germ.leading i).comp hs.tendsto_atTop }
  small := s.small.comp hs.tendsto_atTop
  nz := s.nz

namespace RowDiff
variable {δ : ℕ → ℂ} {D : ℕ → ℂ[X]}

theorem normalize {ι : Type} [Fintype ι] (Z : ℕ → ι → ℂ)
    (hz : ∀ i, Z i ≠ 0) (ht : ∀ k, Tendsto (fun i => Z i k) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (δ : ℕ → ℂ) (V : ι → ℂ), StrictMono φ ∧ (∀ i, δ i ≠ 0) ∧
    Tendsto δ atTop (𝓝 0) ∧ V ≠ 0 ∧ ∀ k, Tendsto (fun i => Z (φ i) k / δ i) atTop (𝓝 (V k)) := by
  let A (i : ℕ) : ℂ := ‖Z i‖
  have hn (i) : A i ≠ 0 := by simp [A,hz]
  let y (i : ℕ) := (A i)⁻¹ • Z i
  have hy (i) : y i ∈ Metric.sphere 0 1 := by
    simp [y,A,norm_smul,Complex.norm_real,norm_ne_zero_iff.mpr (hz i)]
  obtain ⟨v,hv,φ,hφ,s⟩ := (isCompact_sphere (0:ι→ℂ) 1).tendsto_subseq hy
  have h0 : Tendsto Z atTop (𝓝 0) := tendsto_pi_nhds.mpr ht
  refine ⟨φ,A ∘ φ,v,hφ,fun i => hn _,?_,fun h => by simp [h] at hv,?_⟩
  · simpa [A,Function.comp_def] using ((Complex.continuous_ofReal.tendsto _).comp h0.norm).comp hφ.tendsto_atTop
  intro k
  simpa only [Function.comp_apply,y,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using
    tendsto_pi_nhds.mp s k

def a (p : Line n) (f : Fin (2*n) → ℤ) (e k : ℕ) :=
  (FcWronskian.A n p.w).coeff k * p.q^((e:ℤ)*(k:ℤ)-order f e)

def block (n : ℕ) (x : ℕ → ℂ) : ℂ[X] :=
  ∑ k ∈ range (2*n+1), C (x k) * X^k

theorem coeff_block (n : ℕ) (x : ℕ → ℂ) {k : ℕ} (hk : k ≤ 2*n) :
    (block n x).coeff k = x k := by
  simp [block,Nat.lt_succ_of_le hk]

theorem deg_block (n : ℕ) (x : ℕ → ℂ) : (block n x).natDegree ≤ 2*n := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ (mem_range.mp hi))

theorem eval_block (n : ℕ) (x : ℕ → ℂ) (z : ℂ) :
    (block n x).eval z = ∑ k ∈ range (2*n+1), x k * z^k := by
  simp [block,eval_finsetSum]

theorem shifted (p : Line n) (f : Fin (2*n) → ℤ) (e : ℕ) (z : ℂ) :
    (block n (a p f e)).eval z = atShift p f e z := by
  rw [eval_block,atShift,Line.baxter,eval_eq_sum_range'
    (show (FcWronskian.A n p.w).natDegree < 2*n+1 by rw [(FcWronskian.A_leading _ _).2.1]; omega),
    sum_div]
  apply sum_congr rfl
  intro k _
  rw [a,zpow_sub₀ p.q_ne,zpow_mul,zpow_natCast,mul_pow]
  ring

theorem a_limit (s : Sheet p) (r k : ℕ) (hk : k ≤ 2*n) {t : ℕ → Line n}
    (ht : ∀ z : ℂ, Tendsto (fun i => atShift (t i) s.f r z) atTop (𝓝 (layer s.f s.b r z))) :
    Tendsto (fun i => a (t i) s.f r k) atTop
      (𝓝 ((X^(above s.f r)*level s.f s.b r).coeff k)) := by
  have h := Fused.interp_limit (P:=fun i => block n (a (t i) s.f r))
    (Q:=X^(above s.f r)*level s.f s.b r) Set.infinite_univ
    (Eventually.of_forall fun _ => deg_block _ _)
    (fun z _ => by simpa only [shifted,eval_mul,eval_pow,eval_X,layer_eval s.data] using ht z) k
  simpa only [coeff_block n _ hk] using h

end RowDiff
end XXZ.Step61.Fixed.Anchor

