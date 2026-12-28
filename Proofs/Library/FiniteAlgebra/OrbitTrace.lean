import XXZ.PhaseThreeOrbitNodal
import XXZ.PhaseThreeUniqueBaxter

/-! The first identity in Step 60 finitebranch (7), and (2)
specialized to two solutions of the same Baxter equation. -/
noncomputable section
open Polynomial Complex Finset
open scoped Real
namespace XXZ.Step60.Fusion
open Step37 FcWronskian
variable {m d : ℕ} {η v : ℂ}

theorem sinh_period (z : ℂ) (i : ℕ) :
    sinh (z + 2*((i:ℂ)*π*I)) = sinh z := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show z+2*(((i+1:ℕ):ℂ)*π*I)=z+2*((i:ℂ)*π*I)+π*I+π*I by push_cast;ring,
      sinh_add_pi_mul_I,sinh_add_pi_mul_I,neg_neg,ih]

theorem orbit_trace_diff (hp : (m:ℂ)*η=(d:ℂ)*π*I)
    (f : ℂ → ℂ) :
    ∑ j ∈ range m, (f (s (v+(j:ℂ)*η+η/2))-f (s (v+(j:ℂ)*η-η/2))) /
      ((s (v+(j:ℂ)*η+η/2)-s (v+(j:ℂ)*η-η/2)) *
        (derivative (orbitZ m)).eval (s (v+(j:ℂ)*η))) = 0 := by
  let t (j : ℕ) := f (s (v+(j:ℂ)*η-η/2))
  let a := sinh η * m * ((4:ℂ)/4^m * sinh ((m:ℂ)*(2*v)))
  have he (j : ℕ) :
      (s (v+(j:ℂ)*η+η/2)-s (v+(j:ℂ)*η-η/2)) *
        (derivative (orbitZ m)).eval (s (v+(j:ℂ)*η)) = a := by
    rw [two_shifts,← sinh_two_mul,orbit_derivative,eval_mul,eval_C]
    have hh := orbitB_eval m (v+(j:ℂ)*η)
    rw [show (m:ℂ)*(2*(v+(j:ℂ)*η))=m*(2*v)+2*(((j*d:ℕ):ℂ)*π*I) by
          rw [Nat.cast_mul,mul_assoc (j:ℂ),mul_assoc (j:ℂ),← hp]; ring,sinh_period] at hh
    unfold a
    linear_combination sinh η * m * hh
  have ht (j : ℕ) : f (s (v+(j:ℂ)*η+η/2))=t (j+1) := by
    unfold t
    rw [show v+((j+1:ℕ):ℂ)*η-η/2=v+(j:ℂ)*η+η/2 by push_cast;ring]
  have h0 : t m = t 0 := by
    have h := period (s:=m) η (v-η) ⟨d,hp⟩ 0
    rw [zero_add,show v-η+(m:ℂ)*η+η/2=v+(m:ℂ)*η-η/2 by ring,
      show v-η+((0:ℕ):ℂ)*η+η/2=v+((0:ℕ):ℂ)*η-η/2 by ring] at h
    exact congrArg f h
  simp_rw [he,ht]
  change ∑ j ∈ range m, (t (j+1) - t j) / a = _
  rw [← sum_div,sum_range_sub,h0,sub_self,zero_div]

theorem solves.ratio {n : ℕ} {τ : ℂ → ℂ} {q r : ℂ[X]}
    (hq : solves n η τ q) (hr : solves n η τ r) (hr' : r ≠ 0)
    (hd : q.natDegree+r.natDegree < 2*n) (hm : 2 ≤ m)
    (hη : η.re = 0) (hp : (m:ℂ)*η=(d:ℂ)*π*I)
    (ho : ∀ k : ℕ, 0 < k → k < m → sinh ((k:ℂ)*η) ≠ 0) :
    ∃ A B : ℂ[X], B ≠ 0 ∧ q * B.comp (orbitZ m) = r * A.comp (orbitZ m) := by
  have hn : sinh η ≠ 0 := by simpa using ho 1 (by decide) (by omega)
  exact (solves.equal_shifts hn hq hr hd).ratio hr' (by omega) hη hp ho

end XXZ.Step60.Fusion

