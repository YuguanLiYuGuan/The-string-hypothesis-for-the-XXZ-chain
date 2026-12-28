import AnnalsGibbs.PVIIITrace

/-! At zero field and zero inverse temperature the mean is the
normalized trace. The physical trace of each subsequent site preserves
the normalized auxiliary trace by cyclicity. -/
noncomputable section
namespace XXZ.AnnalsGibbs.BulkTrace
open Complex Matrix Finset Filter
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {M n : ℕ} {η v χ z : ℂ}
open Paper117B.Periodic
open Step61.Site.Fusion.Spin.Pass (Bits)

abbrev Local (M : ℕ) := Matrix (Spin.State M) (Spin.State M) ℂ

def part (A : Local M) (a b : Bool) : EndSpace M :=
  Matrix.of fun i j => A (i,a) (j,b)

theorem trace_parts (A : Local M) : (∑ a, (part A a a).trace) = A.trace := by
  simp only [Matrix.trace,Matrix.diag,part,Matrix.of_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem trace_spin (A : EndSpace M) : (spinLift A).trace = 2*A.trace := by
  rw [←trace_parts]
  have h (a : Bool) : part (spinLift A) a a = A := by ext; simp [part,spinLift]
  simp [h,two_mul]

theorem site_trace (η v : ℂ) (A : EndSpace M) :
    (∑ a, (site M η v a a A).trace) = scalar M η v * (2*A.trace) := by
  let L₁ := L M η (v+η)
  let L₂ := -L M η (-v-M*η)
  have hi : L₂*L₁ = scalar M η v • 1 := scalar_eq M η v
  change (∑ a, (part (L₁*spinLift A*L₂) a a).trace) = _
  rw [trace_parts,trace_mul_comm,← Matrix.mul_assoc,hi,smul_mul_assoc,Matrix.one_mul,
    trace_smul,smul_eq_mul,trace_spin]

theorem word_trace (η v : ℂ) (A : EndSpace M) (n : ℕ) :
    (∑ x : Bits n, (word M η v x x A).trace) =
      scalar M η v ^ n * (2:ℂ)^n * A.trace := by
  induction n generalizing A with
  | zero => simp [word]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,word_cons,LinearMap.comp_apply,ih]
    rw [← Finset.mul_sum,site_trace,pow_succ,pow_succ]
    ring

theorem action_trace (hg : scalar M η v ≠ 0) (A : EndSpace M) (n : ℕ) :
    (∑ x : Bits n, (Product.action M η v x x A).trace) = (2:ℂ)^n * A.trace := by
  simp only [Product.action,trace_smul,smul_eq_mul,← Finset.mul_sum,word_trace]
  rw [mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero _ hg)]

/-- The first physical site carries the insertion J. The remaining n
sites are precisely the normalized pass of ProductPass. -/
def observable (n : ℕ) (η v : ℂ) (J : Local M) : Product.Physical (n+1) :=
  Matrix.of fun x y =>
    (Product.action M η v (Fin.tail x : Bits n) (Fin.tail y) (part J (x 0) (y 0))).trace /
      (M+1:ℂ)

def mean (n : ℕ) (η v : ℂ) (J : Local M) := (observable n η v J).trace / (2:ℂ)^(n+1)

theorem mean_eq (hg : scalar M η v ≠ 0) (J : Local M) (n : ℕ) :
    mean n η v J = J.trace / (2*(M+1:ℂ)) := by
  have h (a : Bool) (x : Bits n) :
      observable n η v J (Fin.cons a x) (Fin.cons a x) =
        (Product.action M η v x x (part J a a)).trace / (M+1:ℂ) := by
    simp [observable]
  rw [mean,Matrix.trace,← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),
    Fintype.sum_prod_type]
  simp only [Matrix.diag,Fin.consEquiv_apply,h,← Finset.sum_div,action_trace hg,
    ← Finset.mul_sum,trace_parts]
  have hn : (M+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
  rw [pow_succ]
  field_simp

theorem mean_limit (hg : scalar M η v ≠ 0) (J : Local M) :
    Tendsto (fun n => mean n η v J) atTop (𝓝 (J.trace / (2*(M+1:ℂ)))) := by
  simp only [mean_eq hg]
  exact tendsto_const_nhds

#print axioms XXZ.AnnalsGibbs.BulkTrace.site_trace
#print axioms XXZ.AnnalsGibbs.BulkTrace.word_trace
#print axioms XXZ.AnnalsGibbs.BulkTrace.action_trace
#print axioms XXZ.AnnalsGibbs.BulkTrace.mean_eq
#print axioms XXZ.AnnalsGibbs.BulkTrace.mean_limit
end XXZ.AnnalsGibbs.BulkTrace
end
