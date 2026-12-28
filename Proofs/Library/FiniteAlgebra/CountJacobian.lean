import XXZ.PhaseThreeCountFibre
import Mathlib.Analysis.Meromorphic.Order

/-! Step 61 §6. A local factorization of the Jacobian is required
on every half-filled branch. The power in this factorization comes
from the number h of coordinates in (13) and the n variables in T. -/

open Finset Filter
open scoped Topology
namespace XXZ.PhaseThreeCount

variable {n s k : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- With m = n − ks and h = 2n − m − 2k, this is n − h. -/
theorem coordinate_exponent (hs : 2 ≤ s) (hk : k ≤ n / s) :
    (n : ℤ) - ((2*n - (n-k*s) - 2*k : ℕ) : ℤ) = -((s : ℤ)-2)*k := by
  have hkn := (Nat.le_div_iff_mul_le (by omega : 0 < s)).mp hk
  have hks := Nat.mul_le_mul_left k hs
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hkn]
  push_cast
  ring

/-- A unit times a power of a simple local parameter has that order,
even if the factorization only holds on a punctured neighbourhood. -/
theorem order_local {x : 𝕜} {δ J u : 𝕜 → 𝕜} (e : ℤ)
    (hδ : meromorphicOrderAt δ x = 1) (hu : AnalyticAt 𝕜 u x) (hu0 : u x ≠ 0)
    (he : J =ᶠ[𝓝[≠] x] δ ^ e * u) :
    MeromorphicAt J x ∧ meromorphicOrderAt J x = e := by
  have hd : MeromorphicAt δ x :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hδ]; exact one_ne_zero)
  have h0 : meromorphicOrderAt u x = 0 := by
    rw [← WithTop.coe_zero, meromorphicOrderAt_eq_int_iff hu.meromorphicAt]
    exact ⟨u, hu, hu0, by simp⟩
  refine ⟨((hd.zpow e).mul hu.meromorphicAt).congr he.symm, ?_⟩
  rw [meromorphicOrderAt_congr he, meromorphicOrderAt_mul (hd.zpow e) hu.meromorphicAt,
    meromorphicOrderAt_zpow hd, hδ, h0, add_zero, mul_one]

/-- Equation (4) at the point x, for any branch data and local parameter
satisfying the hypotheses of §6. There is no specialization in the site
variables in this statement. -/
theorem Fibres.jacobian_order (D : Fibres n s) (hs : 2 ≤ s)
    {x : 𝕜} {δ : 𝕜 → 𝕜} (hδ : meromorphicOrderAt δ x = 1)
    (J : D.branch 0 → 𝕜 → 𝕜)
    (hf : ∀ b, ∃ u : 𝕜 → 𝕜, AnalyticAt 𝕜 u x ∧ u x ≠ 0 ∧
      J b =ᶠ[𝓝[≠] x] δ ^ ((n : ℤ) -
        ((2*n - (n - D.level b * s) - 2 * D.level b : ℕ) : ℤ)) * u) :
    meromorphicOrderAt (fun z => ∏ b, J b z) x =
      ((-2 * ((s : ℤ)-2) * ∑ r ∈ range (n / s + 1),
        (r : ℤ) * ((2*n).choose (n-r*s) : ℤ) : ℤ) : WithTop ℤ) := by
  have h (b : D.branch 0) : MeromorphicAt (J b) x ∧
      meromorphicOrderAt (J b) x = ((-((s : ℤ)-2) * D.level b : ℤ) : WithTop ℤ) := by
    obtain ⟨u, hu, hu0, he⟩ := hf b
    have hk : D.level b ≤ n / s :=
      Nat.le_of_lt_succ ((D.index 0 (Nat.zero_le _)).symm b).1.isLt
    rw [coordinate_exponent hs hk] at he
    exact order_local _ hδ hu hu0 he
  rw [meromorphicOrderAt_fun_prod (fun b _ => (h b).1), ← D.sum_order]
  exact (sum_congr rfl fun b _ => (h b).2).trans
    (map_sum (WithTop.addHom : ℤ →+ WithTop ℤ) (fun b => -((s : ℤ)-2)*D.level b) univ).symm

end XXZ.PhaseThreeCount
