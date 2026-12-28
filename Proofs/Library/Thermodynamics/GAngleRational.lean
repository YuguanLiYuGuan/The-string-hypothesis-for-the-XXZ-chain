import XXZ.PhaseFourGAnglePath

/-! Step 69 §3. A rational angle reaches a tie after finitely many subtractions. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace XXZ.Step70.Angles

namespace Pair
variable (p : Pair) {x : ℝ} {r s : ℕ}

theorem sum_le_den (hx : p.Active x) (hs : 0 < s) (he : x * s = r) : p.u + p.v ≤ s := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have ha : 1 ≤ p.a x * s := by
    have h : p.a x * s = (p.m:ℝ)*s - p.u*r := by
      unfold a
      linear_combination -(p.u:ℝ) * he
    have h' : (p.u:ℝ)*r < (p.m:ℝ)*s := sub_pos.mp (h ▸ mul_pos hx.1.1 hs')
    have hn : p.u*r + 1 ≤ p.m*s := Nat.succ_le_of_lt (by exact_mod_cast h')
    rw [h, le_sub_iff_add_le, add_comm]
    exact_mod_cast hn
  have hb : 1 ≤ p.b x * s := by
    have h : p.b x * s = (p.v:ℝ)*r - p.n*s := by
      unfold b
      linear_combination (p.v:ℝ) * he
    have h' : (p.n:ℝ)*s < (p.v:ℝ)*r := sub_pos.mp (h ▸ mul_pos hx.2.1 hs')
    have hn : p.n*s + 1 ≤ p.v*r := Nat.succ_le_of_lt (by exact_mod_cast h')
    rw [h, le_sub_iff_add_le, add_comm]
    exact_mod_cast hn
  have h : (p.u:ℝ) + p.v ≤ s := by
    calc
      _ ≤ p.u * (p.b x*s) + p.v * (p.a x*s) := by
        simpa only [mul_one] using add_le_add
          (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) p.u))
          (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) p.v))
      _ = s := by linear_combination (s:ℝ) * p.invariant x
  exact_mod_cast h

theorem tie_value (ht : p.a x = p.b x) : p.a x = 1 / ((p.u:ℝ)+p.v) := by
  have hu : 0 < (p.u:ℝ) := by exact_mod_cast p.hu
  rw [eq_div_iff (by positivity)]
  have h := p.invariant x
  rw [← ht] at h
  linear_combination h

theorem tie_den (hx : p.Active x) (hs : 0 < s) (he : x * s = r) (hr : Nat.Coprime r s)
    (ht : p.a x = p.b x) : p.u+p.v = s := by
  have h : (r:ℝ) * (p.u+p.v : ℕ) = (s:ℝ) * (p.m+p.n : ℕ) := by
    unfold a b at ht
    push_cast
    linear_combination -((p.u:ℝ) + p.v) * he - (s:ℝ) * ht
  have hn : r * (p.u+p.v) = s * (p.m+p.n) := by exact_mod_cast h
  have hd : s ∣ p.u+p.v := hr.symm.dvd_of_dvd_mul_left ⟨_, hn⟩
  exact le_antisymm (p.sum_le_den hx hs he) (Nat.le_of_dvd (by have := p.hu; omega) hd)

theorem tie_inverse (hx : p.Active x) (hs : 0 < s) (he : x * s = r) (hr : Nat.Coprime r s)
    (ht : p.a x = p.b x) : r * p.v = 1 + s * p.n := by
  have h := p.tie_value ht
  rw [ht, ← Nat.cast_add, p.tie_den hx hs he hr ht, eq_div_iff (by positivity)] at h
  unfold b at h
  have h' : (r:ℝ)*p.v = 1 + (s:ℝ)*p.n := by
    linear_combination h - (p.v:ℝ) * he
  exact_mod_cast h'

/-- All terms before the tie are smooth at x. Each later term agrees near x
with the term of the same offset measured from the final pair. -/
def Reaches (q : Pair) (x : ℝ) (N : ℕ) : Prop :=
  q.Active x ∧ q.a x = q.b x ∧
  (∀ k < N, DifferentiableAt ℝ (p.atStep k) x) ∧
  (∀ k, p.atStep (k+N) =ᶠ[𝓝 x] q.atStep k)

private theorem prepend {q z : Pair} {N : ℕ} (hx : p.Active x) (hne : p.a x ≠ p.b x)
    (hstep : ∀ k, p.atStep (k+1) =ᶠ[𝓝 x] z.atStep k)
    (hz : z.Reaches q x N) : p.Reaches q x (N+1) := by
  obtain ⟨h1,h2,h3,h4⟩ := hz
  refine ⟨h1,h2,?_,?_⟩
  · intro k hk
    cases k with
    | zero => exact p.diff_zero hx hne
    | succ k => exact (h3 k (by omega)).congr_of_eventuallyEq (hstep k)
  · intro k
    rw [← Nat.add_assoc]
    exact (hstep (k+N)).trans (h4 k)

theorem reaches (hx : p.Active x) (hs : 0 < s) (he : x * s = r)
    (k : ℕ) (hk : s < p.u+p.v+k) : ∃ q N, p.Reaches q x N := by
  induction k generalizing p with
  | zero => have h := p.sum_le_den hx hs he; omega
  | succ k ih =>
    rcases lt_trichotomy (p.a x) (p.b x) with h | h | h
    · obtain ⟨q,N,hq⟩ := ih _ (p.active_right hx h) (by
        have := p.hu
        simp only [right]
        omega)
      exact ⟨q,N+1,p.prepend hx h.ne (p.step_right h) hq⟩
    · exact ⟨p,0,hx,h,fun k hk => by omega,fun k => by rw [Nat.add_zero]⟩
    · obtain ⟨q,N,hq⟩ := ih _ (p.active_left hx h) (by
        have := p.hv
        simp only [left]
        omega)
      exact ⟨q,N+1,p.prepend hx h.ne' (p.step_left h) hq⟩

end Pair

theorem finite_path {x : ℝ} {r s : ℕ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hs : 0 < s) (he : x * s = r) :
    ∃ q N, Pair.start.Reaches q x N :=
  Pair.start.reaches (Pair.start_active hx) hs he s (by simp [Pair.start])

end XXZ.Step70.Angles
