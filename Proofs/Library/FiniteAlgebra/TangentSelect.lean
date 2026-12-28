import XXZ.PhaseThreeTangentCoordinate
import XXZ.PhaseThreeTangentTips

/-! A nonzero normalized difference exists if two distinct Baxter polynomials
have the same occupation data and the same signs. -/
noncomputable section
open Filter Finset Polynomial
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor
open XXZ.Step37 hiding order
open Comparison FusionPhysicalFrozenGrid FusionPhysicalFrozenRows
open FusionPhysicalFrozenShift (height)
open FusionPhysicalFrozenHoleCounts (level)

variable {n : ℕ} {p t : ℕ → Line n}

namespace RowDiff
variable {δ : ℕ → ℂ} {D : ℕ → ℂ[X]}

structure Secant (s : Sheet p) (t : ℕ → Line n) (δ : ℕ → ℂ) (D : ℕ → ℂ[X]) : Prop
    extends Marked p t s.f s.b δ D where
  coeff : ∀ e k, Tendsto (aDiff s.f p t δ e k) atTop (𝓝 ((D e).coeff k))
  bound : ∀ e, (D e).natDegree ≤ 2*n
  nonzero : (∀ e, D e = 0) →
    (∀ j, Even j → Tendsto (Fused.tipDiff s.f p t δ j) atTop (𝓝 0)) → False

theorem all_from_coeff (s : Sheet p) (e : ℕ) (x : ℕ → ℂ)
    (hc : ∀ k, k ≤ 2*n → Tendsto (aDiff s.f p t δ e k) atTop (𝓝 (x k))) (z : ℂ) :
    Tendsto (fun i => (atShift (p i) s.f e z - atShift (t i) s.f e z)/δ i)
      atTop (𝓝 ((block n x).eval z)) := by
  have hh := tendsto_finsetSum (range (2*n+1)) (fun k hk =>
    (hc k (Nat.le_of_lt_succ (mem_range.mp hk))).mul_const (z^k))
  rw [eval_block]
  apply hh.congr'
  filter_upwards with i
  rw [←shifted,←shifted,eval_block,eval_block,←sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro k _
  rw [aDiff,div_mul_eq_mul_div,sub_mul]

theorem build (s : Sheet p) (same : ∀ i, (p i).q=(t i).q)
    (h : Endpoints p t s.f s.b) (nz : ∀ i, δ i ≠ 0) (hz : Tendsto δ atTop (𝓝 0))
    {v : Axis n → ℂ} (hn : v ≠ 0)
    (hv : ∀ k, Tendsto (fun i => vector s.f (p i) (t i) k / δ i) atTop (𝓝 (v k))) :
    Secant s t δ (fun e => block n (d v e)) := by
  have hc := coord_limit s same v hv
  have hall := fun e => all_from_coeff s e _ (hc e)
  refine { same := same, small := s.small, scale_ne := Eventually.of_forall nz, scale_zero := hz
           base := fun e => Eventually.of_forall (s.atShift_limit e)
           diff := fun e => Eventually.of_forall (hall e)
           toEndpoints := h, allDiff := hall, tips := ?_, coeff := ?_
           bound := fun _ => deg_block _ _, nonzero := ?_ }
  · intro j hj
    by_cases hle : j ≤ 2*n
    · obtain ⟨k,hk⟩ := hj
      rw [show j = 2*k by omega]
      exact ⟨_,hv (.inr ⟨k,by omega⟩)⟩
    have ht := hall (j+1) (-1)
    have he := ShapeData.done s.data (s.total.trans_le (le_of_not_ge hle))
    simp only [above_empty he] at ht
    exact ⟨_,ht⟩
  · intro e k
    by_cases hk : k ≤ 2*n
    · rw [coeff_block _ _ hk]; exact hc e k hk
    have z (x : Line n) : a x s.f e k = 0 := by
      rw [a,coeff_eq_zero_of_natDegree_lt (by rw [(FcWronskian.A_leading _ _).2.1];omega),zero_mul]
    unfold aDiff
    simp only [z,sub_zero,zero_div,coeff_eq_zero_of_natDegree_lt
      ((deg_block _ _).trans_lt (not_le.mp hk))]
    exact tendsto_const_nhds
  · intro hD hb
    apply hn
    ext k
    rcases k with ⟨e,k⟩|j
    · have h₁ := congrArg (fun P : ℂ[X] => P.coeff k) (hD e)
      simp only [coeff_block _ _ (Nat.le_of_lt_succ k.isLt), d,
        dite_eq_left (Nat.le_of_lt_succ e.isLt),dite_eq_left (Nat.le_of_lt_succ k.isLt),coeff_zero] at h₁
      exact h₁
    exact tendsto_nhds_unique (hv (.inr j)) (hb _ (even_two_mul _))

theorem select (s : Sheet p) (s' : Sheet t) (ho : s.O = s'.O)
    (same : ∀ i, (p i).q=(t i).q) (h : Endpoints p t s.f s.b)
    (hd : ∀ i, FcWronskian.A n (p i).w ≠ FcWronskian.A n (t i).w) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (δ : ℕ → ℂ) (D : ℕ → ℂ[X]),
      Secant (s.reindex hφ) (t ∘ φ) δ D := by
  obtain ⟨φ,δ,v,hφ,nz,hz,hn,hv⟩ := normalize (fun i => vector s.f (p i) (t i))
    (fun i => vector_ne _ _ _ (same i) (hd i)) (vector_zero s s' ho h)
  refine ⟨φ,hφ,δ,_,build (s.reindex hφ) (fun i => same (φ i)) ?_ nz hz hn hv⟩
  refine ⟨hφ.tendsto_atTop.eventually h.zero,?_⟩
  intro j hj
  obtain ⟨c,c₁,c₂,hh⟩ := h.ends j hj
  exact ⟨c,c₁.comp hφ.tendsto_atTop,c₂.comp hφ.tendsto_atTop,hh⟩

end RowDiff
end XXZ.Step61.Fixed.Anchor

