import XXZ.PhaseThreeTangentScale

/-! The unit sphere uses all layers up to 2n and the even endpoint values.
Higher layers have zero limiting secant. -/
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

abbrev Axis (n : ℕ) := (Fin (2*n+1) × Fin (2*n+1)) ⊕ Fin (n+1)

def vector (f : Fin (2*n) → ℤ) (p t : Line n) : Axis n → ℂ
  | .inl (e,k) => a p f e k - a t f e k
  | .inr j => Fused.tip f p (2*j.val) - Fused.tip f t (2*j.val)

theorem vector_ne (f : Fin (2*n) → ℤ) (p t : Line n) (same : p.q = t.q)
    (hd : FcWronskian.A n p.w ≠ FcWronskian.A n t.w) : vector f p t ≠ 0 := by
  intro h
  apply hd
  ext k
  by_cases hk : k < 2*n+1
  · have ha := congrFun h (.inl (0,⟨k,hk⟩))
    change a p f 0 k - a t f 0 k = 0 at ha
    rw [a,a,same] at ha
    exact mul_right_cancel₀ (zpow_ne_zero _ t.q_ne) (sub_eq_zero.mp ha)
  rw [coeff_eq_zero_of_natDegree_lt (by rw [(FcWronskian.A_leading _ _).2.1]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [(FcWronskian.A_leading _ _).2.1]; omega)]

theorem vector_zero (s : Sheet p) (s' : Sheet t) (ho : s.O = s'.O)
    (h : Endpoints p t s.f s.b) (k : Axis n) :
    Tendsto (fun i => vector s.f (p i) (t i) k) atTop (𝓝 0) := by
  rcases k with ⟨e,k⟩|j
  · have hh := Nat.le_of_lt_succ k.isLt
    simpa only [vector,sub_self] using (a_limit s e k hh (s.atShift_limit e)).sub
      (a_limit s e k hh (s.second_limit s' ho e))
  obtain ⟨_,h₁,h₂,_⟩ := h.ends (2*j.val) (even_two_mul _)
  simpa only [vector,sub_self] using h₁.sub h₂

def d (v : Axis n → ℂ) (e k : ℕ) : ℂ :=
  if he : e ≤ 2*n then
    if hk : k ≤ 2*n then v (.inl (⟨e,Nat.lt_succ_of_le he⟩,⟨k,Nat.lt_succ_of_le hk⟩))
    else 0
  else 0

def aDiff (f : Fin (2*n) → ℤ) (p t : ℕ → Line n) (δ : ℕ → ℂ) (e k i : ℕ) :=
  (a (p i) f e k - a (t i) f e k)/δ i

theorem a_step (s : Sheet p) (same : ∀ i, (p i).q=(t i).q) (δ : ℕ → ℂ) (e k i : ℕ) :
    aDiff s.f p t δ (e+1) k i = (p i).q^((k:ℤ)-above s.f e) * aDiff s.f p t δ e k i := by
  have pow (x : Line n) : a x s.f (e+1) k = x.q^((k:ℤ)-above s.f e) * a x s.f e k := by
    rw [a,a,order_succ,Nat.cast_add,Nat.cast_one,
      show ((e:ℤ)+1)*k-(order s.f e+above s.f e) =
        ((k:ℤ)-above s.f e)+((e:ℤ)*k-order s.f e) by ring,zpow_add₀ x.q_ne]
    ring
  rw [aDiff,aDiff,pow,pow,same,←mul_sub,mul_div_assoc]

theorem a_tail (s : Sheet p) (same : ∀ i, (p i).q=(t i).q) (δ : ℕ → ℂ)
    (e k i : ℕ) (he : 2*n ≤ e) :
    aDiff s.f p t δ e k i = (p i).q^(((e:ℤ)-↑(2*n:ℕ))*k) * aDiff s.f p t δ (2*n) k i := by
  have pow (x : Line n) : a x s.f e k = x.q^(((e:ℤ)-↑(2*n:ℕ))*k) * a x s.f (2*n) k := by
    rw [a,a,s.order_zero he,s.order_zero le_rfl,sub_zero,sub_zero,
      show (e:ℤ)*k = ((e:ℤ)-↑(2*n:ℕ))*k+↑(2*n:ℕ)*k by ring,zpow_add₀ x.q_ne]
    ring
  rw [aDiff,aDiff,pow,pow,same,←mul_sub,mul_div_assoc]

theorem coord_limit (s : Sheet p) (same : ∀ i, (p i).q=(t i).q) (v : Axis n → ℂ)
    (hv : ∀ k, Tendsto (fun i => vector s.f (p i) (t i) k / δ i) atTop (𝓝 (v k)))
    (e k : ℕ) (hk : k ≤ 2*n) :
    Tendsto (aDiff s.f p t δ e k) atTop (𝓝 (d v e k)) := by
  by_cases he : e ≤ 2*n
  · rw [d,dite_eq_left he,dite_eq_left hk]
    exact hv (.inl (⟨e,by omega⟩,⟨k,by omega⟩))
  rw [d,dite_eq_right he]
  by_cases h : k=0
  · subst k
    unfold aDiff
    simp only [a,fun w => (FcWronskian.A_leading n w).2.2,same,sub_self,zero_div]
    exact tendsto_const_nhds
  have hh : Tendsto (aDiff s.f p t δ (2*n) k) atTop (𝓝 (v (.inl
      (⟨2*n,by omega⟩,⟨k,by omega⟩)))) := hv (.inl (⟨2*n,by omega⟩,⟨k,by omega⟩))
  have q := positive_pow s.small (show 0 < ((e:ℤ)-↑(2*n:ℕ))*k from mul_pos (by omega) (by omega))
  rw [show aDiff s.f p t δ e k = _ from funext fun i => a_tail s same δ e k i (by omega)]
  simpa only [zero_mul] using q.mul hh

end RowDiff
end XXZ.Step61.Fixed.Anchor

