import XXZ.PhaseFourGAngleNodeConcat

/-! Step 69, step69_sum_alt.md (7). Identification of the concatenated
functions with D and E of the recursion in ScatteringPair. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles.StringAngles

theorem scatteringD_cosh {A B Y D E σ : ℝ} (hσ : σ^2 = 1)
    (hU : D*sinh B+E*sinh A = 2*Y*cosh (A-B)) :
    scatteringD A B Y D E σ =
      cosh B * D + cosh A * E - 2*Y*sinh (A-B) := by
  have he (x : ℝ) : exp (-σ*x) = cosh x - σ*sinh x := by
    rcases sq_eq_one_iff.mp hσ with h|h
    · rw [h,neg_mul,one_mul,one_mul,cosh_sub_sinh]
    · rw [h,neg_neg,one_mul,neg_mul,one_mul,sub_neg_eq_add,cosh_add_sinh]
  rw [scatteringD,he,he,he]
  linear_combination -σ*hU - 2*Y*sinh (A-B)*hσ

variable {α φ ψ A B z : ℝ} {s p u v : ℕ} {q : ScatteringPair}

theorem nodeSum_scattering (h : q.Valid s z)
    (hu : q.u = u) (hv : q.v = v) (hA : (q.A:ℝ) = s*A) (hB : (q.B:ℝ) = s*B)
    (hi : Interior α u φ A B) (hj : Interior α v ψ B A)
    (h1 : A ∈ Ioo (0:ℝ) 1) (h2 : B ∈ Ioo (0:ℝ) 1) (h3 : A+B ≤ 1) (h4 : B < A)
    (hφ : φ+u*(π*α) = π-q.σ*π*A) (hψ : ψ+v*(π*α) = π+q.σ*π*B)
    {m n : ℤ} (hm : φ = π*m) (hn : ψ = π*n)
    (hD : q.D = nodeSum α u φ (s/π*z)) (hE : q.E = nodeSum α v ψ (s/π*z)) :
    (q.next s z).D = nodeSum α (u+v) (φ+ψ-π) (s/π*z) := by
  ext x
  have hσ := sq_eq_one_iff.mp h.sign
  have hu' : 0 < v := hv ▸ h.hv
  have hL : q.σ*π*A*(s/π*z)-u*x = q.σ*q.left z x := by
    rw [ScatteringPair.left,hu,hA]
    rw [show q.σ*π*A*(s/π*z) = q.σ*(s*A)*z by field_simp]
    linear_combination (u:ℝ)*x*h.sign
  have hR : q.σ*π*B*(s/π*z)+v*x = q.σ*q.right z x := by
    rw [ScatteringPair.right,hv,hB]
    rw [show q.σ*π*B*(s/π*z) = q.σ*(s*B)*z by field_simp]
    linear_combination -(v:ℝ)*x*h.sign
  have hC : π*(A-B)*(s/π*z) - q.σ*(u+v)*x = q.left z x - q.right z x := by
    rw [ScatteringPair.left,ScatteringPair.right,hu,hv,hA,hB]
    field_simp
    ring
  have he (w : ℝ) : cosh (q.σ*w) = cosh w := by
    rcases hσ with he|he <;> simp [he]
  rw [nodeSum_concat hi hj hu' hσ h1 h2 h3 h4 hφ hψ hm hn,← hD,← hE,
    hL,hR,hC,he,he,show π*(s/π*z) = s*z by field_simp]
  exact scatteringD_cosh h.sign (h.relation x)

structure Matches (α : ℝ) (s : ℕ) (z : ℝ) (w : Pair) (q : ScatteringPair) : Prop where
  active : w.Active α
  support : PairInterior α w
  valid : q.Valid s z
  sign : q.σ = 1
  sizeU : q.u = w.u
  sizeV : q.v = w.v
  remA : (q.A:ℝ) = s*w.a α
  remB : (q.B:ℝ) = s*w.b α
  rowD : q.D = nodeSum α w.u (π*(1-w.m)) (s/π*z)
  rowE : q.E = nodeSum α w.v (π*(1-w.n)) (s/π*z)

theorem initial_nodeSum (α φ a : ℝ) {m : ℤ} (hm : φ = π*m)
    (hp : |principal (φ+π*α)| < π) (x : ℝ) :
    nodeSum α 1 φ a x = 2*cosh (principal (φ+π*α)*a+x) := by
  have he : node α 1 φ 1 = φ+π*α := by rw [node]; push_cast; ring
  have ht := nodeValue_flip hm (le_refl 1) (α:=α) (by rw [he]; exact hp) a x
  have hu : nodeValue α 1 φ a x 1 = principal (φ+π*α)*a+x := by
    rw [nodeValue,he]; push_cast; ring
  rw [nodeSum,edgeSum,Finset.sum_range_one]
  rw [show nodeValue α 1 φ a x 0 = -nodeValue α 1 φ a x 1 from ht,cosh_neg,zero_add,hu,
    two_mul]

theorem matches_start (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (z : ℝ) :
    Matches ((p:ℝ)/s) s z Pair.start (ScatteringPair.start s z p) := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (hp.trans hs)
  let t : ℝ := (p:ℝ)/s
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨by unfold t; positivity,
    (div_lt_one hs').mpr (by exact_mod_cast hs)⟩
  have h1 : 0 < π*t := mul_pos pi_pos ht.1
  have h2 := mul_lt_of_lt_one_right pi_pos ht.2
  refine ⟨Pair.start_active ht,stateInterior ht 0,ScatteringPair.start_valid hp hs hr z,
    rfl,rfl,rfl,?_,?_,?_,?_⟩
  · simp only [Pair.a,Pair.start,ScatteringPair.start,Nat.cast_sub hs.le,Nat.cast_one]
    field_simp
  · simp only [Pair.b,Pair.start,ScatteringPair.start,Nat.cast_zero,Nat.cast_one,sub_zero]
    field_simp
  · ext x
    have hv : principal (0+π*t) = π*t := by
      rw [zero_add,principal_eq (by rw [abs_of_pos h1]; exact h2)]
    simp only [Pair.start,ScatteringPair.start,Nat.cast_one,sub_self,mul_zero]
    rw [initial_nodeSum _ _ _ (m:=0) (by simp)
      (by change |principal (0+π*t)| < π; rw [hv,abs_of_pos h1]; exact h2)]
    change 2*cosh (p*z+x) = 2*cosh (principal (0+π*t)*(s/π*z)+x)
    rw [hv,show π*t*(s/π*z) = p*z by unfold t; field_simp]
  · ext x
    have hv : principal (π+π*t) = -(π*(1-t)) := by
      have he := endpoint_principal (σ:= -1) (Or.inr rfl) ht
      simpa using he
    have hp' : 0 < π*(1-t) := mul_pos pi_pos (sub_pos.mpr ht.2)
    simp only [Pair.start,ScatteringPair.start,Nat.cast_zero,sub_zero,mul_one]
    rw [initial_nodeSum _ _ _ (m:=1) (by simp)
      (by change |principal (π+π*t)| < π; rw [hv,abs_neg,abs_of_pos hp']; linarith)]
    change 2*cosh (((s-p:ℕ):ℝ)*z-x) = 2*cosh (principal (π+π*t)*(s/π*z)+x)
    rw [hv,Nat.cast_sub hs.le,
      show -(π*(1-t))*(s/π*z)+x = -(((s:ℝ)-p)*z-x) by unfold t; field_simp; ring,cosh_neg]

namespace Matches

variable {w : Pair}

theorem spos (m : Matches α s z w q) : 0 < (s:ℝ) := by
  have h : 0 < (q.A:ℝ) := Nat.cast_pos.mpr m.valid.ha
  rw [m.remA] at h
  exact pos_of_mul_pos_left h m.active.1.1.le

theorem order (m : Matches α s z w q) :
    q.B < q.A ↔ w.b α < w.a α := by
  rw [← Nat.cast_lt (α:=ℝ),m.remA,m.remB,mul_lt_mul_iff_right₀ m.spos]

theorem order' (m : Matches α s z w q) :
    q.A < q.B ↔ w.a α < w.b α := by
  rw [← Nat.cast_lt (α:=ℝ),m.remA,m.remB,mul_lt_mul_iff_right₀ m.spos]

theorem left (m : Matches α s z w q) (hlt : q.B < q.A) :
    Matches α s z w.left (q.next s z) := by
  have h := m.order.mp hlt
  have hs := m.support.advance m.active
  rw [Pair.advance,ite_eq_left h] at hs
  refine ⟨w.active_left m.active h,hs,m.valid.next hlt,m.sign,?_,m.sizeV,?_,m.remB,?_,m.rowE⟩
  · exact congrArg₂ (·+·) m.sizeU m.sizeV
  · simp only [ScatteringPair.next,Nat.cast_sub hlt.le,m.remA,m.remB,Pair.a_left,mul_sub]
  have he := nodeSum_scattering m.valid m.sizeU m.sizeV m.remA m.remB
    m.support.1 m.support.2 m.active.1 m.active.2 (active_sum m.active) h
    (by rw [m.sign,Pair.a]; ring) (by rw [m.sign,Pair.b]; ring)
    (m:=1-(w.m:ℤ)) (n:=1-(w.n:ℤ)) (by simp) (by simp) m.rowD m.rowE
  simp only [Pair.left,he,Nat.cast_add,show π*(1-((w.m:ℝ)+w.n)) =
    π*(1-w.m)+π*(1-w.n)-π by ring]

theorem right (m : Matches α s z w q) (hlt : q.A < q.B) :
    Matches α s z w.right (q.flip.next s z).flip := by
  have h := m.order'.mp hlt
  have hs := m.support.advance m.active
  rw [Pair.advance,ite_eq_right (not_lt.mpr h.le),ite_eq_left h] at hs
  refine ⟨w.active_right m.active h,hs,(m.valid.flip.next hlt).flip,?_,m.sizeU,?_,m.remA,?_,
    m.rowD,?_⟩
  · simp [ScatteringPair.flip,ScatteringPair.next,m.sign]
  · exact congrArg₂ (·+·) m.sizeV m.sizeU
  · simp only [ScatteringPair.flip,ScatteringPair.next,Nat.cast_sub hlt.le,m.remA,m.remB,
      Pair.b_right,mul_sub]
  have he := nodeSum_scattering m.valid.flip m.sizeV m.sizeU m.remB m.remA
    m.support.2 m.support.1 m.active.2 m.active.1 (by linarith [active_sum m.active]) h
    (by simp only [ScatteringPair.flip,m.sign,Pair.b]; ring)
    (by simp only [ScatteringPair.flip,m.sign,Pair.a]; ring)
    (m:=1-(w.n:ℤ)) (n:=1-(w.m:ℤ)) (by simp) (by simp) m.rowE m.rowD
  change (q.flip.next s z).D = _
  simp only [Pair.right,he,Nat.cast_add,show π*(1-((w.n:ℝ)+w.m)) =
    π*(1-w.n)+π*(1-w.m)-π by ring]

end Matches
end XXZ.Step70.Angles.StringAngles
