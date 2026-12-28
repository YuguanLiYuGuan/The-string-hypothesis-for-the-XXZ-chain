import StringsIX.QtmCloseAngle
import XXZ.PhaseFourSiteFusionContract

/-! The scalar vector of a pair in the unscaled symmetric
coordinates. The recursion for its coefficients cancels the
off-diagonal terms. The diagonal terms reduce to Spin.det. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
namespace Expansion
namespace Pair
variable {m j k : ℕ} {η : ℂ}

def amplitude (m : ℕ) (η : ℂ) (j : ℕ) :=
  ∏ l ∈ range j, -Spin.p η (l+1) / Spin.p η (m-l)

def sing (m : ℕ) (η : ℂ) (j k : ℕ) :=
  if j+k=m then amplitude m η j else 0

def G (m : ℕ) (η v : ℂ) := sinh v * Spin.S η v (m+1)

theorem sing_zero (m : ℕ) (η : ℂ) : sing m η 0 m = 1 := by simp [sing,amplitude]

theorem weights_ne (α : Angle) (hm : m < α.s) {j : ℕ} (hj : j < m) :
    Spin.p α.η (m-j) ≠ 0 := by
  have hs := α.denom
  have h : Spin.p (α.model.eta 0) (m-j-1+1) ≠ 0 :=
    α.model.midWeight_ne α.coprime ⟨m-j-1,by change m-j-1 < α.s-2+1; omega⟩
  rw [α.model.eta_zero,show m-j-1+1 = m-j by omega] at h
  exact h

def Regular (m : ℕ) (η : ℂ) := ∀ j, j < m → Spin.p η (m-j) ≠ 0

theorem recursion (h : Regular m η) (hj : j < m) :
    Spin.p η (m-j) * amplitude m η (j+1) = -(Spin.p η (j+1)*amplitude m η j) := by
  rw [amplitude,Finset.prod_range_succ,amplitude]
  have hn := h j hj
  field_simp

theorem first (h : Regular m η) (_hj : j ≤ m) (_hk : k ≤ m) (v : ℂ) :
    Spin.S η v (m-j+1) * (Spin.S η v (m-k) * sing m η j k) +
      Spin.p η j * (Spin.p η (m-k) * sing m η (j-1) (k+1)) =
    G m η v * sing m η j k := by
  by_cases he : j+k=m
  · rw [show m-k=j by omega,show m-j=k by omega]
    have det := Spin.det η v (k+1) j
    rw [show k+1+j=m+1 by omega] at det
    by_cases hz : j = 0
    · subst j
      have hp0 : Spin.p η 0 = 0 := by simp [Spin.p]
      rw [hp0,mul_zero,sub_zero] at det
      rw [G,hp0,zero_mul,add_zero,←mul_assoc,det]
    have hr : Spin.p η j * sing m η (j-1) (k+1) =
        -(Spin.p η (k+1)*sing m η j k) := by
      cases j with
      | zero => contradiction
      | succ i =>
        rw [sing,sing,ite_eq_left (show i+1-1+(k+1)=m by omega),ite_eq_left he,
          Nat.add_sub_cancel]
        have e := recursion h (show i < m by omega)
        rw [show m-i=k+1 by omega] at e
        rw [e,neg_neg]
    unfold G
    linear_combination Spin.p η j * hr + sing m η j k * det
  cases j with
  | zero => simp at he; simp [sing,he,Spin.p]
  | succ i => simp [sing,he,show i+(k+1) ≠ m by omega]

theorem last (h : Regular m η) (_hj : j ≤ m) (_hk : k ≤ m) (v : ℂ) :
    Spin.S η v (j+1) * (Spin.S η v k * sing m η j k) +
      Spin.p η (m-j) * (Spin.p η k * sing m η (j+1) (k-1)) =
    G m η v * sing m η j k := by
  by_cases he : j+k=m
  · have det := Spin.det η v (j+1) k
    rw [show j+1+k=m+1 by omega] at det
    by_cases hk : k = 0
    · subst k
      have hp0 : Spin.p η 0 = 0 := by simp [Spin.p]
      rw [hp0,mul_zero,sub_zero] at det
      rw [G,hp0,zero_mul,mul_zero,add_zero,←mul_assoc,det]
    have hr : Spin.p η (m-j) * sing m η (j+1) (k-1) =
        -(Spin.p η (j+1)*sing m η j k) := by
      rw [sing,sing,ite_eq_left (show j+1+(k-1)=m by omega),ite_eq_left he]
      exact recursion h (by omega)
    unfold G
    linear_combination Spin.p η k * hr + sing m η j k * det
  cases k with
  | zero => simp at he; simp [sing,he,Spin.p]
  | succ i => simp [sing,he,show j+1+i ≠ m by omega]

theorem upper (h : Regular m η) (hj : j ≤ m) (hk : k ≤ m) (v : ℂ) :
    Spin.S η v (m-j+1) * (Spin.p η k * sing m η j (k-1)) +
      Spin.p η j * (Spin.S η v k * sing m η (j-1) k) = 0 := by
  cases j with
  | zero =>
    by_cases hk' : k = 0
    · simp [hk',Spin.p]
    simp [Spin.p,sing,show k-1 ≠ m by omega]
  | succ i =>
    cases k with
    | zero => simp [Spin.p,sing,show i ≠ m by omega]
    | succ k =>
      by_cases he : i+k+1 = m
      · have hr := recursion h (show i < m by omega)
        rw [show m-i=k+1 by omega] at hr
        simp only [sing,Nat.add_sub_cancel,ite_eq_left (show i+1+k=m by omega),
          ite_eq_left (show i+(k+1)=m by omega),show m-(i+1)=k by omega]
        linear_combination Spin.S η v (k+1) * hr
      simp [sing,show i+1+k ≠ m by omega,show i+(k+1) ≠ m by omega]

theorem lower (h : Regular m η) (v : ℂ) :
    Spin.S η v (j+1) * (Spin.p η (m-k) * sing m η j (k+1)) +
      Spin.p η (m-j) * (Spin.S η v (m-k) * sing m η (j+1) k) = 0 := by
  by_cases he : j+k+1 = m
  · have hr := recursion h (show j < m by omega)
    simp only [sing,ite_eq_left (show j+1+k=m by omega),
      ite_eq_left (show j+(k+1)=m by omega),show m-k=j+1 by omega]
    linear_combination Spin.S η v (j+1) * hr
  simp [sing,show j+1+k ≠ m by omega,show j+(k+1) ≠ m by omega]

end Pair

end Expansion
#print axioms XXZ.StringsIX.QtmClose.Expansion.Pair.weights_ne
#print axioms XXZ.StringsIX.QtmClose.Expansion.Pair.recursion
#print axioms XXZ.StringsIX.QtmClose.Expansion.Pair.first
#print axioms XXZ.StringsIX.QtmClose.Expansion.Pair.last
#print axioms XXZ.StringsIX.QtmClose.Expansion.Pair.upper
#print axioms XXZ.StringsIX.QtmClose.Expansion.Pair.lower
end XXZ.StringsIX.QtmClose
end
