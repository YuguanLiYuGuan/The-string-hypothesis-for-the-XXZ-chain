import XXZ.PhaseThreeAnglePoles
import XXZ.PhaseThreeJacExact

/-! A common open set for all angles of denominator 2 through n.
The multiplicities appearing in (17) are counts at the same target
of the limiting system. The order refers to the original product. -/
noncomputable section
open Finset Complex
namespace XXZ.Step64.Angles
open Step61 Step61.Nearby Step61.Chart.Jac Step60.Fusion
open UnitCount

variable {n : ℕ}
def reduced (n : ℕ) := ((Icc 2 n) ×ˢ (range n)).filter fun a =>
    a.2 < a.1 ∧ a.2.Coprime a.1

def Valid (s d : ℕ) (y : Limit.Point n) :=
  Counts s d y ∧ MeromorphicAt (productX y) (2*cosh (angle d s)) ∧
  meromorphicOrderAt (productX y) (2*cosh (angle d s)) =
    (PhaseThreeCount.orderSum n s : WithTop ℤ)

theorem simultaneous (n : ℕ) :
    ∃ p : Limit.Polys n, p ≠ 0 ∧ ∀ y, MvPolynomial.eval y p ≠ 0 →
      ∀ s ∈ Icc 2 n, ∀ d<s, d.Coprime s → Valid s d y := by
  classical
  have H (a : ℕ × ℕ) (ha : a ∈ reduced n) :
      ∃ p : Limit.Polys n, p ≠ 0 ∧ ∀ y, MvPolynomial.eval y p ≠ 0 → Valid a.1 a.2 y := by
    simp only [reduced,mem_filter,mem_product,mem_Icc] at ha
    exact exact_order n ha.1.1.1 ha.2.2
  choose! P hP hQ using H
  refine ⟨∏ a ∈ reduced n, P a, prod_ne_zero_iff.mpr hP,fun y hy s hs d hd hc => ?_⟩
  have h : (s,d) ∈ reduced n :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hs,mem_range.mpr (hd.trans_le (mem_Icc.mp hs).2)⟩,hd,hc⟩
  rw [map_prod,prod_ne_zero_iff] at hy
  exact hQ _ h y (hy _ h)

/-- Use one representative d(s) of each denominator. The factor φ(s)
accounts for all reduced numerators, since each choice gives the same
quantities. -/
structure Totals (y : Limit.Point n) (d : ℕ → ℕ) : Prop where
  repeated : (2*(n:ℤ)-1) * (∑ s ∈ Icc 2 n, (s.totient:ℤ) *
    (N n 0 - t s (d s) y 0)) = N n 0 * (n-1:ℤ)^2
  distinct : ∑ s ∈ Icc 2 n, (s.totient:ℤ) *
      (N n 0 - ∑ k ∈ range (n/s+1), (t s (d s) y k:ℤ)) =
    1 - N n 0 + ∑ l ∈ Icc 1 n, if 3 ∣ l then 0 else (l:ℤ)*N n l
  moments : ∀ s ∈ Icc 2 n, U n s =
     ∑ k ∈ range (n/s+1), (t s (d s) y k : ℤ) * ((2*k).choose k : ℤ) * k
  scaled : 2 * (∑ s ∈ Icc 2 n, (s.totient:ℤ) * (s*U n s)) = (n:ℤ)*4^n - 2*n*N n 0
  poles : 2 * (∑ s ∈ Icc 2 n, (s.totient:ℤ)*(-PhaseThreeCount.orderSum n s)) =
      (n:ℤ)*4^n - 2*n*N n 0 - 4*∑ s ∈ Icc 2 n, (s.totient:ℤ) * U n s

theorem total_angles (hn : 0<n) :
    ∃ p : Limit.Polys n, p ≠ 0 ∧ ∀ y, MvPolynomial.eval y p ≠ 0 →
      ∀ d : ℕ → ℕ, (∀ s ∈ Icc 2 n, d s<s ∧ (d s).Coprime s) →
      (∀ s ∈ Icc 2 n, Valid s (d s) y) ∧ Totals y d := by
  obtain ⟨p,hp,h⟩ := simultaneous n
  refine ⟨p,hp,fun y hy d hd => ?_⟩
  have hv := fun s hs => h y hy s hs (d s) (hd s hs).1 (hd s hs).2
  refine ⟨hv,?_,?_,?_,scaled_sum_from_two n,pole_total n⟩
  · rw [←multiplicity hn]
    refine congrArg (fun u : ℤ => (2*(n:ℤ)-1)*u) (sum_congr rfl fun s hs => ?_)
    rw [r_count (hv s hs).1.rows]
  · rw [←distinct hn]
    refine sum_congr rfl fun s hs => ?_
    rw [distinct_count (hv s hs).1.rows]
  · exact fun s hs => (hv s hs).1.rows.first_moment.symm

end XXZ.Step64.Angles

