import XXZ.Paper93BKTransport

/-! Theorem 3.1(ii) at homogeneous sites. Here t is the cardinality of
the actual solution set, not an abstract solution of the triangular system. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1600000

open Step65.Orbits Step65.Orbits.Nodes Step65.Orbits.Rational

open UnitCount Finset

theorem matching_target (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ y : Limit.Point n, Counts m d y ∧
      ∀ k, k*m ≤ n → UnitCount.t m d (0 : Limit.Point n) k = UnitCount.t m d y k := by
  obtain ⟨O,H,A,B,τ,h⟩ := homogeneous_all n hm hd
  obtain ⟨R,f,P,_,ha⟩ := CT.homogeneous_attached h hn hm hd
  obtain ⟨s,g,hs,hcov⟩ := nearby_groups hm hd h ha
  have he := eventually_all.mpr (fun i => (hs i).exactAt)
  have hi := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (hs i).stable (hs j) (by omega)
  obtain ⟨y,hy,hcover,he',hi'⟩ := Specialize.count_near hm hd (hcov.and (he.and hi))
  refine ⟨y,hy,?_⟩
  intro k hk
  refine equal_count hm hs he' hi' (hcover hy k hk) ?_
  intro x hx
  let sh : Shape := ⟨n,m,k,d,hm,hd,hk⟩
  obtain ⟨i,hi⟩ := residual_of_solution sh h ha x hx
  have hi' : R i = Glue.core m k x := hi
  have hdeg : (R i).natDegree = n-k*m := (congrArg natDegree hi').trans (sh.R_degree x)
  have hsi : s i=k := by
    have h1 := (hs i).deg
    have := (hs i).bound
    exact Nat.eq_of_mul_eq_mul_right (show 0 < m by omega) (by omega)
  refine ⟨i, Prod.ext hsi.symm ?_⟩
  have hu := hs i
  rw [hsi] at hu
  exact (Specialize.unique_aux hu.regular (hu.residual.trans hi')
    (hu.exactAt.self_of_nhds.trans hx.symm)).symm

theorem homogeneous_rows (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m) :
    PhaseThreeCount.Rows n m (UnitCount.t m d (0 : Limit.Point n)) := by
  obtain ⟨y,hy,h⟩ := matching_target hn hm hd
  intro r hr
  refine Eq.trans ?_ (hy.rows r hr)
  apply sum_congr rfl
  intro k hk
  rw [h k ((Nat.le_div_iff_mul_le (by omega : 0 < m)).mp (mem_Icc.mp hk).2)]

theorem homogeneous_count (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m) (r : ℕ) :
    ∑ k ∈ Icc r (n/m), (2*k).choose (k-r) * UnitCount.t m d (0 : Limit.Point n) k =
      if r*m ≤ n then (2*n).choose (n-r*m) else 0 := by
  by_cases h : r*m ≤ n
  · rw [ite_eq_left h]
    exact homogeneous_rows hn hm hd r ((Nat.le_div_iff_mul_le (by omega)).mpr h)
  have hr : n/m < r := Nat.lt_of_not_le fun e =>
    h ((Nat.le_div_iff_mul_le (by omega : 0 < m)).mp e)
  rw [ite_eq_right h, Icc_eq_empty_of_lt hr, sum_empty]

theorem homogeneous_positive (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (hk : k*m ≤ n) :
    Finite (Limit.Solutions (Glue.system n m d k) (0 : Limit.Point n)) ∧
    0 < UnitCount.t m d (0 : Limit.Point n) k := by
  have ht := Walk.rows_pos hm (homogeneous_rows hn hm hd) k hk
  exact ⟨(Nat.card_pos_iff.mp ht).2,ht⟩

end XXZ.Paper93B.Centre
