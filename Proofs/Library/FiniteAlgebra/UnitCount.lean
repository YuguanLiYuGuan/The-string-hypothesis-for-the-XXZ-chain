import XXZ.PhaseThreeGlueSource
import XXZ.PhaseThreeChartRead
import XXZ.PhaseThreeLimitCounts

/-! Step 61, equations (2), (3), (16) and (17), for solutions of the
coefficient equations (1).  The sums associated with (4) count the
branches with weights −(m−2)k. Identifying the weight with the order of
a Jacobian is a separate statement. -/
noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Real Topology
namespace XXZ.Step61.UnitCount
open Nearby Step60.Fusion Auxiliary
open PhaseThreeCount hiding angle
variable {n m d : ℕ}

/-- Approach the angle from the right half-plane. -/
def path (d m i : ℕ) : ℂ := angle d m + ↑(1 / ((i : ℝ) + 1))

theorem path_pos (d m i : ℕ) : 0 < (path d m i).re := by
  rw [path, Complex.add_re, angle_re, zero_add, Complex.ofReal_re]
  positivity

theorem path_limit (d m : ℕ) : Tendsto (path d m) atTop (𝓝 (angle d m)) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  unfold path
  simpa only [Function.comp_def, Complex.ofReal_zero, add_zero] using
    h.const_add (angle d m)

/-- The number of distinct solutions of (1) at the prescribed target. -/
abbrev t (m d : ℕ) (y : Limit.Point n) : ℕ → ℕ :=
  Limit.counts (Glue.system n m d) y

structure Counts (m d : ℕ) (y : Limit.Point n) : Prop where
  rows : Rows n m (t m d y)
  regular : ∀ k ≤ n/m, Limit.RegularAt (Glue.system n m d k) k y
  admissible : ∀ k ≤ n/m, ∀ x : Limit.Solutions (Glue.system n m d k) y,
    Limit.Admissible (orbitLambda m d) k m x.val

theorem general_count (n : ℕ) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ p : Limit.Polys n, p ≠ 0 ∧ ∀ y, MvPolynomial.eval y p ≠ 0 → Counts m d y := by
  obtain ⟨p,hp,h⟩ := Glue.general_count hm hd (path_pos d m) (path_limit d m)
    (n:=n) (fun _ hs => Glue.all_local hm hd (path_pos d m) (path_limit d m) hs)
  refine ⟨p,hp,fun y hy => ?_⟩
  obtain ⟨hr,hg,ha⟩ := h y hy
  exact ⟨hr,hg,ha⟩

namespace Counts
variable {y : Limit.Point n}

theorem triangular (h : Counts m d y) (r : ℕ) (hr : r ≤ n/m) :
    ∑ k ∈ Icc r (n/m), (2*k).choose (k-r) * t m d y k = (2*n).choose (n-r*m) :=
  h.rows r hr

theorem unique {d' : ℕ} {y' : Limit.Point n}
    (h : Counts m d y) (h' : Counts m d' y') (k : ℕ) (hk : k ≤ n/m) :
    t m d y k = t m d' y' k :=
  h.rows.unique h'.rows k hk

theorem two (h : Counts 2 d y) (k : ℕ) (hk : k ≤ n/2) :
    t 2 d y k = n.choose (2*k) * 2^(n-2*k) :=
  h.rows.two k hk

theorem three (h : Counts 3 d y) (hn : 0 < n) (k : ℕ) (hk : k ≤ n/3) :
    (t 3 d y k : ℚ) = 2*n / (3*((n : ℚ)-k)) *
      ((n-k).choose (2*k) : ℚ) * 3^(n-3*k) :=
  h.rows.three hn k hk

theorem generating (h : Counts m d y) (u : ℂ) :
    ∑ k ∈ range (n/m+1), (t m d y k : ℂ) * u^k =
      ((2*n).choose n : ℂ) + 2 * ∑ r ∈ range (n/m),
        ((2*n).choose (n-(r+1)*m) : ℂ) * (Polynomial.Chebyshev.T ℂ (r+1 : ℕ)).eval
          ((u-2)/2) := by
  simpa only [show 2 + 2*((u-2)/2) = u by ring] using h.rows.inversion ((u-2)/2)

theorem average (h : Counts m d y) (hm : 0 < m) (θ : ℂ) :
    (m : ℂ) * (∑ k ∈ range (n/m+1), (t m d y k : ℂ) * (2 + 2*Complex.cos θ)^k) =
      ∑ j ∈ range m, (2 + 2*Complex.cos ((θ + j * (2*π:ℂ)) / m))^n :=
  h.rows.average_complex hm θ

theorem total (h : Counts m d y) (hm : 0 < m) :
    (m : ℝ) * (∑ k ∈ range (n/m+1), (t m d y k : ℝ)) =
      ∑ j ∈ range m, base m j ^ n :=
  h.rows.total hm

theorem zero_group (h : Counts m d y) (hm : 0 < m) :
    (m : ℝ) * t m d y 0 =
      ∑ j ∈ range m, (2 + 2*Real.cos (PhaseThreeCount.angle m π j))^n :=
  h.rows.zero_group hm

/-- The combinatorial sum in (4), with each solution weighted by the
number of local branches over it. -/
theorem pole (h : Counts m d y) :
    ∑ k ∈ range (n/m+1),
      (t m d y k : ℤ) * ((2*k).choose k : ℤ) * (-((m : ℤ)-2)*k) = orderSum n m :=
  h.rows.order

/-- The finite indexing type of the full auxiliary fibre at row r. -/
abbrev modelType (h : Counts m d y) (r : ℕ) : Fintype (Glue.Label m d r y) := by
  classical
  let : ∀ k : Fin (n/m+1), Fintype (Limit.Solutions (Glue.system n m d k.val) y) :=
    fun k =>
      letI := (h.regular k.val (Nat.le_of_lt_succ k.isLt)).1
      Fintype.ofFinite _
  let : ∀ k : Fin (n/m+1), ∀ a : Limit.Solutions (Glue.system n m d k.val) y,
      Fintype (localFibre k.val r (Limit.segment n k.val r a.val)) :=
    fun k a => localFintype (((h.regular k.val (Nat.le_of_lt_succ k.isLt)).2 a).2 r)
  unfold Glue.Label Glue.Model
  infer_instance

theorem sum_model (h : Counts m d y) (r : ℕ) [f : Fintype (Glue.Label m d r y)]
    (w : ℕ → ℤ) :
    ∑ b : Glue.Label m d r y, w b.1.val =
      ∑ k ∈ range (n/m+1), (t m d y k : ℤ) * ((2*k).choose (k+r) : ℤ) * w k := by
  classical
  let : ∀ k : Fin (n/m+1), Fintype (Limit.Solutions (Glue.system n m d k.val) y) :=
    fun k =>
      letI := (h.regular k.val (Nat.le_of_lt_succ k.isLt)).1
      Fintype.ofFinite _
  let : ∀ k : Fin (n/m+1), ∀ a : Limit.Solutions (Glue.system n m d k.val) y,
      Fintype (localFibre k.val r (Limit.segment n k.val r a.val)) :=
    fun k a => localFintype (((h.regular k.val (Nat.le_of_lt_succ k.isLt)).2 a).2 r)
  rw [Subsingleton.elim f (h.modelType r), Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sigma]
  have hx (a : Limit.Solutions (Glue.system n m d k.val) y) :=
    local_card (r:=r) (((h.regular k.val (Nat.le_of_lt_succ k.isLt)).2 a).2 r)
  simp only [hx,sum_const,card_univ,nsmul_eq_mul,t,
    Limit.counts,Nat.card_eq_fintype_card,mul_assoc]

theorem model_pole (h : Counts m d y) [Fintype (Glue.Label m d 0 y)] :
    ∑ b : Glue.Label m d 0 y, -((m : ℤ)-2) * b.1.val = orderSum n m :=
  (h.sum_model 0 (fun k => -((m : ℤ)-2)*k)).trans h.pole

end Counts

variable {η : ℕ → ℂ}

theorem branches_avoid (hm : 2 ≤ m) (hd : d.Coprime m)
    (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m)))
    {p : Limit.Polys n} (hp : p ≠ 0) :
    ∃ y : Limit.Point n, MvPolynomial.eval y p ≠ 0 ∧
      Source m d η (Glue.system n m d) y ∧ Counts m d y ∧
      (∀ᶠ i in atTop, Limit.Branches m (fun _ => Complex.cosh (η i)) (Glue.system n m d) y) ∧
      (∀ᶠ i in atTop, ∃ (e : Glue.Label m d 0 y ≃ At m 0 y (η i))
        (f : Fintype (At m 0 y (η i))), let _ := f
        ∑ b : At m 0 y (η i), -((m : ℤ)-2) * (e.symm b).1.val = orderSum n m) := by
  obtain ⟨y,hy,hs,h⟩ := Glue.common_source_avoid hm hd hη he hp
  obtain ⟨hl,hr⟩ := h (Glue.all_local hm hd hη he hs)
  exact ⟨y,hy,hs,⟨hr,(hs.1 0).2,hs.2.1⟩,Glue.branches (by omega) hη hs hl,
    Glue.order_at (by omega) hη hs hl⟩

theorem sample_counts (S : Glue.Sample n m d η) : Counts m d S.y :=
  ⟨Limit.rows_at S.pos _ (fun _ _ => outside S.off) _ _ (S.hs.1 S.i) S.hb,
    (S.hs.1 S.i).2,S.hs.2.1⟩

/-- The same sum, now taken directly over the nearby half-filled fibre. -/
def branchSum (S : Glue.Sample n m d η) : ℤ :=
  ∑ b : S.fibres.branch 0, -((m : ℤ)-2) * S.fibres.level b

theorem branch_pole (S : Glue.Sample n m d η) :
    branchSum S = orderSum n m :=
  S.fibres.sum_order

theorem branch_error (S : Glue.Sample n m d η) (hn : 0 < n) (hm : 2 ≤ m) :
    |(branchSum S : ℝ) + n * n.centralBinom * ((m : ℝ)-2)/(m : ℝ)^2| ≤
      5 * Real.sqrt n * n.centralBinom := by
  rw [branch_pole]
  exact orderSum_error n m hn hm

theorem branch_limit (hm : 2 ≤ m) (S : ∀ n, Glue.Sample n m d η) :
    Tendsto (fun n => (branchSum (S n) : ℝ) / (n * n.centralBinom : ℝ))
      atTop (𝓝 (-((m : ℝ)-2) / (m : ℝ)^2)) := by
  simp only [branch_pole]
  exact orderSum_limit m hm

theorem total_limit (hm : 0 < m) (y : ∀ n, Limit.Point n)
    (h : ∀ᶠ n in atTop, Counts m d (y n)) :
    Tendsto (fun n => (m : ℝ) * (∑ k ∈ range (n/m+1), (t m d (y n) k : ℝ)) /
      (4 * Real.cos (π / (3 * m)) ^ 2)^n) atTop (𝓝 1) :=
  PhaseThreeCount.total_limit m hm (fun n => t m d (y n)) (h.mono fun _ hn => hn.rows)

theorem mean_limit (hm : 0 < m) (y : ∀ n, Limit.Point n)
    (h : ∀ᶠ n in atTop, Counts m d (y n)) :
    Tendsto (fun n => (∑ k ∈ range (n/m+1),
      (t m d (y n) k : ℝ) * ((2*k).choose k : ℝ) * k) / (n * n.centralBinom : ℝ))
      atTop (𝓝 (1 / (m : ℝ)^2)) :=
  PhaseThreeCount.mean_limit m hm (fun n => t m d (y n)) (h.mono fun _ hn => hn.rows)

theorem normal_samples (hm : 2 ≤ m) (hd : d.Coprime m)
    (p : ∀ n, Limit.Polys n) (hp : ∀ n, p n ≠ 0) :
    ∃ S : ∀ n, Glue.Sample n m d (path d m),
      (∀ n, MvPolynomial.eval (S n).y (p n) ≠ 0) ∧
      (∀ n, Counts m d (S n).y) ∧
      Tendsto (fun n => path d m (S n).i) atTop (𝓝 (angle d m)) ∧
      Tendsto (fun n => (S n).fibres.centeredLaw) atTop
        (𝓝 (⟨gaussianReal 0 (Fibres.variance m),inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  obtain ⟨S,hS,he,ht⟩ := Glue.normal_samples hm hd (path_pos d m) (path_limit d m)
    (fun _ _ hs => Glue.all_local hm hd (path_pos d m) (path_limit d m) hs) p hp
  exact ⟨S,hS,fun n => sample_counts (S n),he,ht⟩

/-- All the limits hold along one family of actual nearby fibres. -/
theorem limits (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ S : ∀ n, Glue.Sample n m d (path d m),
      (∀ n, Counts m d (S n).y) ∧
      Tendsto (fun n => path d m (S n).i) atTop (𝓝 (angle d m)) ∧
      Tendsto (fun n => (m : ℝ) *
        (∑ k ∈ range (n/m+1), (t m d (S n).y k : ℝ)) /
          (4 * Real.cos (π / (3 * m)) ^ 2)^n) atTop (𝓝 1) ∧
      Tendsto (fun n => (branchSum (S n) : ℝ) / (n * n.centralBinom : ℝ))
        atTop (𝓝 (-((m : ℝ)-2) / (m : ℝ)^2)) ∧
      Tendsto (fun n => (∑ b : (S n).fibres.branch 0, ((S n).fibres.level b : ℝ)) /
        (n * Fintype.card ((S n).fibres.branch 0) : ℝ)) atTop (𝓝 (1 / (m : ℝ)^2)) ∧
      Tendsto (fun n => (S n).fibres.centeredLaw) atTop
        (𝓝 (⟨gaussianReal 0 (Fibres.variance m),inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  obtain ⟨S,_,hS,he,ht⟩ := normal_samples hm hd (fun _ => 1) (fun _ => one_ne_zero)
  have hm' : 0 < m := by omega
  exact ⟨S,hS,he,total_limit hm' (fun n => (S n).y) (Eventually.of_forall hS),
    branch_limit hm S,Fibres.mean_level_limit m hm' (fun n => (S n).fibres),ht⟩

end XXZ.Step61.UnitCount
