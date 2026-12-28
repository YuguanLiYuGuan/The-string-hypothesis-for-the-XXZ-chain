import StringsIX.ImpxIXEstimate

/-! Split the derivative into terms inside an end interval and the two
terms which can extend it. An additional spin joining the ends can
interact with both ends and need not carry a self-adjoint perturbation. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Filter Matrix
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {N d : ℕ} {B C : ℝ} {K H : Square I ℂ} {T : ℕ → Square I ℂ}

def near (N d : ℕ) := (range N).filter fun i => i < d ∨ N ≤ i+d

theorem near_step (N d : ℕ) : near N (d+1) \ near N d ⊆ {d,N-1-d} := by
  intro i hi
  obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hi
  have hn := (Finset.mem_filter.mp h1).1
  have ha := (Finset.mem_filter.mp h1).2
  have hb : ¬ (i < d ∨ N ≤ i + d) := fun h => h2 (Finset.mem_filter.mpr ⟨hn,h⟩)
  simp only [mem_insert,mem_singleton]
  omega

theorem near_mono (N d : ℕ) : near N d ⊆ near N (d+1) := by
  intro i hi
  simp only [near,mem_filter,mem_range] at hi ⊢
  omega

theorem edge_count (N d : ℕ) : (near N (d+1) \ near N d).card ≤ 2 :=
  (card_le_card (near_step N d)).trans ((card_insert_le _ _).trans (by simp))

theorem near_count (N d : ℕ) : (near N d).card ≤ 2*d := by
  induction d with
  | zero => simp [near,filter_eq_empty_iff]
  | succ d ih =>
    have hh := card_sdiff_add_card_eq_card (near_mono N d)
    have := edge_count N d
    omega

def touched (N : ℕ) (T : ℕ → Square I ℂ) (d : ℕ) : Set (Square I ℂ) :=
  {A | 0 < d ∧ ∀ i < N, d ≤ i → i+d < N → Commute A (T i)}

def comm (T : ℕ → Square I ℂ) (A : Square I ℂ) (i : ℕ) := A*T i - T i*A

omit [Nonempty I] [DecidableEq I] in
theorem supports {s : Finset ℕ} {A : Square I ℂ} {e : ℕ}
    (hT : ∀ i < N, ∀ j < N, i+1 < j ∨ j+1 < i → Commute (T i) (T j))
    (hA : A ∈ touched N T d) (hs : s ⊆ near N e) (he : d ≤ e+1) :
    (∑ i ∈ s, comm T A i) ∈ touched N T (e+1) := by
  refine ⟨by omega,fun j hj h hj' => ?_⟩
  have ha := hA.2 j hj (by omega) (by omega)
  apply Commute.sum_left
  intro i hi
  have hx := hs hi
  simp only [near,mem_filter,mem_range] at hx
  have ht := hT i hx.1 j hj (by omega)
  exact (ha.mul_left ht).sub_left (ht.mul_left ha)

omit [Nonempty I] in
theorem norm_comm {s : Finset ℕ} (A : Square I ℂ) (hs : s ⊆ range N)
    (hT : ∀ i < N, ‖T i‖ ≤ B) :
    ‖∑ i ∈ s, comm T A i‖ ≤ s.card * (2*B*‖A‖) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right (hT i (mem_range.mp (hs hi))) (norm_nonneg A)]

omit [Nonempty I] in
theorem layer (hB : 0 ≤ B) (hC : 0 ≤ C) {a : ℂ} (hK : K = a • 1 + ∑ i ∈ range N, T i)
    (hT : ∀ i < N, ∀ j < N, i+1 < j ∨ j+1 < i → Commute (T i) (T j))
    (hN : ∀ i < N, ‖T i‖ ≤ B) (hH : H-K ∈ touched N T 1) (hX : ‖H-K‖ ≤ C) :
    Layer K H (4*B+C) (touched N T) := by
  rintro (_|d) A hA
  · exact False.elim (Nat.lt_irrefl _ hA.1)
  let s := near N d
  let t := near N (d+1) \ s
  have hi := supports hT hA (Subset.rfl (s:=near N d)) le_rfl
  have ho := supports hT hA (sdiff_subset (s:=near N (d+1)) (t:=s)) (by omega)
  have hp : A*(H-K) ∈ touched N T (d+1) :=
    ⟨by omega,fun i hi ha hb => (hA.2 i hi ha hb).mul_left (hH.2 i hi (by omega) (by omega))⟩
  refine ⟨(∑ i ∈ s, comm T A i) + A*(H-K),
    ⟨by omega,fun i h a b => (hi.2 i h a b).add_left (hp.2 i h a b)⟩,
    ∑ i ∈ t, comm T A i,ho,?_,?_,?_⟩
  · have he : A*K-K*A = ∑ i ∈ near N (d+1), comm T A i := by
      rw [hK,Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,
        Matrix.one_mul,add_sub_add_left_eq_sub,mul_sum,sum_mul,← sum_sub_distrib]
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro i hi hn
      simp only [mem_filter,mem_range] at hn hi
      exact sub_eq_zero.mpr (hA.2 i hi (by omega) (by omega)).eq
    have ha : A*K-K*A = (∑ i ∈ t, comm T A i) + ∑ i ∈ s, comm T A i :=
      he.trans (sum_sdiff (near_mono N d)).symm
    rw [Matrix.mul_sub]
    rw [add_right_comm]
    rw [add_comm (∑ i ∈ s, comm T A i),←ha]
    abel
  · refine (norm_add_le _ _).trans (le_trans (add_le_add
      (norm_comm A (show s ⊆ range N from filter_subset _ _) hN)
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg A)))) ?_)
    have hc : (s.card:ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast near_count N d
    rw [Nat.cast_succ]
    nlinarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*B*‖A‖),
      show 0 ≤ 4*B*‖A‖ by positivity,show 0 ≤ C*d*‖A‖ by positivity]
  · refine (norm_comm A (show t ⊆ range N from sdiff_subset.trans (filter_subset _ _)) hN).trans ?_
    have hc : (t.card:ℝ) ≤ 2 := by exact_mod_cast edge_count N d
    nlinarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*B*‖A‖),
      show 0 ≤ C*‖A‖ by positivity]

def sandwich (K H A : Square I ℂ) (u : ℂ) :=
  NormedSpace.exp (u • (-K)) * A * NormedSpace.exp (u • H)

omit [Nonempty I] in
theorem sandwich_deriv (K H A : Square I ℂ) (u : ℂ) :
    HasDerivAt (sandwich K H A) (sandwich K H (A * H - K * A) u) u := by
  let : NormedAlgebra ℚ (Square I ℂ) := .restrictScalars ℚ ℂ _
  have hd := ((hasDerivAt_exp_smul_const (-K) u).mul_const A).mul
    (hasDerivAt_exp_smul_const' H u)
  unfold sandwich
  convert! hd using 1
  noncomm_ring

theorem sandwich_le (hB : 0 ≤ B) (hC : 0 ≤ C)
    {a : ℂ} (hK : K = a • 1 + ∑ i ∈ range N, T i)
    (hT : ∀ i < N, ∀ j < N, i+1 < j ∨ j+1 < i → Commute (T i) (T j))
    (hN : ∀ i < N, ‖T i‖ ≤ B) (hH : H-K ∈ touched N T 1) (hX : ‖H-K‖ ≤ C)
    {M : ℝ} {u : ℂ} (hu : ‖u‖ ≤ M) :
    ‖sandwich K H 1 u‖ ≤ majorant (4*(M*B)+M*C) 1 1 := by
  have hM := (norm_nonneg _).trans hu
  have hK' : u • K = (u*a) • 1 + ∑ i ∈ range N, u • T i := by
    rw [hK,smul_add,smul_smul,smul_sum]
  have hH' : u • H - u • K ∈ touched N (fun i => u • T i) 1 := by
    rw [← smul_sub]
    exact ⟨by decide,fun i hi h₁ h₂ => ((hH.2 i hi h₁ h₂).smul_left _).smul_right _⟩
  have h := layer (T:=fun i => u • T i) (mul_nonneg hM hB) (mul_nonneg hM hC) hK'
    (fun i hi j hj ht => ((hT i hi j hj ht).smul_left _).smul_right _)
    (fun i hi => by rw [norm_smul]; exact mul_le_mul hu (hN i hi) (norm_nonneg _) hM)
    hH' (by rw [← smul_sub,norm_smul]; exact mul_le_mul hu hX (norm_nonneg _) hM)
  rw [sandwich,Matrix.mul_one,smul_neg]
  exact at_one (by positivity) h ⟨by decide,fun _ _ _ _ => Commute.one_left _⟩

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.layer
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.sandwich_deriv
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.sandwich_le
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
