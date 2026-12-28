import XXZ.PhaseFourSiteXXXBaxter
import XXZ.PhaseFourDetRatCount
import Mathlib.LinearAlgebra.Lagrange

/-! Universal finite polynomial expressions in the site coefficients
and the rational transfers. The comparison uses only spectral data
at fixed evaluation points, independent of the solution. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Site.XXX
open Step37

abbrev Symbol := ℕ ⊕ ℂ
def read (c τ : ℂ[X]) : Symbol → ℂ := Sum.elim c.coeff τ.eval

variable {α : Type*} {Y : α → Symbol → ℂ} {f g : α → ℂ} {n m : ℕ}

def Seen (Y : α → Symbol → ℂ) (f : α → ℂ) :=
  ∃ p : FcExpr Symbol, ∀ a, p.eval (Y a) = f a

namespace Seen

theorem const (Y : α → Symbol → ℂ) (x : ℂ) : Seen Y (fun _ => x) :=
  ⟨.const x,fun _ => rfl⟩

theorem var (Y : α → Symbol → ℂ) (j : Symbol) : Seen Y (fun a => Y a j) :=
  ⟨.var j,fun _ => rfl⟩

theorem add (hf : Seen Y f) (hg : Seen Y g) : Seen Y (fun a => f a + g a) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨.add p q,fun a => congrArg₂ (· + ·) (hp a) (hq a)⟩

theorem mul (hf : Seen Y f) (hg : Seen Y g) : Seen Y (fun a => f a * g a) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨.mul p q,fun a => congrArg₂ (· * ·) (hp a) (hq a)⟩

theorem neg (hf : Seen Y f) : Seen Y (fun a => -f a) := by
  simpa only [neg_one_mul] using (const Y (-1)).mul hf

theorem sub (hf : Seen Y f) (hg : Seen Y g) : Seen Y (fun a => f a - g a) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem div (hf : Seen Y f) (x : ℂ) : Seen Y (fun a => f a / x) := by
  simpa only [div_eq_mul_inv] using hf.mul (const Y x⁻¹)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → α → ℂ} (h : ∀ i ∈ s, Seen Y (F i)) :
    Seen Y (fun a => ∑ i ∈ s, F i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using const Y 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

variable {c u τ : α → ℂ[X]}

theorem site (c τ : α → ℂ[X]) (i : ℕ) :
    Seen (fun a => read (c a) (τ a)) (fun a => (c a).coeff i) :=
  var _ (.inl i)

theorem spectral (c : α → ℂ[X]) (h : ∀ a, (τ a).natDegree ≤ n) (k : ℕ) :
    Seen (fun a => read (c a) (τ a)) (fun a => (τ a).coeff k) := by
  let y (j : Fin (n+1)) := (j.val:ℂ)
  have hy : Function.Injective y := fun j l e =>
    Fin.ext (by exact_mod_cast (show (j.val:ℂ) = l.val from e))
  have ht (a) :
      (τ a).coeff k = ∑ j, (τ a).eval (y j) * (Lagrange.basis univ y j).coeff k := by
    have e : τ a = Lagrange.interpolate univ y (fun j => (τ a).eval (y j)) := by
      apply Lagrange.eq_interpolate hy.injOn
      refine degree_le_natDegree.trans_lt ?_
      rw [card_univ,Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le (h a)
    conv_lhs => rw [e]
    simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul]
  simp only [ht]
  apply sum
  intro j _
  exact (var _ (.inr (y j))).mul (const _ _)

theorem residual (c : α → ℂ[X]) (h : ∀ a, (τ a).natDegree ≤ 4*n) (j k : ℕ) :
    Seen (fun a => read (c a) (τ a)) (fun a => (column n j (c a) (τ a)).coeff k) := by
  simp only [column,term,coeff_sub,coeff_mul_X_pow',finsetSum_coeff,coeff_C_mul]
  apply sub
  · split <;> [exact spectral _ h _; exact const _ _]
  exact sum _ fun i _ => (site _ _ _).mul (const _ _)

theorem small (hn : 0 < n) (hm : m ≤ n) (hc : ∀ a, (c a).IsMonicOfDegree (2*n))
    (hu : ∀ a, (u a).IsMonicOfDegree m) (hb : ∀ a, Baxter n (c a) (u a) (τ a))
    (j : ℕ) (hj : j ≤ m) :
    Seen (fun a => read (c a) (τ a)) (fun a => (u a).coeff j) := by
  revert j
  apply Nat.strong_decreasing_induction
  · exact ⟨m,fun i hi h => False.elim (hi.not_ge h)⟩
  intro j ih hj
  rcases hj.eq_or_lt with he|hj
  · subst j
    have ht (a) : (u a).coeff m = 1 := by rw [←(hu a).1,coeff_natDegree,(hu a).2.leadingCoeff]
    simp only [ht]
    exact const _ _
  ·
    have hh (a) := (hb a).recover hn (hc a) (hu a) hm hj
    simp only [hh]
    apply div
    apply neg
    apply sum
    intro i hi
    obtain ⟨hij,him⟩ := mem_Ioc.mp hi
    exact (ih i hij him).mul (residual _ (fun a => (hb a).bound) _ _)

end Seen

end XXZ.Step61.Site.XXX

end

/-! Recovery of the second rational polynomial by the high
coefficients of (5). Its m-th coefficient is prescribed to be zero.
The spare input at that index can also be set to zero. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Site.XXX
open Step37 Auxiliary Step65.Det.Isotropic.Rational

variable {α : Type} {n m d k : ℕ}

def entry (m : ℕ) (u : ℂ[X]) (i l : ℕ) :=
  ∑ j ∈ range (m+1), u.coeff j * (K i j).coeff l

theorem coeff_full (x : Idx m d → ℂ) (l : ℕ) :
    (full 0 K x).coeff l =
      ∑ i ∈ range (d+1), (second (diag K) x).coeff i * entry m (first x) i l := by
  have hz (i j : ℕ) (h : d < i ∨ m < j) : (part 0 K x i j).coeff l = 0 := by
    rcases h with hi|hj
    · simp [part,second_high _ _ _ hi]
    simp [part,first_high _ _ hj]
  simp only [full,finsetSum_coeff]
  rw [sum_diagonal m d (fun i j => (part 0 K x i j).coeff l) hz]
  simp only [entry,mul_sum,part,Pi.zero_apply,mul_zero,zero_add,coeff_C_mul,mul_assoc]

theorem entry_zero (u : ℂ[X]) {i k : ℕ} (hi : i < k) : entry m u i (k+m) = 0 := by
  apply sum_eq_zero
  intro j hj
  rw [mem_range] at hj
  rw [coeff_eq_zero_of_natDegree_lt ((head i j).1.trans_lt (by omega)),mul_zero]

theorem entry_diag (x : Idx m d → ℂ) (i : ℕ) :
    entry m (first x) i (i+m) = diag K i m := by
  rw [entry,sum_eq_single_of_mem m (mem_range.mpr (by omega))]
  · rw [show (first x).coeff m = 1 by simp [first_coeff,Auxiliary.P],one_mul]
    rfl
  intro j hj hne
  rw [mem_range] at hj
  rw [coeff_eq_zero_of_natDegree_lt ((head i j).1.trans_lt (by omega)),mul_zero]

theorem next_second (x : Idx m d → ℂ) (hk : k ≤ d) (he : k ≠ m) :
    (second (diag K) x).coeff k =
      ((full 0 K x).coeff (k+m) -
        ∑ i ∈ Ioc k d, (second (diag K) x).coeff i * entry m (first x) i (k+m)) /
          diag K k m := by
  rw [eq_div_iff (mt (skew.zero _ _).mp he),eq_sub_iff_add_eq,coeff_full,
    ←entry_diag x k,←sum_insert
      (f:=fun i => (second (diag K) x).coeff i * entry m (first x) i (k+m))
      (show k ∉ Ioc k d by simp)]
  apply sum_subset
  · intro i hi
    simp only [mem_insert,mem_Ioc,mem_range] at *
    omega
  intro i hi hne
  simp only [mem_insert,mem_Ioc,mem_range] at hi hne
  rw [entry_zero _ (by omega : i < k),mul_zero]

theorem Seen.companion {c τ : α → ℂ[X]} {x : α → Idx m d → ℂ}
    (hf : ∀ a, full 0 K (x a) = X*c a)
    (hu : ∀ j, j ≤ m → Seen (fun a => read (c a) (τ a)) (fun a => (first (x a)).coeff j))
    (k : ℕ) (hk : k ≤ d) :
    Seen (fun a => read (c a) (τ a)) (fun a => (second (diag K) (x a)).coeff k) := by
  revert k
  apply Nat.strong_decreasing_induction
  · exact ⟨d,fun i hi h => False.elim (hi.not_ge h)⟩
  intro k ih hk
  by_cases he : k = m
  · simp only [he,second_coeff,Auxiliary.S,ite_true,map_zero]
    exact const _ _
  have hc (a) : (full 0 K (x a)).coeff (k+m) = (c a).coeff (k+m-1) := by
    rw [hf a,show k+m = k+m-1+1 by omega,coeff_X_mul,Nat.add_sub_cancel]
  simp only [fun a => next_second (x a) hk he,hc]
  apply div
  apply sub (site _ _ _)
  apply sum
  intro i hi
  have h := mem_Ioc.mp hi
  apply (ih i h.1 h.2).mul
  exact sum _ fun j hj => (hu j (Nat.le_of_lt_succ (mem_range.mp hj))).mul (const _ _)

end XXZ.Step61.Site.XXX

end
