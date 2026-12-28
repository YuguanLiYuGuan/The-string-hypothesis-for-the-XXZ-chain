import XXZ.PhaseFourDetShiftDegree
import XXZ.PhaseFourDetRatDistinct
import XXZ.PhaseThreeChartSmooth

/-! The change of coordinates from (4) to (5) in step 60 isotropic §2
uses division by a monic polynomial. Descending through the coefficients
shows that quotient and remainder are analytic polynomial families. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Det.Isotropic.Shift
open Step61.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {U P : E → ℂ[X]} {m : ℕ}

theorem quotient_coeff {u : ℂ[X]} (hu : u.IsMonicOfDegree m) (p : ℂ[X]) (k : ℕ) :
    (p /ₘ u).coeff k = p.coeff (k+m) -
      ∑ i ∈ range m, u.coeff i * (p /ₘ u).coeff (k+m-i) := by
  have hd : (p %ₘ u).degree < m := by
    have he := degree_modByMonic_lt p hu.2
    rwa [degree_eq_natDegree hu.2.ne_zero,hu.1] at he
  have hm : u.coeff m = 1 := by rw [←hu.1,coeff_natDegree,hu.2.leadingCoeff]
  have he := congrArg (fun q : ℂ[X] => q.coeff (k+m)) (modByMonic_add_div p u)
  simp only [coeff_add,(degree_lt_iff_coeff_zero _ _).mp hd _ (Nat.le_add_left m k),
    zero_add,Step61.Auxiliary.mul_range] at he
  have eq := sum_subset (range_mono (show m+1 ≤ k+m+1 by omega))
    (f:=fun i => u.coeff i * (p /ₘ u).coeff (k+m-i))
    (fun i _ hi => by rw [mem_range] at hi;rw [coeff_eq_zero_of_natDegree_lt
      (by have := hu.1;omega : u.natDegree < i),zero_mul])
  rw [←eq,sum_range_succ,hm,one_mul,Nat.add_sub_cancel] at he
  rw [←he,add_sub_cancel_left]

theorem family_div (hu : Family U x) (hp : Family P x) (hd : ∀ y, (U y).IsMonicOfDegree m) :
    Family (fun y => P y /ₘ U y) x := by
  obtain ⟨N,hN⟩ := hp.bounded
  have hb (y : E) : (P y /ₘ U y).natDegree ≤ N := by
    rw [natDegree_divByMonic _ (hd y).2]
    exact (Nat.sub_le _ _).trans (hN y)
  refine ⟨⟨N,hb⟩,?_⟩
  have step (j : ℕ) : ∀ k, N < k+j →
      AnalyticAt ℂ (fun y => (P y /ₘ U y).coeff k) x := by
    induction j with
    | zero =>
      intro k hk
      have he (y : E) : (P y /ₘ U y).coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt ((hb y).trans_lt hk)
      simp only [he]
      exact analyticAt_const
    | succ j ih =>
      intro k hk
      simp only [fun y => quotient_coeff (hd y) (P y) k]
      apply (hp.coeff (k+m)).sub
      apply Finset.analyticAt_fun_sum
      intro i hi
      have := mem_range.mp hi
      exact (hu.coeff i).mul (ih _ (by omega))
  exact fun k => step (N+1) k (by omega)

theorem family_mod (hu : Family U x) (hp : Family P x) (hd : ∀ y, (U y).IsMonicOfDegree m) :
    Family (fun y => P y %ₘ U y) x := by
  have he : (fun y => P y %ₘ U y) = fun y => P y - U y * (P y /ₘ U y) :=
    funext fun y => eq_sub_iff_add_eq.mpr (modByMonic_add_div _ _)
  rw [he]
  exact hp.sub (hu.mul (family_div hu hp hd))

end XXZ.Step65.Det.Isotropic.Shift

end

/-! Solve the triangular change of variables in (4)–(5) of
step60_isotropic. The primitive is the quotient of P₀ by u.
Remainder division and all coefficients are analytic. -/
noncomputable section
open Polynomial
namespace XXZ.Step65.Det.Isotropic.Rational
open Step61.Auxiliary Step61.Chart Shift

variable {n m : ℕ} (x : Point n m)

def P₀ := second (diag K) x
def primitive := P₀ x /ₘ first x
def residue := P₀ x %ₘ first x
def aux := diff s t (primitive x) 1
def p (V : ℂ[X]) := C ((V.eval 0^2)⁻¹) * residue x

theorem first_monic : (first x).IsMonicOfDegree m :=
  (isMonicOfDegree_iff ..).mpr
    ⟨natDegree_le_iff_coeff_eq_zero.mpr (first_high _),first_coeff_top x⟩

theorem residue_degree : (residue x).degree < m := by
  have h := degree_modByMonic_lt (P₀ x) (first_monic x).2
  rwa [degree_eq_natDegree (first_monic x).2.ne_zero,(first_monic x).1] at h

theorem p_degree (V : ℂ[X]) : (p x V).degree < m := by
  rw [p,degree_mul]
  exact (add_le_add_left degree_C_le _).trans_lt (by rw [zero_add];exact residue_degree x)

theorem rebuilt (V : ℂ[X]) (hV : V.eval 0 ≠ 0) :
    primitive x * first x + C (V.eval 0^2) * p x V = P₀ x := by
  rw [p,←mul_assoc,←map_mul,mul_inv_cancel₀ (pow_ne_zero _ hV),map_one,one_mul,
    mul_comm,add_comm]
  exact modByMonic_add_div _ _

theorem limiting (V c : ℂ[X]) (hV : V.eval 0 ≠ 0) :
    lower 0 (first x) (p x V) V (aux x) c = diff s t (P₀ x) (first x) - c := by
  rw [aux,small_at_zero,rebuilt x V hV]

theorem diff_monic (hm : m ≤ n) :
    (diff s t (P₀ x) (first x)).IsMonicOfDegree (2*n) := by
  apply (isMonicOfDegree_X ℂ).of_mul_left
  rw [P₀,←full_eq,show 1+2*n = m+(2*n-m+1) by omega]
  exact (isMonicOfDegree_iff ..).mpr ⟨natDegree_le_iff_coeff_eq_zero.mpr
    (full_high _ _ (by simp) (fun i j => (head i j).1) x),top_one (by omega) x⟩

theorem aux_monic (hm : m ≤ n) : (aux x).IsMonicOfDegree (2*(n-m)) := by
  have hg : (G 0 (first x)).IsMonicOfDegree (2*m) := (scaled_args 0).monic_norm (first_monic x)
  have hv : (1:ℂ[X]).eval 0 ≠ 0 := by simp
  have hd := K_degree (U:=first x) (V:=1) 0 hm (by simp)
    (p_degree x 1) (first_monic x).1.le
  have he := limiting x 1 0 hv
  rw [lower,sub_zero,sub_zero] at he
  apply hg.of_mul_left
  rw [show 2*m+2*(n-m) = 2*n by omega,eq_sub_iff_add_eq.mpr he]
  rw [sub_eq_add_neg]
  exact monic_add (diff_monic x hm) (by rwa [degree_neg])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : E} {f : E → Point n m} {V : E → ℂ[X]}

theorem first_family (hf : AnalyticAt ℂ f z) : Family (fun y => first (f y)) z := by
  refine ⟨⟨m,fun y => (first_monic (f y)).1.le⟩,?_⟩
  intro i
  simp only [first_coeff]
  exact Family.mv_at hf _

theorem P₀_family (hf : AnalyticAt ℂ f z) : Family (fun y => P₀ (f y)) z := by
  refine ⟨⟨2*n-m+1,fun y => natDegree_le_iff_coeff_eq_zero.mpr (second_high _ _)⟩,?_⟩
  intro i
  simp only [P₀,second_coeff]
  exact Family.mv_at hf _

theorem aux_family (hf : AnalyticAt ℂ f z) : Family (fun y => aux (f y)) z :=
  family_diff (Family.const s) (Family.const t)
    (family_div (first_family hf) (P₀_family hf) (fun y => first_monic (f y))) (Family.const _)

theorem p_family (hf : AnalyticAt ℂ f z) (hv : Family V z) (hn : (V z).eval 0 ≠ 0) :
    Family (fun y => p (f y) (V y)) z :=
  Family.constMul (((hv.value analyticAt_const).pow 2).inv (pow_ne_zero 2 hn))
    (family_mod (first_family hf) (P₀_family hf) (fun y => first_monic (f y)))

end XXZ.Step65.Det.Isotropic.Rational

