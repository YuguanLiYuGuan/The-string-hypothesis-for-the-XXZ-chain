import XXZ.PhaseThreeRamifiedCommon
import XXZ.PhaseThreeFrozenGrid
import XXZ.PhaseThreePrimitiveLines

/-! Nested multiplicities at the actual physical anchor. The last
cancellation is ported from ../lean/XXZ/FusionPhysicalFrozenTQ.lean.
Here the bounded degree polynomial is the actual transfer eigenvalue. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace XXZ.FusionPhysicalFrozenTQ
open Step61.Fixed.Comparison FusionPhysicalFrozenRows FusionPhysicalFrozenGrid
open FusionPhysicalFrozenHoleCounts FusionPhysicalTerminalTelescope

variable {n : ℕ} {I : Type*} [Fintype I] {p : ℕ → Line n} {f : I → ℤ} {b : I → ℂ}

private def test (p : Line n) (e : ℤ) (f : I → ℤ) : ℂ[X] :=
  C (p.q ^ (order f (e+2) - order f e)) *
    ∑ k ∈ range (2*(2*n)+2+1), (C (p.q ^ e) * X)^k * C (p.charge k)

private theorem test_deg (p : Line n) (e : ℤ) (f : I → ℤ) :
    (test p e f).natDegree ≤ 2*(2*n)+2 := by
  refine (natDegree_C_mul_le _ _).trans ?_
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_C,add_zero]
  exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X.le)).trans
    (by simpa using Nat.le_of_lt_succ (mem_range.mp hk))

private theorem strict {e : ℤ} (active : ∃ i, f i = e+2) : order f e < order f (e+4) := by
  obtain ⟨i, hi⟩ := active
  apply sum_lt_sum (fun k _ => min_le_min_right _ (by omega : e ≤ e+4))
  exact ⟨i,mem_univ _,by rw [hi];omega⟩

private theorem reduce_div {a b c d e l r t:ℂ} (u:ℂ)
    (hb:b≠0) (hd:d≠0) (he:e≠0) (hu:u≠0) (ht:t*b=l*a+r*c) :
    (l*(a/d) + r*(u/d)*(c/u))/(b/e)=e/d*t := by
  field_simp
  linear_combination -ht

private theorem ratio
    (g : Germ atTop (fun i => (p i).q) (fun i => Step37.FcWronskian.A n (p i).w) f b)
    (lim : Tendsto (fun i => (p i).q) atTop (𝓝 0)) (nz : ∀ i, b i ≠ 0)
    {e : ℤ} (he : 0 ≤ e) (act : ∃ i, f i = e+2) {y : ℂ} (good : Good b y) :
    Tendsto (fun i => (test (p i) e f).eval y) atTop (𝓝 (layer f b e y / layer f b (e+2) y)) := by
  have nq := Eventually.of_forall (f := atTop) fun i => (p i).q_ne
  have leval := fun d => FusionPhysicalFrozenRows.eval g nq lim d (tendsto_const_nhds (x:=y))
  have dn := nonzero_layer (f:=f) nz good.1 good.2.2.1 (e+2)
  have one : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 1) := tendsto_const_nhds
  have l1 : Tendsto (fun i => (p i).q * ((p i).q^e*y)) atTop (𝓝 0) := by
    simpa only [zpow_add₀ (p _).q_ne, zpow_one, mul_assoc, zero_mul] using
      (positive_pow lim (by omega : 0 < 1+e)).mul_const y
  have l3 : Tendsto (fun i => (p i).q^3 * ((p i).q^e*y)) atTop (𝓝 0) := by
    have h3 (z : ℂ) : z^(3:ℤ) = z^(3:ℕ) := zpow_natCast z 3
    simpa only [zpow_add₀ (p _).q_ne, h3,
      mul_assoc, zero_mul] using (positive_pow lim (by omega : 0 < 3+e)).mul_const y
  have r := ((((one.add l1).mul ((one.sub l3).pow (2*(2*n)+1))).mul (leval e)).add
    ((((one.add l3).mul ((one.sub l1).pow (2*(2*n)+1))).mul
      (positive_pow lim (sub_pos.mpr (strict act)))).mul (leval (e+4)))).div (leval (e+2)) dn
  simp only [add_zero,sub_zero,one_pow,one_mul,zero_mul] at r
  apply r.congr'
  filter_upwards [(leval (e+2)).eventually_ne dn] with i hi
  have ht := (p i).tq ((p i).q^e*y)
  have sh (k:ℕ) : (p i).q^k*((p i).q^e*y) = (p i).q^(e+(k:ℤ))*y := by
    rw [zpow_add₀ (p i).q_ne,zpow_natCast];ring
  simp only [sh 2,sh 4,Nat.cast_ofNat, Line.baxter, leftFactor, rightFactor,
    eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X, eval_one] at ht
  have na : (Step37.FcWronskian.A n (p i).w).eval ((p i).q^(e+2)*y) ≠ 0 :=
    fun ha => hi (by simp [ha])
  simp only [Pi.div_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,test,eval_mul,eval_finsetSum,eval_C,eval_X,eval_pow, zpow_sub₀ (p i).q_ne]
  exact reduce_div _ na (zpow_ne_zero _ (p i).q_ne) (zpow_ne_zero _ (p i).q_ne)
    (zpow_ne_zero _ (p i).q_ne) ht

theorem nested
    (g : Germ atTop (fun i => (p i).q) (fun i => Step37.FcWronskian.A n (p i).w) f b)
    (lim : Tendsto (fun i => (p i).q) atTop (𝓝 0)) (nz : ∀ i, b i ≠ 0)
    {e : ℤ} (he : 0 ≤ e) : level f b (e+2) ∣ level f b e := by
  classical
  by_cases act : ∃ i, f i = e+2
  swap
  · simp [level, not_exists.mp act]
  obtain ⟨T, ht⟩ := FusionFrozenPolynomialLimit.interpolate (infinite_good b)
    (l:=atTop) (Eventually.of_forall fun i => test_deg (p i) e f)
    (fun z hz => ratio g lim nz he act hz)

  let side (d:ℤ):ℂ[X]:=C (left f b d)*X^(above f d)*level f b d
  have value (d:ℤ) (z:ℂ):(side d).eval z=layer f b d z:=by
    simp [side,ev,splitLayer]
  have same:side (e+2)*T= side e:=by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (FusionPhysicalTerminalTelescope.infinite_good b).mono
    intro z hz
    have non:=FusionPhysicalTerminalTelescope.nonzero_layer (f:=f) nz hz.1 hz.2.2.1 (e+2)
    simp only [Set.mem_ofPred_eq,eval_mul,value,ht z hz]
    field_simp [non]
  have dl:level f b (e+2)∣side e:=by
    rw [←same]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have un:left f b e≠0:=by
    apply prod_ne_zero_iff.mpr
    intro i _
    split <;> simp [nz]
  have origin:(level f b (e+2)).eval 0≠0:=by
    rw [ev];apply prod_ne_zero_iff.mpr
    intro i _
    split <;> simp [nz]
  have cop:IsCoprime (level f b (e+2)) X:=by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    by_cases h:z=0
    · subst z;exact Or.inl (by simpa only [Polynomial.coe_aeval_eq_eval] using origin)
    · exact Or.inr (by simpa using h)
  change _∣C (left f b e)*X^(above f e)*level f b e at dl
  rw [mul_assoc,((isUnit_iff_ne_zero.mpr un).map C).dvd_mul_left] at dl
  exact cop.pow_right.dvd_of_dvd_mul_left dl


end XXZ.FusionPhysicalFrozenTQ
