import XXZ.PhaseThreeRadiusGraph

/-! The total sign in StepElevenRadiusBound.restrict_wideNineEleven.
Use the integral polynomial identity at the real anchor, and keep the
normalization of the negative endpoint throughout the complex disk. -/
noncomputable section
open Polynomial Matrix Complex Finset
namespace XXZ.Arithmetic.Exterior
open Step33 Step61.Fixed.Comparison

variable {n : ℕ} {η q : ℂ} {Y : Set ℂ} {P : ℂ[X]}

theorem symmetric_coeff (n : ℕ) (hq : q ≠ 0) (h : ‖q‖ < 1)
    (j : ℕ) (hj : j ≤ 2*n) :
    normalizedBaxter n q (2*n-j) = normalizedBaxter n q j := by
  let D (k : ℕ) := cofactor n k (2*n) • cleared n k
  have ev {x : ℂ} (hx : x ≠ 0) (sm : ‖x‖ < 1) (k : ℕ) (hk : k ≤ 2*n) :
      specializeC x (D k) =
        numericC x (denominator n (2*n)) • normalizedBaxter n x k := by
    have e := congrArg (numericC x) (cofactor_mul (n:=n) hk)
    rw [map_mul] at e
    unfold D
    rw [specializeC_smul,normalizedBaxter_map _ _ hx sm,smul_smul,e]
  have eq : D (2*n-j) = D j := by
    apply specializeC_ext
    intro a ha
    rw [ev (exp_ne_zero _) (norm_exp_small ha) _ (by omega),
      ev (exp_ne_zero _) (norm_exp_small ha) _ hj,(normalized_full n ha).2.1 j hj]
  apply smul_right_injective _ (denominator_ne_complex n (2*n) hq h)
  dsimp only
  rw [← ev hq h _ (by omega),← ev hq h _ hj,eq]

theorem value_complex (n : ℕ) (sm : ‖exp (-η)‖ < 1) (y : ℂ) :
    value n η y = A n (exp (-η)) y := by
  rw [value_sum n sm,A,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rcases min_choice j.val (2*n-j.val) with e|e
  · rw [e]
  · rw [e,symmetric_coeff n (exp_ne_zero _) sm _ (by omega)]

theorem total_square (n : ℕ) (sm : ‖exp (-η)‖ < 1) :
    (((exp (-η))^n)⁻¹ • value n η (-exp (-η)))^2 =
      (4:ℂ)^(2*n) • (1 : Sq n ℂ) := by
  let q := exp (-η)
  have nq := exp_ne_zero (-η)
  have hn : numericC q (globalDen n) ≠ 0 := by
    rw [globalDen,map_mul,map_pow,numericC_X]
    exact mul_ne_zero (pow_ne_zero _ nq) (denominator_ne_complex _ _ nq sm)
  have hc : numericC q (C ((4:ℤ)^(2*n))) = (4:ℂ)^(2*n) := by
    rw [numericC,coe_eval₂RingHom,eval₂_C]
    simp
  have he := congrArg (specializeC q) (endpoint_square n)
  rw [map_pow, globalDen_specialize _ nq sm, _root_.smul_pow,
    specializeC_smul,map_one,map_mul,map_pow,hc,←smul_smul] at he
  rw [value_complex n sm]
  exact smul_right_injective _ (pow_ne_zero 2 hn) he

def totalValue (n : ℕ) (η : ℂ) (P : ℂ[X]) := ((exp (-η))^n)⁻¹ * P.eval (-exp (-η))

theorem PhysicalLine.total (p : PhysicalLine n η P) (sm : ‖exp (-η)‖ < 1) :
    totalValue n η P ^ 2 = (4:ℂ)^(2*n) := by
  obtain ⟨v,_,hv,_,_,_,_,he⟩ := p
  apply smul_left_injective ℂ hv
  have h := congrArg (fun M : Sq n ℂ => M *ᵥ v) (total_square n sm)
  rw [sq,←mulVec_mulVec] at h
  have h₁ : (((exp (-η))^n)⁻¹ • value n η (-exp (-η))) *ᵥ v =
      totalValue n η P • v := by rw [smul_mulVec,he,smul_smul,totalValue]
  rw [h₁,mulVec_smul,h₁,smul_smul,←sq,smul_mulVec,one_mulVec] at h
  exact h

theorem total_connected (sm : ∀ z ∈ Y, ‖exp (-z)‖ < 1) (x y : graph n Y)
    (same : y ∈ connectedComponent x) :
    totalValue n x.val.1.val (recover n x.val.2) =
    totalValue n y.val.1.val (recover n y.val.2) := by
  let u (p : graph n Y) := exp (-p.val.1.val)
  let f (p : graph n Y) := totalValue n p.val.1.val (recover n p.val.2)
  have cu : Continuous u := by unfold u; fun_prop
  have cf : Continuous f := by
    change Continuous (fun p : graph n Y => ((u p)^n)⁻¹ * (recover n p.val.2).eval (-u p))
    apply Continuous.mul ((cu.pow n).inv₀ (fun _ => pow_ne_zero _ (exp_ne_zero _)))
    simp only [recover,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]
    apply continuous_finsetSum
    intro i _
    exact Continuous.mul (by fun_prop) ((Polynomial.continuous _).comp cu.neg)
  have cs : Set.EqOn (f ^ 2) ((fun _ => (4:ℂ)^n)^2) (connectedComponent x) := by
    intro a _
    simp only [Pi.pow_apply,f]
    rw [PhysicalLine.total a.property (sm _ a.val.1.property),←pow_mul,mul_comm n]
  rcases isPreconnected_connectedComponent.eq_or_eq_neg_of_sq_eq cf.continuousOn
    continuousOn_const cs (fun _ => pow_ne_zero n (by norm_num : (4:ℂ) ≠ 0)) with h|h
  · exact (h mem_connectedComponent).trans (h same).symm
  · exact (h mem_connectedComponent).trans (h same).symm

theorem total_equal (sm : ∀ z ∈ Y, ‖exp (-z)‖ < 1) (ha : η ∈ Y)
    {P Q : ℂ[X]} (p : PhysicalLine n η P) (q : PhysicalLine n η Q)
    (same : connectedComponent (atChar ha p) = connectedComponent (atChar ha q)) :
    totalValue n η P = totalValue n η Q := by
  have h := total_connected sm (atChar ha p) (atChar ha q)
    (by rw [same];exact mem_connectedComponent)
  simpa only [atChar, encoded p, encoded q] using h

end XXZ.Arithmetic.Exterior
