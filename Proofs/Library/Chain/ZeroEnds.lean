import Result

/-! At b=0 the left boundary reads two atoms. This gives the simple
eigenvalue on L² without an irreducibility assertion at zero. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

theorem leftEnd_atoms (z : ℝ) (F : H) :
    leftEnd 0 z F = readAtoms z (F ∘ tripleOf) := by
  let g (s : Triple) := (leftWeight 0 z s : ℂ) * F s
  have hs : Function.support g ⊆ ({base false, base true} : Set Triple) := by
    intro s h
    by_cases h₁ : s.1 = empty
    · by_cases h₂ : s.2.1 = empty
      · have hs : s = base s.2.2 := Prod.ext h₁ (Prod.ext h₂ rfl)
        rw [hs]
        cases s.2.2 <;> simp
      · exact (h (by simp [g,leftWeight,weight_zero,h₂])).elim
    · exact (h (by simp [g,leftWeight,h₁])).elim
  rw [leftEnd_apply]
  change (∫ s, g s ∂siteLaw) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {base false,base true})
    (fun s h => not_not.mp (fun ht => h (hs ht)))]
  have hne : base false ∉ ({base true} : Set Triple) := by simp [base]
  rw [← singleton_union, setIntegral_union (disjoint_singleton_left.mpr hne)
    (measurableSet_singleton _) (IntegrableOn.of_finite (finite_singleton _))
    (IntegrableOn.of_finite (finite_singleton _)),integral_singleton,integral_singleton]
  simp only [g, mass_base, leftWeight_base, measureReal_def, readAtoms, Complex.ofReal_exp]
  simp [base,tripleOf,atom]

theorem left_zero_eigen (Δ z : ℝ) (F : H) :
    leftEnd 0 z (oneStep 0 Δ z F) = (lambda 0 Δ z : ℂ) * leftEnd 0 z F := by
  have h (n : Bool) :
      oneStep 0 Δ z F (tripleOf (atom n)) = readAtoms z (F ∘ tripleOf) :=
    (at_atom (mass_base n) (oneStep_ae 0 Δ z F)).trans
      ((row_zero_site Δ z F (atom n)).trans (row_empty z (F ∘ tripleOf) (atom n) rfl))
  rw [leftEnd_atoms,leftEnd_atoms,lambda_zero]
  simp only [readAtoms,Function.comp_apply,h]
  simp [add_mul,Complex.ofReal_exp]

theorem left_zero_kernel (Δ z : ℝ) (F : H) (h : leftEnd 0 z F = 0) :
    oneStep 0 Δ z (oneStep 0 Δ z F) = 0 := by
  rw [leftEnd_atoms] at h
  have h2 := (oneStep_ae 0 Δ z (oneStep 0 Δ z F)).trans
    (row_congr 0 Δ z (oneStep_ae 0 Δ z F))
  apply Lp.ext
  filter_upwards [h2,Lp.coeFn_zero ℂ 2 siteLaw] with s hs h0
  rw [hs,h0,Pi.zero_apply]
  by_cases hl : legal s
  · let u : Site := ⟨s.1,s.2.1,s.2.2,hl⟩
    change row _ _ _ _ (tripleOf u) = 0
    have hc : row 0 Δ z F ∘ tripleOf = transferZero z (F ∘ tripleOf) :=
      funext (row_zero_site Δ z F)
    rw [row_zero_site,hc,square,h,mul_zero]
  · simp [row,link,hl]

theorem data_zero (Δ z : ℝ) : ∃ u ψ, PerronData 0 Δ z u ψ := by
  have hp (μ : ℂ) (x : H) (hx : x ≠ 0) (he : oneStep 0 Δ z x = μ • x)
      (hm : lambda 0 Δ z ≤ ‖μ‖) : leftEnd 0 z x ≠ 0 := by
    intro h
    have hz := left_zero_kernel Δ z x h
    rw [he,map_smul,he] at hz
    have hμ := norm_pos_iff.mp ((lambda_pos 0 Δ z).trans_le hm)
    exact smul_ne_zero hμ (smul_ne_zero hμ hx) hz
  obtain ⟨x,hx,he⟩ := (principal_complex 0 Δ z).1
  rw [Complex.ofReal_zero] at he
  have h0 := hp _ x hx he (by rw [Complex.norm_real]; exact Real.le_norm_self _)
  let a := (leftEnd 0 z x)⁻¹
  refine ⟨x,a • leftEnd 0 z,?_,?_,inv_mul_cancel₀ h0,?_,h0,?_⟩
  · simpa using he
  · intro y
    rw [Complex.ofReal_zero]
    change a * leftEnd 0 z (oneStep 0 Δ z y) = ↑(lambda 0 Δ z) * (a * leftEnd 0 z y)
    rw [left_zero_eigen,mul_left_comm]
  · intro μ y hy he' hm
    rw [Complex.ofReal_zero] at he'
    exact mul_ne_zero (inv_ne_zero h0) (hp μ y hy he' hm)
  · apply mul_ne_zero (inv_ne_zero h0)
    change leftEnd 0 z rightEnd ≠ 0
    rw [one_site_ends,← Complex.ofReal_one,← Complex.ofReal_add,← lambda_zero Δ]
    exact Complex.ofReal_ne_zero.mpr (lambda_pos _ _ _).ne'

theorem perron_data (b Δ z : ℝ) : ∃ u ψ, PerronData b Δ z u ψ := by
  by_cases hb : b = 0
  · subst b; exact data_zero _ _
  · exact data_of_access (access hb Δ z)

theorem perron_gap (b Δ z : ℝ) :
    ∃ (u : H) (ψ : StrongDual ℂ H), PerronData b Δ z u ψ ∧
      spectralRadius ℂ (reduced (oneStep b Δ z) (lambda b Δ z) u ψ) <
        ENNReal.ofReal (lambda b Δ z) ∧
      (∀ μ : ℂ, ∀ x : H, x ≠ 0 → oneStep b Δ z x = μ • x → lambda b Δ z ≤ ‖μ‖ →
        μ = (lambda b Δ z : ℂ) ∧ x = ψ x • u) ∧
      ∀ x y : H, x ≠ 0 → oneStep b Δ z x = (lambda b Δ z : ℂ) • x →
        oneStep b Δ z y ≠ (lambda b Δ z : ℂ) • y + x := by
  obtain ⟨u,ψ,h⟩ := perron_data b Δ z
  obtain ⟨hu,hl,hn,hp,_,_⟩ := id h
  exact ⟨u,ψ,h,reduced_gap (lambda_pos _ _ _) hu hl hn (compact_oneStep_sq _ _ _) hp,
    fun _ _ hx he hm => transfer_eigenline hu hl hn hp hx he hm,
    fun _ _ hx he hy => transfer_no_chain hl hp hx he hy⟩

theorem path_zero_value (Δ z : ℝ) (n : ℕ) :
    pathPartition 0 Δ z (n+1) =
      (Real.exp (((n+1:ℕ):ℝ) * (Real.log (lambda 0 Δ z) - z/2)) : ℂ) := by
  have h (k : ℕ) :
      leftEnd 0 z ((oneStep 0 Δ z ^ k) rightEnd) = (lambda 0 Δ z : ℂ) ^ (k+1) := by
    induction k with
    | zero => simp [one_site_ends,lambda_zero]
    | succ k ih => rw [pow_succ',mul_apply_eq_comp,left_zero_eigen,ih,← pow_succ']
  rw [pathPartition,Nat.add_sub_cancel,Complex.ofReal_zero,h,
    show ((n+1:ℕ):ℝ) * (Real.log (lambda 0 Δ z) - z/2) =
      -z*((n+1:ℕ):ℝ)/2 + ((n+1:ℕ):ℝ)*Real.log (lambda 0 Δ z) by ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_log (lambda_pos _ _ _),
    Complex.ofReal_mul, Complex.ofReal_pow]

open Filter
open scoped Topology

theorem path_pressure (b Δ z : ℝ) :
    Tendsto (fun L : ℕ => Real.log (pathPartition b Δ z L).re / L)
      atTop (𝓝 (Real.log (lambda b Δ z) - z/2)) := by
  by_cases hb : b = 0
  · subst b
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    cases L with
    | zero => exact (lt_irrefl _ hL).elim
    | succ n =>
      have hne : ((n+1:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      rw [path_zero_value, Complex.ofReal_re, Real.log_exp, mul_div_cancel_left₀ _ hne]
  · exact path_pressure_nonzero hb Δ z

end XXZ.AnnalsGibbs.Original
