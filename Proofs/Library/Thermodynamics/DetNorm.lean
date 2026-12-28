import XXZ.PhaseFourDetPairing

/-! Step 65 (5), comparison of non-real orders. This uses the
divided-difference identity from Stacks Project, tag 0BWD, on
positive-real fibres and analytic continuation in η. The lower bound
requires no hypothesis on the central fibre. Equality still requires
perfectness of the pairing at the point in question. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step61.Site Arithmetic
variable {n : ℕ} {α : ℂ}

theorem order_polyC (n : ℕ) (hα : sinh α ≠ 0) :
    meromorphicOrderAt (fun z => (polyC (xxzPoly n)).eval (2*cosh z)) α =
      (((polyC (xxzPoly n)).rootMultiplicity (2*cosh α) : ℤ) : WithTop ℤ) := by
  let P := polyC (xxzPoly n)
  have ha : AnalyticAt ℂ (fun z : ℂ => 2*cosh z) α := by fun_prop
  have hd : deriv (fun z : ℂ => 2*cosh z) α ≠ 0 := by
    rw [((hasDerivAt_cosh α).const_mul (2:ℂ)).deriv]
    exact mul_ne_zero two_ne_zero hα
  change meromorphicOrderAt ((fun x => P.eval x) ∘ (fun z => 2*cosh z)) α = _
  rw [meromorphicOrderAt_comp_of_deriv_ne_zero ha hd]
  obtain ⟨Q,hQ,hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    P (Angle.poly_ne n) (2*cosh α)
  apply (meromorphicOrderAt_eq_int_iff (eval_analytic P _).meromorphicAt).mpr
  refine ⟨fun x => Q.eval x,eval_analytic Q _,fun h => hnd (Polynomial.dvd_iff_isRoot.mpr h),
    .of_forall fun x => ?_⟩
  conv_lhs => rw [hQ]
  simp [P,smul_eq_mul]

theorem Expansion.order (e : Expansion n α) (p : Projection n) (h : Pivots n α) :
    (((poly n).rootMultiplicity (2*cosh α) : ℤ) : WithTop ℤ) =
      (((polyC (xxzPoly n)).rootMultiplicity (2*cosh α) : ℤ) : WithTop ℤ) +
        meromorphicOrderAt (fun z => (e.entries p z).det) α := by
  obtain ⟨_,N,-,hn⟩ := h.operators
  obtain ⟨r,hr,he⟩ := e.continued p hn.1
  let f := fun z => (polyC (xxzPoly n)).eval (2*cosh z)
  have hf : AnalyticAt ℂ f α :=
    (eval_analytic _ _).comp (f:=fun z => 2*cosh z) (by fun_prop)
  let c := fun _ : ℂ => r
  have hc : MeromorphicAt c α := .const _ _
  have hz : meromorphicOrderAt c α = 0 := by
    rw [←WithTop.coe_zero,meromorphicOrderAt_eq_int_iff hc]
    exact ⟨c,analyticAt_const,hr,by simp⟩
  have eq := meromorphicOrderAt_congr (show (fun z => (N z).det) =ᶠ[𝓝[≠] α]
    (c * f) * (fun z => (e.entries p z).det) from he)
  rw [h.order_J hn.1,meromorphicOrderAt_mul (hc.mul hf.meromorphicAt)
    (Step22.analytic_det (e.regular p)).meromorphicAt,meromorphicOrderAt_mul hc hf.meromorphicAt,
    hz,zero_add] at eq
  exact eq.trans (congrArg (· + meromorphicOrderAt (fun z => (e.entries p z).det) α)
    (order_polyC n h.sinh_ne))

theorem Pivots.order_le (h : Pivots n α) :
    (polyC (xxzPoly n)).rootMultiplicity (2*cosh α) ≤
      (poly n).rootMultiplicity (2*cosh α) := by
  obtain ⟨e⟩ := h.expansion
  have hi := (Step22.analytic_det (e.regular (Projection.actual n))).meromorphicOrderAt_nonneg
  have hl : (((polyC (xxzPoly n)).rootMultiplicity (2*cosh α) : ℤ) : WithTop ℤ) ≤
      (((poly n).rootMultiplicity (2*cosh α) : ℤ) : WithTop ℤ) := by
    rw [e.order (Projection.actual n) h]
    exact le_add_of_nonneg_right hi
  exact_mod_cast WithTop.coe_le_coe.mp hl

theorem multiplicity_le (n : ℕ) (x : ℂ) :
    (polyC (xxzPoly n)).rootMultiplicity x ≤ (poly n).rootMultiplicity x := by
  by_cases hx : x.im = 0
  · obtain ⟨y,rfl⟩ : ∃ y : ℝ, (y:ℂ) = x := ⟨x.re,Complex.ext rfl hx.symm⟩
    rw [rootMultiplicity_eq_zero (show ¬(polyC (xxzPoly n)).IsRoot (y:ℂ) from Near.center_ne n y)]
    exact Nat.zero_le _
  obtain ⟨α,ha,rfl⟩ := Pivots.nonreal hx
  exact (Pivots.positive_re n ha).order_le

theorem trace_dvd (n : ℕ) : polyC (xxzPoly n) ∣ poly n := by
  classical
  rw [IsAlgClosed.dvd_iff_roots_le_roots (Angle.poly_ne n) (poly_nonzero n),Multiset.le_iff_count]
  intro x
  rw [count_roots,count_roots]
  exact multiplicity_le n x

theorem Expansion.matches (e : Expansion n α) (p : Projection n) (h : Pivots n α)
    (hu : (e.entries p α).det ≠ 0) :
    (poly n).rootMultiplicity (2*cosh α) =
      (polyC (xxzPoly n)).rootMultiplicity (2*cosh α) := by
  have hc := Step22.analytic_det (e.regular p)
  have hz : meromorphicOrderAt (fun z => (e.entries p z).det) α = 0 := by
    rw [←WithTop.coe_zero,meromorphicOrderAt_eq_int_iff hc.meromorphicAt]
    exact ⟨_,hc,hu,by simp⟩
  have hh := e.order p h
  rw [hz,add_zero,WithTop.coe_inj] at hh
  exact Int.ofNat_inj.mp hh

end XXZ.Step65.Det
