import XXZ.PhaseThreeAxisBranch

/-! Exterior D.6 and continuation24 R1.5. Express the spectral projection
of a simple eigenvalue f of M as the quotient polynomial
Q = charpoly M / (X - f), evaluated at M and divided by Q(f). Fixed
interpolation nodes give analyticity without choosing the other roots. -/
noncomputable section
open Polynomial Matrix Set Filter
open scoped Classical Topology
namespace XXZ.Arithmetic.Axis
open Step33 Step37 Step61.Fixed.Comparison Exterior
variable {n : ℕ} {a : ℂ}

def Entry (M : ℂ → Sq n ℂ) (a : ℂ) :=
  ∀ i j, AnalyticAt ℂ (fun z => M z i j) a

theorem Entry.mul {M N : ℂ → Sq n ℂ} (hM : Entry M a) (hN : Entry N a) :
    Entry (fun z => M z * N z) a := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hM i k).mul (hN k j)

theorem Entry.pow {M : ℂ → Sq n ℂ} (hM : Entry M a) (k : ℕ) :
    Entry (fun z => M z ^ k) a := by
  induction k with
  | zero => intro i j; simp only [pow_zero]; exact analyticAt_const
  | succ k h => simp only [pow_succ]; exact h.mul hM

theorem Entry.poly {M : ℂ → Sq n ℂ} (hM : Entry M a) (p : ℂ[X]) :
    Entry (fun z => aeval (M z) p) a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro i j
    simp only [map_add,Matrix.add_apply]
    exact (hp i j).add (hq i j)
  | monomial k c =>
    intro i j
    simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,
      one_mul,Matrix.smul_apply,smul_eq_mul]
    exact analyticAt_const.mul (hM.pow k i j)

theorem action_poly {A : Sq n ℂ} {v : Word n → ℂ} {e : ℂ}
    (hA : A *ᵥ v = e • v) (p : ℂ[X]) : (aeval A p) *ᵥ v = p.eval e • v := by
  have pow (k : ℕ) : (A ^ k) *ᵥ v = (e ^ k) • v := by
    induction k with
    | zero => simp
    | succ k h =>
      rw [pow_succ,←mulVec_mulVec,hA,mulVec_smul,h,smul_smul,pow_succ',mul_comm e]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,add_mulVec,hp,hq,eval_add,add_smul]
  | monomial k c =>
    rw [aeval_monomial,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,
      one_mul,smul_mulVec,pow,smul_smul,eval_monomial]

def quotient (A : Sq n ℂ) (e : ℂ) := A.charpoly /ₘ (X - C e)

theorem quotient_eval (A : Sq n ℂ) (e : ℂ) :
    (quotient A e).eval e = A.charpoly.derivative.eval e := by
  have h := congrArg (Polynomial.eval e)
    (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative A.charpoly e)
  simpa [quotient] using h

theorem quotient_annul {A : Sq n ℂ} {e r : ℂ}
    (h : A.charpoly.IsRoot e) (g : A.charpoly.IsRoot r) (he : e ≠ r) :
    (quotient A e).eval r = 0 := by
  have hh := congrArg (Polynomial.eval r) (mul_divByMonic_eq_iff_isRoot.mpr h)
  rw [eval_mul,eval_sub,eval_X,eval_C,show A.charpoly.eval r = 0 from g] at hh
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr he.symm)

theorem quotient_analytic {M : ℂ → Sq n ℂ} (hM : Entry M a) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f a) (hr : ∀ᶠ z in 𝓝 a, (M z).charpoly.IsRoot (f z)) :
    Entry (fun z => aeval (M z) (quotient (M z) (f z))) a ∧
      AnalyticAt ℂ (fun z => (quotient (M z) (f z)).eval (f z)) a := by
  let r (i : Fin (D n+1)) := f a + ((i.val + 1 : ℕ):ℂ)
  have inj : Function.Injective r := by
    intro i j e
    have he : i.val + 1 = j.val + 1 := by exact_mod_cast add_left_cancel e
    exact Fin.ext (Nat.succ.inj he)
  have ne (i) : r i - f a ≠ 0 := by
    simp only [r,add_sub_cancel_left]
    exact_mod_cast Nat.succ_ne_zero i.val
  let w (z : ℂ) (i) := (M z).charpoly.eval (r i) / (r i - f z)
  have hw (i) : AnalyticAt ℂ (fun z => w z i) a := by
    have h : AnalyticAt ℂ (fun z => (M z).charpoly.eval (r i)) a :=
      (analytic_char hM (r i)).comp (f:=fun z => (z,r i)) (x:=a)
        (analyticAt_id.prod analyticAt_const)
    exact h.div (analyticAt_const.sub hf) (ne i)
  have hn : ∀ᶠ z in 𝓝 a, ∀ i, r i - f z ≠ 0 :=
    eventually_all.mpr fun i => (analyticAt_const.sub hf).continuousAt.eventually_ne (ne i)
  have eq : ∀ᶠ z in 𝓝 a, quotient (M z) (f z) = Lagrange.interpolate Finset.univ r (w z) := by
    filter_upwards [hr,hn] with z hz nz
    apply Lagrange.eq_interpolate_of_eval_eq _ inj.injOn
    · refine lt_of_le_of_lt (Polynomial.degree_le_natDegree) ?_
      rw [Finset.card_univ,Fintype.card_fin,Nat.cast_lt,quotient,
        natDegree_divByMonic _ (monic_X_sub_C _),Matrix.charpoly_natDegree_eq_dim]
      exact Nat.lt_succ_of_le (Nat.sub_le _ _)
    · intro i _
      have h := congrArg (Polynomial.eval (r i)) (mul_divByMonic_eq_iff_isRoot.mpr hz)
      rw [eval_mul,eval_sub,eval_X,eval_C,mul_comm] at h
      exact (eq_div_iff (nz i)).mpr h
  constructor
  · intro i j
    have h : AnalyticAt ℂ (fun z => aeval (M z)
        (Lagrange.interpolate Finset.univ r (w z)) i j) a := by
      simp only [Lagrange.interpolate_apply,map_sum,map_mul,aeval_C,
        Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,one_mul,Matrix.sum_apply,
        Matrix.smul_apply,smul_eq_mul]
      exact Finset.analyticAt_fun_sum _ fun k _ => (hw k).mul
        (hM.poly (Lagrange.basis Finset.univ r k) i j)
    apply h.congr
    filter_upwards [eq] with z hz
    rw [hz]
  · have h : AnalyticAt ℂ (fun z => (Lagrange.interpolate Finset.univ r (w z)).eval (f z)) a := by
      simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]
      apply Finset.analyticAt_fun_sum
      intro k _
      simp_rw [←coe_aeval_eq_eval]
      exact (hw k).mul (hf.aeval_polynomial _)
    apply h.congr
    filter_upwards [eq] with z hz
    rw [hz]

def projector (A : Sq n ℂ) (e : ℂ) : Sq n ℂ :=
  ((quotient A e).eval e)⁻¹ • aeval A (quotient A e)

theorem projector_mem {A : Sq n ℂ} {x : ℂ} (h : A ∈ fcAlgebra n x) (e : ℂ) :
    projector A e ∈ fcAlgebra n x :=
  Subalgebra.smul_mem _ (Algebra.adjoin_singleton_le h
    (Polynomial.aeval_mem_adjoin_singleton _ _)) _

theorem projector_action {A : Sq n ℂ} {v : Word n → ℂ} {e r : ℂ}
    (h : A.charpoly.IsRoot e) (g : A.charpoly.IsRoot r) (he : (quotient A e).eval e ≠ 0)
    (hv : A *ᵥ v = r • v) : projector A e *ᵥ v = if e = r then v else 0 := by
  rw [projector,smul_mulVec,action_poly hv,smul_smul]
  split
  · rename_i hr
    rw [←hr,inv_mul_cancel₀ he,one_smul]
  · rename_i hr
    rw [quotient_annul h g hr,mul_zero,zero_smul]

theorem Single.project {Y : Set ℂ} {p : graph n Y} (h : Single p) {r : ℝ}
    (hr : 0 < r) (he : (proj p).val = r) (hc : IsCompact Y) (hp : IsPreconnected Y)
    (sm : ∀ z ∈ Y, ‖Complex.exp (-z)‖ < 1) (y : Y) :
    ∃ P : ℂ → Sq n ℂ, Entry P y.val ∧
      (∀ z : Y, P z.val ∈ fcAlgebra n (2*Complex.cosh z.val)) ∧
      (∀ᶠ z in 𝓝 y, ∀ u : graph n Y, proj u = z → ∀ v : Word n → ℂ,
        (∀ i, samples n z.val i *ᵥ v = u.val.2 i • v) →
        P z.val *ᵥ v = if u ∈ connectedComponent p then v else 0) := by
  obtain ⟨t,f,hf,hm,root,eq⟩ := h.branch hr he hc hp sm y
  let M (z : ℂ) := pencil n z t
  have hM : Entry M y.val := analytic_pencil n (sm _ y.property) t
  obtain ⟨hA,hq⟩ := quotient_analytic hM hf root
  have ne : (quotient (M y.val) (f y.val)).eval (f y.val) ≠ 0 := by
    rw [quotient_eval]
    exact (simple_deriv hm).2
  refine ⟨fun z => projector (M z) (f z),fun i j => (hq.inv ne).mul (hA i j),
    fun z => projector_mem (pencil_mem _ (sm _ z.property) _) _,?_⟩
  have c : Tendsto (fun z : Y => z.val) (𝓝 y) (𝓝 y.val) := continuous_subtype_val.continuousAt
  filter_upwards [eq,c.eventually root,c.eventually (hq.continuousAt.eventually_ne ne)]
    with z hz hrz hn u hu v hv
  have g := isRoot_weight u (sm _ (proj u).property) t
  rw [hu] at g
  rw [hz u hu]
  exact projector_action hrz g hn (Bethe.weighted_mulVec _ t _ _ hv)

end XXZ.Arithmetic.Axis
end
