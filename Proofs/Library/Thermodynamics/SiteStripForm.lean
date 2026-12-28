import XXZ.PhaseFourSiteStripTensor

/-! Step 69 §§4–5. In the original basis the real quadratic
form is Re tr(X_B^† R X_A R⁻¹)/(M+1). -/
noncomputable section
open Complex Matrix Finset
open scoped ComplexConjugate
namespace XXZ.Step61.Site.Fusion.Spin.MetricForm
open Exchange
variable {M : ℕ} {η ε v w : ℂ} {ρ : ℕ → ℝ} {R : PairMatrix M M}

def form (ρ : ℕ → ℝ) (R : PairMatrix M M) (G : EndSpace M) :=
  (pairing R (auxAdj ρ G) G).re / ((M:ℝ)+1)

theorem auxA_scalar (N : ℕ) (c : ℂ) (X : EndSpace M) :
    auxA N (c • X) = c • auxA N X := by
  ext i j
  by_cases h : i.2=j.2 <;> simp [auxA,h]

theorem auxB_scalar (N : ℕ) (c : ℂ) (X : EndSpace M) :
    auxB N (c • X) = c • auxB N X := by
  ext i j
  by_cases h : i.1=j.1 <;> simp [auxB,h]

theorem form_smul (ρ : ℕ → ℝ) (R : PairMatrix M M) (c : ℂ) (G : EndSpace M) :
    form ρ R (c • G) = ‖c‖^2 * form ρ R G := by
  rw [form,form,pairing,pairing,auxAdj,auxAdj,adj_smul,auxA_scalar,auxB_scalar]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,trace_smul,smul_eq_mul]
  rw [mul_conj]
  rw [normSq_eq_norm_sq,re_ofReal_mul,mul_div_assoc]

theorem auxA_trace (N : ℕ) (G : EndSpace M) :
    (auxA N G).trace = ((N:ℂ)+1)*G.trace := by
  simp [Matrix.trace,Matrix.diag,auxA,Fintype.sum_prod_type,Finset.mul_sum]

theorem auxB_trace (N : ℕ) (G : EndSpace M) :
    (auxB N G).trace = ((N:ℂ)+1)*G.trace := by
  simp [Matrix.trace,Matrix.diag,auxB,Fintype.sum_prod_type]

theorem auxA_sub (G : EndSpace M) (c : ℂ) :
    auxA M (G-c • 1) = auxA M G - c • 1 := by
  ext i j
  by_cases h : i.2=j.2 <;> simp [auxA,Matrix.one_apply,Prod.ext_iff,h]

theorem auxB_sub (G : EndSpace M) (c : ℂ) :
    auxB M (G-c • 1) = auxB M G - c • 1 := by
  ext i j
  by_cases h : i.1=j.1 <;> simp [auxB,Matrix.one_apply,Prod.ext_iff,h]

theorem auxAdj_sub (hp : ∀ j ≤ M, 0 < ρ j) (G : EndSpace M) (c : ℂ) :
    auxAdj ρ (G-c • 1) = auxAdj ρ G - conj c • 1 := by
  ext i j
  have hn : (ρ i.val:ℂ) ≠ 0 := ofReal_ne_zero.mpr (hp _ (by omega)).ne'
  by_cases h : i=j
  · subst j
    simp [auxAdj,adj,hn]
  simp [auxAdj,adj,Matrix.one_apply,h,Ne.symm h]

theorem auxAdj_trace (hp : ∀ j ≤ M, 0 < ρ j) (G : EndSpace M) :
    (auxAdj ρ G).trace = conj G.trace := by
  simp only [Matrix.trace,Matrix.diag,map_sum,auxAdj,adj,Matrix.of_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [div_self (ofReal_ne_zero.mpr (hp i.val (by omega)).ne'),one_mul]

theorem pairing_split (hu : IsUnit R) (hp : ∀ j ≤ M, 0 < ρ j) (G : EndSpace M) :
    pairing R (auxAdj ρ (residue G)) (residue G) =
      pairing R (auxAdj ρ G) G - (‖G.trace‖^2:ℝ) := by
  have ht : (residue G).trace = 0 := by
    rw [residue,trace_sub,trace_smul,trace_one,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
      smul_eq_mul,div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero M),sub_self]
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  let b := G.trace/((M:ℂ)+1)
  have h₁ : (R * auxA M (residue G) * R⁻¹).trace = 0 := by
    rw [trace_mul_cycle,Matrix.nonsing_inv_mul _ hd,Matrix.one_mul,auxA_trace,ht,mul_zero]
  have h₂ : (auxB M (auxAdj ρ G) * R * R⁻¹).trace = ((M:ℂ)+1)*conj G.trace := by
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hd,Matrix.mul_one,auxB_trace,auxAdj_trace hp]
  have ha : auxAdj ρ (residue G) = auxAdj ρ G - conj b • 1 := auxAdj_sub hp G b
  rw [pairing,pairing,ha,auxB_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.sub_mul,trace_sub,
    smul_mul_assoc,Matrix.one_mul,smul_mul_assoc,smul_mul_assoc,trace_smul,h₁,smul_zero,sub_zero,
    residue,auxA_sub,Matrix.mul_sub,Matrix.sub_mul,trace_sub,mul_smul_comm,Matrix.mul_one,
    smul_mul_assoc,trace_smul,h₂,smul_eq_mul,←mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero M),mul_conj,normSq_eq_norm_sq]

theorem form_split (hu : IsUnit R) (hp : ∀ j ≤ M, 0 < ρ j) (G : EndSpace M) :
    form ρ R (residue G) = form ρ R G - ‖G.trace‖^2/((M:ℝ)+1) := by
  rw [form,form,pairing_split hu hp,sub_re,ofReal_re,sub_div]

theorem action_sum (hb : Balance M η ε ρ) (hm : Mirror M η ε v w) (hu : IsUnit R)
    (h : liftR R * liftA M (L M η (v+η)) * liftB M (L M η (w+η)) =
      liftB M (L M η (w+η)) * liftA M (L M η (v+η)) * liftR R)
    (hw : scalar M η w ≠ 0) (G : EndSpace M) :
    (∑ i : Label, pairing R (auxAdj ρ (localAction η v G i.1 i.2)) (localAction η v G i.1 i.2)) =
      (factor M η v : ℂ) * pairing R (auxAdj ρ G) G := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hr : liftR R⁻¹ * liftR R = 1 := by
    rw [liftR_mul,Matrix.nonsing_inv_mul _ hd,liftR_one]
  have hg (x : ℂ) : liftB M (-L M η (-x-M*η)) * liftB M (L M η (x+η)) =
      scalar M η x • 1 := by rw [liftB_mul,scalar_eq,liftB_scalar]
  have hf (x : ℂ) : liftA M (-L M η (-x-M*η)) * liftA M (L M η (x+η)) =
      scalar M η x • 1 := by rw [liftA_mul,scalar_eq,liftA_scalar]
  have he := cancel_trace h hr (hg w) (hf v) hw
    (liftA_auxB _ (auxAdj ρ G)) (liftB_auxA _ G)
  conv_lhs at he =>
    rw [←liftB_spin,←liftA_spin,liftB_mul,liftB_mul,liftA_mul,liftA_mul,
      Matrix.mul_assoc _ (liftA _ _) _,physical_sum]
  conv_rhs at he =>
    rw [liftR_mul,liftR_mul,liftR_mul,trace_liftR,←hm.scalar hb,mul_conj,normSq_eq_norm_sq]
  simp only [adj_action hb hm]
  refine he.trans ?_
  rw [factor,ofReal_mul,ofReal_ofNat,pairing]
  ring

theorem conservation (hb : Balance M η ε ρ) (hm : Mirror M η ε v w)
    (hu : IsUnit (matrix M M η (v-w))) (hs : sinh η ≠ 0) (hi : η.re=0) (hw : w.re≠0) :
    Conservation η v (form ρ (matrix M M η (v-w))) where
  sum G := by
    have he := lift_exchange (v:=v+η) (w:=w+η) M M hs hi (by simp [hi,hw])
    rw [add_sub_add_right_eq_sub] at he
    have hn : scalar M η w ≠ 0 := mul_ne_zero (sinh_off (by simp [hi,hw])) (sinh_off hw)
    simp only [form,←Finset.sum_div,←Complex.re_sum]
    rw [action_sum hb hm hu he hn,re_ofReal_mul,mul_div_assoc]
  split := form_split hu hb.positive

end XXZ.Step61.Site.Fusion.Spin.MetricForm
end

/-! On the center line exchange is a scalar times the flip.
The form reduces to a sum of squared moduli in the weighted basis. -/
noncomputable section
open Complex Matrix Finset
open scoped ComplexConjugate Matrix.Norms.Operator
namespace XXZ.Step61.Site.Fusion.Spin.MetricForm
open Exchange
variable {M : ℕ} {η ε : ℂ} {ρ : ℕ → ℝ} {R : PairMatrix M M}

theorem exchange_both (hp : Regular M η) (ht : η.re=0) (G : EndSpace M) :
    matrix M M η 0 * auxA M G = auxB M G * matrix M M η 0 := by
  obtain ⟨c,_,he⟩ := exchange_zero hp ht
  apply Matrix.ext_iff_mulVec.mpr
  intro F
  rw [←mulVec_mulVec,←mulVec_mulVec,matrix,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,he]
  funext q
  simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,Exchange.swap,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  simp [auxA,auxB,Finset.mul_sum,mul_left_comm]

theorem auxB_mul (G H : EndSpace M) :
    auxB M G * auxB M H = auxB M (G*H) := by
  ext q r
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  by_cases e : q.1=r.1 <;> simp [auxB,e,Matrix.mul_apply]

theorem pairing_center (hp : Regular M η) (ht : η.re=0) (hu : IsUnit (matrix M M η 0))
    (G H : EndSpace M) :
    pairing (matrix M M η 0) G H = ((M:ℂ)+1)*(G*H).trace := by
  rw [pairing,Matrix.mul_assoc (auxB M G) _ (auxA _ _),exchange_both hp ht,
    ←Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),Matrix.mul_one,
    auxB_mul,auxB_trace]

theorem form_center (hp : Regular M η) (ht : η.re=0) (hu : IsUnit (matrix M M η 0))
    (hρ : ∀ j ≤ M, 0 < ρ j) (G : EndSpace M) : 0 ≤ form ρ (matrix M M η 0) G := by
  have he : 0 ≤ (auxAdj ρ G * G).trace.re := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,auxAdj,adj,Matrix.of_apply,Complex.re_sum]
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    rw [mul_assoc,mul_comm (conj _),mul_conj,←ofReal_div,←ofReal_mul,ofReal_re]
    exact mul_nonneg (div_nonneg (hρ j.val (by omega)).le (hρ i.val (by omega)).le)
      (normSq_nonneg _)
  have hd : ((M:ℂ)+1) = ((M+1:ℝ):ℂ) := by push_cast;rfl
  rw [form,pairing_center hp ht hu,hd,re_ofReal_mul]
  exact div_nonneg (mul_nonneg (by positivity) he) (by positivity)

variable {T : Type} [TopologicalSpace T] {α r : T → ℂ}

theorem pass_continuous (M : ℕ) (hα : Continuous α) (hr : Continuous r) (a : List (Fin M))
    (f : Aux (Fin M)) (k : ℕ) (x : Fin M → Bool) :
    Continuous (fun t => pass M (α t) (descending (α t) (r t)) a f k x) := by
  induction a generalizing k x with
  | nil => exact continuous_const
  | cons i a ih =>
    simp only [pass,gate,descending]
    by_cases e : x i = true
    · simp only [ite_eq_left e]
      by_cases h : k < M <;> simp only [h,ite_false,ite_true] <;> fun_prop
    simp only [ite_eq_right e]
    by_cases h : 0 < k <;> simp only [h,ite_false,ite_true] <;> fun_prop

theorem matrix_continuous (M : ℕ) (hα : Continuous α) (hr : Continuous r) :
    Continuous (fun t => matrix M M (α t) (r t)) := by
  apply continuous_matrix
  intro i j
  simp only [matrix,LinearMap.toMatrix'_apply,exchange,LinearMap.coe_mk,AddHom.coe_mk,swapPass]
  exact pass_continuous M hα hr _ _ _ _

theorem form_continuous {B : T → PairMatrix M M} {d : T → ℕ → ℝ} (hr : Continuous B)
    (hd : ∀ k ≤ M, Continuous (fun t => d t k)) (hb : ∀ t, IsUnit (B t))
    (hp : ∀ t, ∀ k ≤ M, 0 < d t k) :
    Continuous (fun p : T × EndSpace M => form (d p.1) (B p.1) p.2) := by
  have hi : Continuous (fun t => (B t)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    refine ContinuousAt.comp (f:=B) (g:=Inv.inv) ?_ hr.continuousAt
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp (hb t)).ne_zero
  have ha : Continuous (fun p : T × EndSpace M => auxA M p.2) := by
    apply continuous_matrix
    intro i j
    by_cases h : i.2=j.2 <;> simp only [auxA,Matrix.of_apply,h,ite_true,ite_false] <;> fun_prop
  have hx : Continuous (fun p : T × EndSpace M => auxB M (auxAdj (d p.1) p.2)) := by
    apply continuous_matrix
    intro i j
    by_cases h : i.1=j.1
    · simp only [auxB,Matrix.of_apply,ite_eq_left h,auxAdj,adj]
      have he (k : Fin (M+1)) : Continuous (fun p : T × EndSpace M => (d p.1 k.val : ℂ)) :=
        Complex.continuous_ofReal.comp ((hd k.val (by omega)).comp continuous_fst)
      exact ((he j.2).div (he i.2)
        (fun p => ofReal_ne_zero.mpr (hp p.1 i.2.val (by omega)).ne')).mul
          (continuous_star.comp (continuous_snd.matrix_elem j.2 i.2))
    simp only [auxB,Matrix.of_apply,ite_eq_right h]
    exact continuous_const
  exact (Complex.continuous_re.comp ((((hx.mul (hr.comp continuous_fst)).mul ha).mul
    (hi.comp continuous_fst)).matrix_trace)).div_const _

end XXZ.Step61.Site.Fusion.Spin.MetricForm
end

/-! Step 69 §§4–5 and step 70 §1.1. The form built from R and
its inverse is positive along any connected set containing a point
on the center line and satisfying the explicit nonvanishing conditions.
Strict contraction then holds on a neighborhood, uniformly over matrices. -/
noncomputable section
open Complex Matrix Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Fusion.Spin.MetricForm
open Exchange
variable {M : ℕ} {T : Type} [TopologicalSpace T]
  {α v w : T → ℂ} {ρ : T → ℕ → ℝ} {ε : ℂ}

def normForm (M : ℕ) (α v w : T → ℂ) (ρ : T → ℕ → ℝ) (t : T) :=
  form (ρ t) (matrix M M (α t) (v t-w t))

structure Strip (M : ℕ) (α v w : T → ℂ) (ε : ℂ) (ρ : T → ℕ → ℝ) : Prop where
  angle : Continuous α
  first : Continuous v
  second : Continuous w
  weights : ∀ j ≤ M, Continuous fun t => ρ t j
  regular : ∀ t, Regular M (α t)
  pure : ∀ t, (α t).re=0
  first_ne : ∀ t, (v t).re≠0
  second_ne : ∀ t, (w t).re≠0
  balance : ∀ t, Balance M (α t) ε (ρ t)
  mirror : ∀ t, Mirror M (α t) ε (v t) (w t)
  plus : ∀ t (j : Fin M), sinh (v t-w t + M * α t - j.val * α t) ≠ 0
  minus : ∀ t (j : Fin M), sinh (v t-w t - (j.val+1:ℂ)*α t) ≠ 0

namespace Strip
variable (h : Strip M α v w ε ρ)

include h

theorem nonzero (t : T) : sinh (α t) ≠ 0 := by
  simpa [p] using h.regular t 1 (by omega) (by omega)

theorem unit (t : T) : IsUnit (matrix M M (α t) (v t-w t)) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro G H he
  rw [matrix,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at he
  exact (exchange_bijective (h.nonzero t) (h.plus t) (h.minus t)).1 he

set_option maxHeartbeats 650000 in
theorem continuous : Continuous (fun p : T × EndSpace M => normForm M α v w ρ p.1 p.2) :=
  form_continuous (B:=fun t => matrix M M (α t) (v t - w t)) (d:=ρ)
    (matrix_continuous M h.angle (h.first.sub h.second)) h.weights
    h.unit (fun t => (h.balance t).positive)

theorem identity (t : T) : Conservation (α t) (v t) (normForm M α v w ρ t) :=
  conservation (h.balance t) (h.mirror t) (h.unit t) (h.nonzero t) (h.pure t) (h.second_ne t)

theorem nonnegative [PreconnectedSpace T] (s : T) (hs : v s=w s)
    (t : T) : ∀ G, 0 ≤ normForm M α v w ρ t G := by
  refine Conservation.propagate h.identity h.regular h.pure h.first_ne h.continuous
    (fun t => form_smul _ _) s ?_ t
  have hu := h.unit s
  rw [hs,sub_self] at hu
  intro G
  rw [normForm,hs,sub_self]
  exact form_center (h.regular s) (h.pure s) hu (h.balance s).positive G

theorem positive [PreconnectedSpace T] (s : T) (hs : v s=w s) (t : T)
    {G : EndSpace M} (hg : G ≠ 0) : 0 < normForm M α v w ρ t G :=
  (h.identity t).positive (h.regular t) (h.pure t) (h.first_ne t)
    (h.nonnegative s hs t) hg

theorem contraction [PreconnectedSpace T] (s : T) (hs : v s=w s) (t : T) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ u in 𝓝 t, ∀ G : EndSpace M, G.trace=0 →
      paths (α u) (v u) (normForm M α v w ρ u) (3*M) G ≤
        r*(factor M (α u) (v u) ^ (3*M)*normForm M α v w ρ u G) :=
  (h.identity t).near (h.regular t) (h.pure t) (h.first_ne t)
    (h.nonnegative s hs t) h.angle h.first h.continuous (fun _ => form_smul _ _)

end Strip
end XXZ.Step61.Site.Fusion.Spin.MetricForm
end

