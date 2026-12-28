import AnnalsGibbs.DVIIIRecovery

/-! RLL and the scalar-flip identity from PhaseFourSiteStripPartial/Tensor/Cyclic/Form, with explicit shifted factors and positive real part of the anisotropy. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Sine
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm
open Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 1100000
variable {M k : ℕ} {η v w : ℂ} {G : EndSpace M} {Q : EndSpace M → ℝ}

open Function

theorem Shifts.start (h : Shifts η v) : sinh v ≠ 0 := by simpa [S] using h 0

theorem Shifts.next (h : Shifts η v) : Shifts η (v+η) := by
  intro k
  rw [S,add_right_comm,←s_succ]
  exact h _

theorem shifted (h : 0 < η.re) (hv : 0 < v.re) : Shifts η v := by
  intro k
  apply sinh_off
  simp only [add_re,mul_re,natCast_re,natCast_im,zero_mul,sub_zero]
  positivity

variable {N i j : ℕ} {c : ℂ} {F₀ : Triple M N} {f : Space (Fin N)}

theorem second (h : Represents c F₀ f) (η : ℂ) (hw : Shifts η w) :
    Represents (commonFactor η w N / sinh w * c) (onB η w F₀)
      (freshPass η (ascending η w) (List.ofFn id) f) := by
  intro a i x
  let F : Aux Unit := fun k y => c * F₀ (y ()) (i,clip N k)
  have hf (b : Bool) (y : Fin N → Bool) : f b i.val y = F (Bethe.numberDown y) (fun _ => b) := by
    rw [h b i]
    change _ = c * F₀ b (i,clip N (down y).val)
    rw [clip_val]
  have he := fresh_full η w f F i.val hf a x
  have hz := hw.start
  apply mul_left_cancel₀ hz
  rw [he,show Bethe.numberDown x = (down x).val by rfl,Spin.collapse,onB,←mul_assoc,
    ←mul_assoc,mul_div_cancel₀ _ hz,mul_assoc (commonFactor η w N) c]
  congr 1
  simp only [F,clip_val,mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem exchange_identity (hs : sinh η ≠ 0) (hw : Shifts η w)
    (v : ℂ) (G : Triple M N) :
    onAB η (v-w) (onA η v (onB η w G)) = onB η w (onA η v (onAB η (v-w) G)) := by
  have h := Represents.initial G
  have ha := (((second h η hw).first η v).both hs (v-w))
  have hb := (second ((h.both hs (v-w)).first η v) η hw)
  have hc : commonFactor η w N ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    exact fun i _ => hw i
  exact ha.unique hb (mul_ne_zero (div_ne_zero hc (hw.start)) one_ne_zero)
    (move_all M η v (descending η (v-w)) (ascending η w) (by intro i;unfold descending ascending;ring)
      _ (List.nodup_ofFn.mpr Function.injective_id) _)

theorem lift_exchange {η v w : ℂ} (M N : ℕ) (hs : sinh η ≠ 0) (hw : Shifts η w) :
    liftR (matrix M N η (v-w)) * liftA N (L M η v) * liftB M (L N η w) =
      liftB M (L N η w) * liftA N (L M η v) * liftR (matrix M N η (v-w)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro F
  let G : Triple M N := fun b q => F (b,q)
  have hA (F : Wide M N → ℂ) (q : Wide M N) :
      (liftA N (L M η v) *ᵥ F) q = onA η v (fun b q => F (b,q)) q.1 q.2 :=
    liftA_apply _ _ _
  have hB (F : Wide M N → ℂ) (q : Wide M N) :
      (liftB M (L N η w) *ᵥ F) q = onB η w (fun b q => F (b,q)) q.1 q.2 :=
    liftB_apply _ _ _
  have hR (F : Wide M N → ℂ) (q : Wide M N) :
      (liftR (matrix M N η (v-w)) *ᵥ F) q = onAB η (v-w) (fun b q => F (b,q)) q.1 q.2 := by
    rw [liftR_apply,matrix,LinearMap.toMatrix'_mulVec]
    rfl
  funext q
  simp only [←mulVec_mulVec,hA,hB,hR]
  exact congrFun (congrFun (Sine.exchange_identity hs hw v G) q.1) q.2

variable {D : Module.End ℂ (Pairs M M)}

structure Vanish (η : ℂ) (D : Module.End ℂ (Pairs M M)) : Prop where
  vacuum : D (Exchange.basis M 0 0) = 0
  next : ∀ G, D G = 0 → ∀ v : ℂ, 0 < v.re → D (raising η v G) = 0

theorem Vanish.equation (h : Vanish η D) (hi : i ≤ M) (hj : j ≤ M)
    (he : D (Exchange.basis M i j) = 0) (hv : 0 < v.re) :
    (p η (j+1) * S η v (M-i)) • D (Exchange.basis M i (j+1)) +
      (p η (i+1) * S η v j) • D (Exchange.basis M (i+1) j) = 0 := by
  rw [←map_smul,←map_smul,←map_add,←raising_basis η v hi hj]
  exact h.next _ he v hv

theorem Vanish.axis (h : Vanish η D) (hp : Regular M η) (ht : 0 < η.re)
    (hi : i ≤ M) : D (Exchange.basis M i 0) = 0 := by
  induction i with
  | zero => exact h.vacuum
  | succ i ih =>
    have hv := ih (by omega)
    have ha := h.equation (by omega) (by omega) hv (v:=1) (by simp)
    have hb := h.equation (by omega) (by omega) hv (v:=1+η) (by simpa using add_pos (show (0:ℝ)<1 by norm_num) ht)
    have hd : S η 1 (M-i)*S η (1+η) 0 - S η (1+η) (M-i)*S η 1 0 =
        p η (M-i) * sinh η := by
      have hr := difference (1+((M-i:ℕ):ℂ)*η) 1 η
      rw [add_sub_cancel_left,show 1+((M-i:ℕ):ℂ)*η+η=1+η+((M-i:ℕ):ℂ)*η by ring] at hr
      simpa [p,S] using hr
    have hn : p η (i+1) * (p η (M-i)*sinh η) ≠ 0 :=
      mul_ne_zero (hp _ (by omega) (by omega)) (mul_ne_zero (hp _ (by omega) (by omega))
        (by simpa [p] using hp 1 (by omega) (by omega)))
    funext q
    have ha' := congrFun ha q
    have hb' := congrFun hb q
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at ha' hb' ⊢
    apply mul_left_cancel₀ hn
    rw [←hd]
    linear_combination S η 1 (M-i) * hb' - S η (1+η) (M-i) * ha'

theorem Vanish.all (h : Vanish η D) (hp : Regular M η) (ht : 0 < η.re)
    (hj : j ≤ M) (i : ℕ) : D (Exchange.basis M i j) = 0 := by
  induction j generalizing i with
  | zero =>
    by_cases he : i ≤ M
    · exact h.axis hp ht he
    have hz : Exchange.basis M i 0 = 0 := by
      funext q
      simp [Exchange.basis,show q.1.val ≠ i by omega]
    rw [hz,map_zero]
  | succ j ih =>
    by_cases he : i ≤ M
    · have hd := h.equation he (by omega : j ≤ M) (ih (by omega) i) (v:=1) (by simp)
      rw [ih (by omega) (i+1),smul_zero,add_zero] at hd
      exact (smul_eq_zero.mp hd).resolve_left
        (mul_ne_zero (hp _ (by omega) (by omega)) (shifted ht (by simp : 0 < (1:ℂ).re) _))
    have hz : Exchange.basis M i (j+1) = 0 := by
      funext q
      simp [Exchange.basis,show q.1.val ≠ i by omega]
    rw [hz,map_zero]

theorem Vanish.zero (h : Vanish η D) (hp : Regular M η) (ht : 0 < η.re) : D = 0 := by
  apply LinearMap.pi_ext
  intro i z
  have he : Pi.single i z = z • Exchange.basis M i.1.val i.2.val := by
    funext q
    simp [Pi.single_apply,Exchange.basis,Prod.ext_iff,Fin.ext_iff]
  rw [he,map_smul,h.all hp ht (by omega),smul_zero]
  rfl


theorem exchange_raises (hs : sinh η ≠ 0) (ht : 0 < η.re)
    (hc : exchange M M η 0 (Exchange.basis M 0 0) = c • Exchange.swap M (Exchange.basis M 0 0)) :
    Vanish η (exchange M M η 0 - c • Exchange.swap M) where
  vacuum := sub_eq_zero.mpr hc
  next G h v hv := by
    change exchange M M η 0 G - c • Exchange.swap M G = 0 at h
    have he : onAB η 0 (input G) = input (c • Exchange.swap M G) := by
      funext b
      cases b <;> simp [onAB,input,sub_eq_zero.mp h]
    have hx := Sine.exchange_identity hs (shifted ht hv) v (input G)
    rw [sub_self,he] at hx
    change exchange M M η 0 (raising η v G) - c • Exchange.swap M (raising η v G) = 0
    apply sub_eq_zero.mpr
    funext q
    have hd := congrFun (congrFun hx false) q
    change exchange M M η 0 (raising η v G) q = _ at hd
    rw [hd]
    simp only [raising,onA,onB,Exchange.swap,LinearMap.coe_mk,AddHom.coe_mk,input,Pi.smul_apply,
      smul_eq_mul,Pi.zero_apply,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,
      mul_zero,sum_const_zero,add_zero,mul_sum,mul_add]
    refine congrArg₂ (·+·) ?_ ?_ <;>
      refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_) <;> ring

theorem exchange_zero (hp : Regular M η) (ht : 0 < η.re) :
    ∃ c : ℂ, c ≠ 0 ∧ exchange M M η 0 = c • Exchange.swap M := by
  obtain ⟨c,hc,he⟩ := exchange_vacuum hp
  have hs : sinh η ≠ 0 := by simpa [p] using hp 1 (by omega) (by omega)
  exact ⟨c,hc,sub_eq_zero.mp ((Sine.exchange_raises hs ht he).zero hp ht)⟩

theorem exchange_both (hp : Regular M η) (ht : 0 < η.re) (G : EndSpace M) :
    matrix M M η 0 * auxA M G = auxB M G * matrix M M η 0 := by
  obtain ⟨c,_,he⟩ := Sine.exchange_zero hp ht
  apply Matrix.ext_iff_mulVec.mpr
  intro F
  rw [←mulVec_mulVec,←mulVec_mulVec,matrix,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,he]
  funext q
  simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,Exchange.swap,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  simp [auxA,auxB,Finset.mul_sum,mul_left_comm]

variable {ρ : ℕ → ℝ}
theorem pairing_center (hp : Regular M η) (ht : 0 < η.re) (hu : IsUnit (matrix M M η 0))
    (G H : EndSpace M) :
    pairing (matrix M M η 0) G H = ((M:ℂ)+1)*(G*H).trace := by
  rw [pairing,Matrix.mul_assoc (auxB M G) _ (auxA _ _),Sine.exchange_both hp ht,
    ←Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),Matrix.mul_one,
    auxB_mul,auxB_trace]

theorem form_center (hp : Regular M η) (ht : 0 < η.re) (hu : IsUnit (matrix M M η 0))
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
  rw [form,Sine.pairing_center hp ht hu,hd,re_ofReal_mul]
  exact div_nonneg (mul_nonneg (by positivity) he) (by positivity)

#print axioms Shifts.start
#print axioms Shifts.next
#print axioms shifted
#print axioms second
#print axioms exchange_identity
#print axioms lift_exchange
#print axioms Vanish.equation
#print axioms Vanish.axis
#print axioms Vanish.all
#print axioms Vanish.zero
#print axioms exchange_raises
#print axioms exchange_zero
#print axioms exchange_both
#print axioms pairing_center
#print axioms form_center
end XXZ.AnnalsGibbs.Product.Sine
end