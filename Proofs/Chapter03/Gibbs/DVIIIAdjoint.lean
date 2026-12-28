import AnnalsGibbs.DVIIIExchange

/-! The diagonal adjoint identities for real anisotropy in sinh coordinates. Unlike PhaseFourSiteStripConnected, the off-diagonal entries are real. The ratio uses the opposite sign. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Sine
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm
open Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 1100000
variable {M k : ℕ} {η v w : ℂ} {G : EndSpace M} {Q : EndSpace M → ℝ}

variable {R : PairMatrix M M} {ρ : ℕ → ℝ} {ε : ℂ}

structure Weights (M : ℕ) (η ε : ℂ) (ρ : ℕ → ℝ) : Prop where
  positive : ∀ k ≤ M, 0 < ρ k
  ratio : ∀ k < M, (ρ (k+1):ℂ) * p η (k+1) = -ε * (ρ k:ℂ) * p η (M-k)
  sign : ε*ε=1
  real : conj ε = ε
  fixed : conj η = η

theorem reverse_mirror (h : Mirror M η ε v w) (hb : Weights M η ε ρ) :
    Mirror M η ε w v := by
  intro k hk
  have he := congrArg conj (h (M+1-k) (by omega))
  rw [starRingEnd_self_apply,map_mul,hb.real,show M+1-(M+1-k)=k by omega] at he
  rw [he,←mul_assoc,hb.sign,one_mul]

theorem mirror_scalar (h : Mirror M η ε v w) (hb : Weights M η ε ρ) :
    conj (Spin.scalar M η v) = Spin.scalar M η w := by
  have ha := h 0 (by omega)
  have hd := h (M+1) le_rfl
  simp only [Nat.sub_zero] at ha
  rw [Nat.sub_self] at hd
  have h₁ : S η v 0 = sinh v := by simp [S]
  have h₂ : S η w 0 = sinh w := by simp [S]
  rw [Spin.scalar,Spin.scalar,map_mul,ha,←h₁,hd,h₂,mul_mul_mul_comm,hb.sign,one_mul,mul_comm]

theorem Weights.state (h : Weights M η ε ρ) (q : Spin.State M) : 0 < weights M ρ q :=
  h.positive q.1.val (by omega)

theorem Weights.step (h : Weights M η ε ρ) (q : Spin.State M) :
    (weights M ρ (opposite q) : ℂ) * incoming η q =
      -ε * (weights M ρ q : ℂ) * p η (depth q) := by
  by_cases e : depth q=0
  · simp [incoming,e,p_zero]
  rw [incoming,ite_eq_right e]
  obtain ⟨⟨k,hk⟩,b⟩ := q
  cases b <;> simp only [weights,opposite,depth,ite_true,Bool.false_eq_true,ite_false] at e ⊢
  · have hh := h.ratio (k-1) (by omega)
    rw [show k-1+1=k by omega,show M-(k-1)=M+1-k by omega] at hh
    rw [mul_assoc,hh,←mul_assoc,←mul_assoc,neg_mul_neg,h.sign,one_mul]
  rw [min_eq_left (by omega : k+1 ≤ M),show M+1-(M-k)=k+1 by omega]
  exact h.ratio k (by omega)

theorem Weights.adjust (h : Weights M η ε ρ) (q : Spin.State M) :
    (weights M ρ (opposite q) : ℂ)/(weights M ρ q:ℂ) * incoming η q = -ε*p η (depth q) := by
  have hn : (weights M ρ q:ℂ) ≠ 0 := ofReal_ne_zero.mpr (h.state q).ne'
  rw [div_mul_eq_mul_div,h.step,div_eq_iff hn]
  ring

set_option maxHeartbeats 480000 in
theorem adj_L (h : Weights M η ε ρ) (hm : Mirror M η ε v w) :
    adj (weights M ρ) (L M η (v+η)) = ε • (-L M η (-w-M*η)) := by
  ext q r
  have hq := depth_le q
  have ha : conj (S η (v+η) (M-depth q)) = ε*S η w (depth q) := by
    rw [←hm (depth q) (by omega),show M+1-depth q=M-depth q+1 by omega,s_succ]
    rw [S,show v+η+((M-depth q:ℕ):ℂ)*η = v+((M-depth q:ℕ):ℂ)*η+η by ring]
  have hd : S η (-w-M*η) (M-depth q) = -S η w (depth q) := by
    rw [S,S,Nat.cast_sub hq,←sinh_neg];congr 1;ring
  have hc : conj (incoming η q) = incoming η q := by
    simp only [incoming,p]
    split
    · simp
    rw [←sinh_conj,map_mul,h.fixed,map_natCast]
  have hn : (weights M ρ q:ℂ) ≠ 0 := ofReal_ne_zero.mpr (h.state q).ne'
  have he :
      (weights M ρ r : ℂ)/(weights M ρ q:ℂ) *
        conj (S η (v+η) (M-depth r) * (if r=q then 1 else 0)) =
      ε * (S η w (depth q) * (if q=r then 1 else 0)) := by
    by_cases e : r=q
    · subst r
      simp [ha,hn]
    simp [e,Ne.symm e]
  have hf :
      (weights M ρ r : ℂ)/(weights M ρ q:ℂ) *
        conj (incoming η q * (if opposite q=r then 1 else 0)) =
      -(ε * (p η (depth q) * (if opposite q=r then 1 else 0))) := by
    by_cases e : opposite q=r
    · subst r
      simp [hc,h.adjust q]
    simp [e]
  simp only [adj,L,Matrix.of_apply,Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul]
  rw [incoming_eq η q r,map_add,mul_add,he,hf,hd]
  ring

theorem adj_inverse (h : Weights M η ε ρ) (hm : Mirror M η ε v w) :
    adj (weights M ρ) (-L M η (-v-M*η)) = ε • L M η (w+η) := by
  have he := congrArg (adj (weights M ρ)) (Sine.adj_L h (reverse_mirror hm h))
  rw [adj_adj h.state,adj_smul,h.real] at he
  rw [he,smul_smul,h.sign,one_smul]

theorem adj_action (h : Weights M η ε ρ) (hm : Mirror M η ε v w)
    (G : EndSpace M) (a b : Bool) :
    auxAdj ρ (localAction η v G a b) = localAction η w (auxAdj ρ G) b a := by
  have he := adj_mul h.state (L M η (v+η) * spinLift G) (-L M η (-v-M*η))
  rw [adj_mul h.state (L M η (v+η)) (spinLift G),Sine.adj_L h hm,Sine.adj_inverse h hm,adj_spin,mul_smul_comm,
    smul_mul_assoc,mul_smul_comm,smul_smul,h.sign,one_smul,←Matrix.mul_assoc] at he
  ext i j
  exact congrArg (fun X => X (i,b) (j,a)) he

theorem action_sum (hb : Weights M η ε ρ) (hm : Mirror M η ε v w) (hu : IsUnit R)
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
    rw [liftR_mul,liftR_mul,liftR_mul,trace_liftR,←mirror_scalar hm hb,mul_conj,normSq_eq_norm_sq]
  simp only [Sine.adj_action hb hm]
  refine he.trans ?_
  rw [factor,ofReal_mul,ofReal_ofNat,pairing]
  ring

theorem conservation (hb : Weights M η ε ρ) (hm : Mirror M η ε v w)
    (hu : IsUnit (matrix M M η (v-w))) (hs : sinh η ≠ 0) (hw : Shifts η w) :
    Conservation η v (form ρ (matrix M M η (v-w))) where
  sum G := by
    have he := Sine.lift_exchange (v:=v+η) (w:=w+η) M M hs hw.next
    rw [add_sub_add_right_eq_sub] at he
    have hn : scalar M η w ≠ 0 := hw.scalar_ne M
    simp only [form,←Finset.sum_div,←Complex.re_sum]
    rw [Sine.action_sum hb hm hu he hn,re_ofReal_mul,mul_div_assoc]
  split := form_split hu hb.positive

#print axioms reverse_mirror
#print axioms mirror_scalar
#print axioms Weights.state
#print axioms Weights.step
#print axioms Weights.adjust
#print axioms adj_L
#print axioms adj_inverse
#print axioms adj_action
#print axioms action_sum
#print axioms conservation
end XXZ.AnnalsGibbs.Product.Sine
end