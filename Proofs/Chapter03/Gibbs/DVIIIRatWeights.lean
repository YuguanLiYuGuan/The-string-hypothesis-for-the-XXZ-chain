import AnnalsGibbs.DVIIIRatLocal

/-! Rational balanced basis at the centre line. PhaseFourSiteStripConnected supplies the adjoint identities for a diagonal change of basis. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion.Spin (EndSpace depth opposite depth_le opposite_spec spinLift lowerIndex higherIndex reflected residue residue_trace Label residue_continuous trace_continuous)
set_option maxHeartbeats 1150000
variable {M k : ℕ} {η v : ℂ} {G H : EndSpace M} {Q : EndSpace M → ℝ}

open Step61.Site.Fusion.Spin.MetricForm (adj adj_smul adj_adj adj_mul adj_spin auxAdj weights)

variable {ε w : ℂ} {ρ : ℕ → ℝ}

structure Balance (M : ℕ) (η ε : ℂ) (ρ : ℕ → ℝ) : Prop where
  positive : ∀ k ≤ M, 0 < ρ k
  ratio : ∀ k < M, (ρ (k+1):ℂ) * p η (k+1) = ε * (ρ k:ℂ) * p η (M-k)
  sign : ε*ε=1
  real : conj ε = ε
  pure : conj η = -η

/-- The parameters used here are (z−(M+1)η)/2 and the same
expression with the initial w replaced by its complex conjugate. -/
def Mirror (M : ℕ) (η ε v w : ℂ) :=
  ∀ k ≤ M+1, conj (S η v (M+1-k)) = ε*S η w k

theorem Mirror.reverse (h : Mirror M η ε v w) (hb : Balance M η ε ρ) :
    Mirror M η ε w v := by
  intro k hk
  have he := congrArg conj (h (M+1-k) (by omega))
  rw [starRingEnd_self_apply,map_mul,hb.real,show M+1-(M+1-k)=k by omega] at he
  rw [he,←mul_assoc,hb.sign,one_mul]

theorem Mirror.scalar (h : Mirror M η ε v w) (hb : Balance M η ε ρ) :
    conj (scalar M η v) = scalar M η w := by
  have ha := h 0 (by omega)
  have hd := h (M+1) le_rfl
  simp only [Nat.sub_zero] at ha
  rw [Nat.sub_self] at hd
  have h₁ : S η v 0 = v := by simp [S]
  have h₂ : S η w 0 = w := by simp [S]
  rw [Rational.scalar,Rational.scalar,map_mul,ha,←h₁,hd,h₂,mul_mul_mul_comm,hb.sign,one_mul,mul_comm]

theorem Balance.state (h : Balance M η ε ρ) (q : Step61.Site.Fusion.Spin.State M) : 0 < weights M ρ q :=
  h.positive q.1.val (by omega)

theorem Balance.step (h : Balance M η ε ρ) (q : Step61.Site.Fusion.Spin.State M) :
    (weights M ρ (opposite q) : ℂ) * incoming η q =
      ε * (weights M ρ q : ℂ) * p η (depth q) := by
  by_cases e : depth q=0
  · simp [incoming,e,p_zero]
  rw [incoming,ite_eq_right e]
  obtain ⟨⟨k,hk⟩,b⟩ := q
  cases b <;> simp only [weights,opposite,depth,ite_true,Bool.false_eq_true,ite_false] at e ⊢
  · have hh := h.ratio (k-1) (by omega)
    rw [show k-1+1=k by omega,show M-(k-1)=M+1-k by omega] at hh
    rw [mul_assoc,hh,←mul_assoc,←mul_assoc,h.sign,one_mul]
  rw [min_eq_left (by omega : k+1 ≤ M),show M+1-(M-k)=k+1 by omega]
  exact h.ratio k (by omega)

theorem Balance.adjust (h : Balance M η ε ρ) (q : Step61.Site.Fusion.Spin.State M) :
    (weights M ρ (opposite q) : ℂ)/(weights M ρ q:ℂ) * incoming η q = ε*p η (depth q) := by
  have hn : (weights M ρ q:ℂ) ≠ 0 := ofReal_ne_zero.mpr (h.state q).ne'
  rw [div_mul_eq_mul_div,h.step,div_eq_iff hn]
  ring

theorem adj_L (h : Balance M η ε ρ) (hm : Mirror M η ε v w) :
    adj (weights M ρ) (L M η (v+η)) = ε • (-L M η (-w-M*η)) := by
  ext q r
  have hq := depth_le q
  have ha : conj (S η (v+η) (M-depth q)) = ε*S η w (depth q) := by
    rw [←hm (depth q) (by omega),show M+1-depth q=M-depth q+1 by omega,S,S,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  have hd : S η (-w-M*η) (M-depth q) = -S η w (depth q) := by
    rw [S,S,Nat.cast_sub hq];ring
  have hc : conj (incoming η q) = -incoming η q := by
    simp only [incoming,p]
    split
    · simp
    rw [map_mul,h.pure,map_natCast,mul_neg]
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

theorem adj_inverse (h : Balance M η ε ρ) (hm : Mirror M η ε v w) :
    adj (weights M ρ) (-L M η (-v-M*η)) = ε • L M η (w+η) := by
  have he := congrArg (adj (weights M ρ)) (adj_L h (hm.reverse h))
  rw [adj_adj h.state,adj_smul,h.real] at he
  rw [he,smul_smul,h.sign,one_smul]

theorem adj_action (h : Balance M η ε ρ) (hm : Mirror M η ε v w)
    (G : EndSpace M) (a b : Bool) :
    auxAdj ρ (localAction η v G a b) = localAction η w (auxAdj ρ G) b a := by
  have he := adj_mul h.state (L M η (v+η) * spinLift G) (-L M η (-v-M*η))
  rw [adj_mul h.state (L M η (v+η)) (spinLift G),adj_L h hm,adj_inverse h hm,adj_spin,mul_smul_comm,
    smul_mul_assoc,mul_smul_comm,smul_smul,h.sign,one_smul,←Matrix.mul_assoc] at he
  ext i j
  exact congrArg (fun X => X (i,b) (j,a)) he


def den (M k : ℕ) : ℝ := ∏ j ∈ range k, ((M-j:ℕ):ℝ) / ((j+1:ℕ):ℝ)

theorem balance (M : ℕ) : Balance M I 1 (den M) := by
  refine ⟨?_,?_,by simp,by simp,conj_I⟩
  · intro k hk
    apply prod_pos
    intro j hj
    have hh : 0 < M-j := by have := mem_range.mp hj; omega
    positivity
  · intro k hk
    rw [den,prod_range_succ,den,p,p,one_mul,ofReal_mul,ofReal_div,
      ofReal_natCast,ofReal_natCast]
    have hn : (((k+1:ℕ):ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp

def mid (M : ℕ) (x : ℝ) : ℂ := ((x:ℂ) - (M+1:ℂ)*I)/2

theorem mirror (M : ℕ) (x : ℝ) : Mirror M I 1 (mid M x) (mid M x) := by
  intro k hk
  rw [S,S,mid,Nat.cast_sub hk,one_mul]
  push_cast
  simp only [map_add,map_sub,map_mul,map_div₀,map_natCast,map_one,map_ofNat,conj_I,conj_ofReal]
  ring

#print axioms Mirror.reverse
#print axioms Mirror.scalar
#print axioms Balance.state
#print axioms Balance.step
#print axioms Balance.adjust
#print axioms adj_L
#print axioms adj_inverse
#print axioms adj_action
#print axioms balance
#print axioms mirror
end XXZ.AnnalsGibbs.Product.Rational
end