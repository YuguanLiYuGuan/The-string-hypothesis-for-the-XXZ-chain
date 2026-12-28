import ProofSeparatePolynomial
import AnnalsGibbs.OpEqPolynomial

/-! §2, 226–234. Coefficient limits for both shifted TQ equations.
The elementary hyperbolic limits are the corresponding local steps
of ProofLimitLeading, separated here before summing the two terms. -/
noncomputable section
namespace XXZ.Annals55.Separate
open Polynomial Complex Filter RegularLimit
open AnnalsGibbs.Q.Generic.ABA.Open
open scoped Topology
set_option maxHeartbeats 850000

private theorem s_lim (a : ℂ) :
    Tendsto (fun x : ℝ => sinh (x+a) * exp (-x)) atTop (𝓝 (exp a / 2)) := by
  have he : Tendsto (fun x : ℝ => (exp a - exp (-a)*exp (-x)*exp (-x))/2) atTop
      (𝓝 (exp a / 2)) := by
    simpa using (tendsto_const_nhds (x := exp a) |>.sub
      ((decay.const_mul (exp (-a))).mul decay)).div_const 2
  refine he.congr fun x => ?_
  rw [sinh,neg_add,exp_add,exp_add,exp_neg (x : ℂ)]
  field_simp

private theorem c_lim (a : ℂ) :
    Tendsto (fun x : ℝ => cosh (x+a) * exp (-x)) atTop (𝓝 (exp a / 2)) := by
  have he : Tendsto (fun x : ℝ => (exp a + exp (-a)*exp (-x)*exp (-x))/2) atTop
      (𝓝 (exp a / 2)) := by
    simpa using (tendsto_const_nhds (x := exp a) |>.add
      ((decay.const_mul (exp (-a))).mul decay)).div_const 2
  refine he.congr fun x => ?_
  rw [cosh,neg_add,exp_add,exp_add,exp_neg (x : ℂ)]
  field_simp

private theorem ratio (a d : ℂ) :
    Tendsto (fun x : ℝ => sinh ((x:ℂ)+d+a) / sinh ((x:ℂ)+a)) atTop (𝓝 (exp d)) := by
  have h := (s_lim (d+a)).div (s_lim a) (div_ne_zero (exp_ne_zero _) two_ne_zero)
  rw [exp_add d a, show exp d * exp a / 2 / (exp a / 2) = exp d by field_simp] at h
  exact h.congr fun x => by
    dsimp
    rw [mul_div_mul_right _ _ (exp_ne_zero _), add_assoc]

variable {L M : ℕ}

private theorem sites_lim (v : Fin M → ℂ) (d : ℂ) :
    Tendsto (fun x : ℝ => sites v (x+d) / sites v x) atTop (𝓝 (exp d ^ M)) := by
  simpa only [sites,sub_eq_add_neg,Finset.prod_div_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin] using
    tendsto_finsetProd (Finset.univ : Finset (Fin M)) (fun i _ => ratio (-v i) d)

private theorem double_ratio (a d : ℂ) :
    Tendsto (fun x : ℝ => sinh ((x:ℂ)+x+d+a) / sinh ((x:ℂ)+x+a)) atTop
      (𝓝 (exp d)) := by
  simpa only [Function.comp_def,ofReal_add] using
    (ratio a d).comp (show Tendsto (fun x : ℝ => x+x) atTop atTop from tendsto_id.atTop_add_atTop tendsto_id)

private theorem bulk_lim (v : Fin L → ℂ) (d : ℂ) :
    Tendsto (fun x : ℝ => bulk v (x+d) / bulk v x) atTop (𝓝 (exp d ^ (2*L))) := by
  simpa only [bulk,sub_eq_add_neg,div_mul_div_comm,Finset.prod_div_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,← sq,pow_mul] using
    tendsto_finsetProd (Finset.univ : Finset (Fin L))
      (fun i _ => (ratio (-v i) d).mul (ratio (v i) d))

private theorem b_lim (p a : ℂ) :
    Tendsto (fun x : ℝ => b p (x+a) * exp (-x)) atTop (𝓝 ((1+p)*exp a / 2)) := by
  have he := (c_lim a).add ((s_lim a).const_mul p)
  rw [show exp a / 2 + p * (exp a / 2) = (1+p)*exp a/2 by ring] at he
  simpa only [b,add_mul,mul_assoc] using he

private theorem plus_lim (p q : ℂ) :
    Tendsto (fun x : ℝ => ends p q x * exp (-x)^2) atTop (𝓝 (boundaryCoeff p q)) := by
  have h := (b_lim p 0).mul (b_lim q 0)
  simp only [add_zero,exp_zero,mul_one] at h
  rw [show (1+p)/2*((1+q)/2) = boundaryCoeff p q by unfold boundaryCoeff; ring] at h
  exact h.congr fun x => by dsimp [ends]; ring

private theorem minus_lim (p q η : ℂ) :
    Tendsto (fun x : ℝ => ends p q (-x-η) * exp (-x)^2) atTop
      (𝓝 (boundaryCoeff (-p) (-q) * exp η ^ 2)) := by
  have h := (b_lim (-p) η).mul (b_lim (-q) η)
  rw [show (1+ -p)*exp η/2*((1+ -q)*exp η/2) = boundaryCoeff (-p) (-q) * exp η ^ 2 by
    unfold boundaryCoeff; ring] at h
  refine h.congr fun x => ?_
  dsimp only [ends,b]
  rw [show -(x:ℂ)-η = -((x:ℂ)+η) by ring,cosh_neg,sinh_neg]
  ring

def perY (u : ℂ) := exp u ^ 2
def opY (η u : ℂ) := sinh (u + η/2)^2

theorem per_growth : Growth perY 1 := by
  refine ⟨one_ne_zero,fun v => ?_⟩
  have he (x : ℝ) : exp (-x)^2 * perY (x+v) = 1 * exp v ^ 2 := by
    rw [perY,exp_add,exp_neg]
    field_simp
  simp only [he]
  exact tendsto_const_nhds

theorem op_growth (η : ℂ) : Growth (opY η) ((exp (η/2)/2)^2) := by
  refine ⟨pow_ne_zero _ (div_ne_zero (exp_ne_zero _) two_ne_zero),fun v => ?_⟩
  have h := (s_lim (v+η/2)).pow 2
  rw [exp_add v,show (exp v * exp (η/2)/2)^2 = (exp (η/2)/2)^2 * exp v ^ 2 by ring] at h
  exact h.congr fun x => by simp only [opY,add_assoc,mul_pow,mul_comm]

variable {η z p q : ℂ} {θ : Fin L → ℂ} {P R : ℂ[X]} {f g : ℂ → ℂ}

def perA (θ : Fin L → ℂ) (η u : ℂ) := sites θ (u+η)
def perD (θ : Fin L → ℂ) (z u : ℂ) := z * sites θ u
def opA (θ : Fin L → ℂ) (η p q u : ℂ) := r η u * ends p q u * bulk θ (u+η)
def opD (θ : Fin L → ℂ) (η p q u : ℂ) := sinh (u+u) * ends p q (-u-η) * bulk θ u
def divisor (θ : Fin L → ℂ) (η u : ℂ) := t η u * bulk θ u * exp η * exp (u+u)

private theorem opA_lim (θ : Fin L → ℂ) (η p q : ℂ) :
    Tendsto (fun x : ℝ => opA θ η p q x / divisor θ η x) atTop
      (𝓝 (boundaryCoeff p q * exp η ^ (2*L))) := by
  have hr : Tendsto (fun x : ℝ => r η x / t η x) atTop (𝓝 (exp η)) :=
    double_ratio η η
  have h := (((hr.mul (plus_lim p q)).mul (bulk_lim θ η))).div_const (exp η)
  rw [mul_assoc, mul_div_cancel_left₀ _ (exp_ne_zero _)] at h
  refine h.congr fun x => ?_
  simp only [opA,divisor,div_eq_mul_inv,mul_inv_rev,exp_add,exp_neg]
  ring

private theorem opD_lim (θ : Fin L → ℂ) (η p q : ℂ) :
    Tendsto (fun x : ℝ => opD θ η p q x / divisor θ η x) atTop
      (𝓝 (boundaryCoeff (-p) (-q))) := by
  have hs : Tendsto (fun x : ℝ => sinh (x+x : ℂ) / t η x) atTop (𝓝 ((exp η)⁻¹)) := by
    simpa only [add_assoc,neg_add_cancel,add_zero,exp_neg,t] using! double_ratio η (-η)
  have h := (hs.mul (minus_lim p q η)).div_const (exp η)
  have he : (exp η)⁻¹ * (boundaryCoeff (-p) (-q) * exp η ^ 2) / exp η =
      boundaryCoeff (-p) (-q) := by field_simp
  rw [he] at h
  refine h.congr' ?_
  have hn : ∀ᶠ x : ℝ in atTop, bulk θ x ≠ 0 := by
    filter_upwards [(bulk_lim θ η).eventually_ne (pow_ne_zero _ (exp_ne_zero _))] with x hx
    exact fun he' => hx (by simp [he'])
  filter_upwards [hn] with x hx
  simp only [opD,divisor,div_eq_mul_inv,mul_inv_rev,exp_add,exp_neg]
  field_simp

def PerGood (L M : ℕ) (η z : ℂ) :=
  ∀ k, 1 ≤ k → k ≤ M →
    changes (exp η ^ (L-M)) (z * exp η ^ M) (exp η) k

def OpGood (L M : ℕ) (η p q : ℂ) :=
  ∀ k, 1 ≤ k → k ≤ M →
    changes (boundaryCoeff p q * exp η ^ (2*(L-M)))
      (boundaryCoeff (-p) (-q) * exp η ^ (2*M)) (exp η) k

theorem generic (L M : ℕ) :
    ∃ p : MvPolynomial (Fin 4) ℂ, p ≠ 0 ∧ ∀ η z g h : ℂ,
      MvPolynomial.eval ![exp η,z,g,h] p ≠ 0 → PerGood L M η z ∧ OpGood L M η g h := by
  obtain ⟨p,hp,hg⟩ := degree_changes L M
  refine ⟨p,hp,fun η z g h he => ?_⟩
  have hc := hg ![exp η,z,g,h] he
  exact ⟨fun k hk hm => (hc k hk hm).1,fun k hk hm => (hc k hk hm).2⟩

theorem per_unique (hM : M ≤ L) (hg : PerGood L M η z)
    (hp : P ≠ 0) (hm : P.natDegree = M) (hn : R.natDegree ≤ M)
    (h₁ : Solves η (perA θ η) (perD θ z) f (wave M perY P))
    (h₂ : Solves η (perA θ η) (perD θ z) f (wave M perY R)) :
    ∃ w : ℂ, R = C w * P := by
  have hd : Tendsto (fun x : ℝ => perD θ z x / sites θ x) atTop (𝓝 z) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(sites_lim θ η).eventually_ne (pow_ne_zero _ (exp_ne_zero _))] with x hx
    have he : sites θ x ≠ 0 := fun he => hx (by simp [he])
    exact (mul_div_cancel_right₀ z he).symm
  have ha : Tendsto (fun x : ℝ => perA θ η x / sites θ x) atTop (𝓝 (exp η ^ L)) :=
    sites_lim θ η
  refine unique (M := M) (r := M) (a := perA θ η) (d := perD θ z) (B := sites θ)
    per_growth (by omega) ha hd ?_ hp hm hn h₁ h₂
  rw [show 2*M-M=M by omega,exp_neg,inv_pow,← pow_sub₀ _ (exp_ne_zero _) hM]
  exact hg

theorem op_unique (hM : M ≤ L) (hg : OpGood L M η p q)
    (hp : P ≠ 0) (hm : P.natDegree = M) (hn : R.natDegree ≤ M)
    (h₁ : Solves η (opA θ η p q) (opD θ η p q) f (wave 0 (opY η) P))
    (h₂ : Solves η (opA θ η p q) (opD θ η p q) f (wave 0 (opY η) R)) :
    ∃ w : ℂ, R = C w * P := by
  refine unique (op_growth η) (Nat.zero_le _) (opA_lim θ η p q) (opD_lim θ η p q)
    ?_ hp hm hn h₁ h₂
  rw [Nat.sub_zero,exp_neg,inv_pow,mul_assoc,
    ← pow_sub₀ _ (exp_ne_zero _) (Nat.mul_le_mul_left 2 hM),← Nat.mul_sub]
  exact hg

#print axioms generic
#print axioms per_unique
#print axioms op_unique
end XXZ.Annals55.Separate

