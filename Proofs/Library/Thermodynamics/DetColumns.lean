import XXZ.PhaseFourDetRational

/-! Step 55 §2 and step 65 (1) on the positive spectral ray. Keep the
first component as a factor in the second equality, so no value of Q
is divided out at a particular rapidity. -/
noncomputable section
open Complex Matrix
namespace XXZ.Step65.Det.Ray
open Step33 Step37 Step37.FcWronskian Step61.Fixed.Comparison
variable {n : ℕ} {η : ℝ} {x : Index n → ℂ} {e : ℕ → ℂ}

def p (x : Index n → ℂ) (η u : ℂ) := (Q n x).eval (s (u+η/2))
def r (x : Index n → ℂ) (η u : ℂ) :=
  (T n x).eval (s (u+η/2)) + μ η u * p x η u
def pm (x : Index n → ℂ) (η u : ℂ) := (Q n x).eval (s (u-η/2))
def rm (x : Index n → ℂ) (η u : ℂ) :=
  (T n x).eval (s (u-η/2)) - μ η u * pm x η u
def pp (x : Index n → ℂ) (η u : ℂ) := (Q n x).eval (s (u+3*η/2))
def rr (x : Index n → ℂ) (η u : ℂ) :=
  E η u * ((T n x).eval (s (u+3*η/2)) + μ η u * pp x η u) +
  2 * (E η u * μ η (u+η)) * pp x η u

def TQ (x : Index n → ℂ) (η : ℝ) (e : ℕ → ℂ) : Prop :=
  ∀ u : FcParameter, row n e η u.val * p x η u.val =
    pm x η u.val + t η u.val ^ (2*(2*n)+1) * E η u.val * pp x η u.val

private theorem normalize (K : ℕ) (a b c d f g τ U V Z : ℂ) (ha : a ≠ 0) (hc : c ≠ 0)
    (h : τ * (g * f^K) * U = 2*a*c*a^K*V + 2*b*d*b^K*Z) :
    g/(2*a*c) * ((f/a)^K*τ) * U = V + (b/a)^(K+1) * (d/c) * Z := by
  rw [div_pow,pow_succ,div_pow]
  field_simp
  linear_combination h

theorem tq (hη : 0 < η) {v : Word n → ℂ} (hv : v ≠ 0)
    (he : ∀ k, (transferCoeff n k).map (Series.eval (2*cosh η)) *ᵥ v = e k • v)
    {τ : FcParameter → ℂ} (ht : ∀ u : FcParameter,
      Step60.Fusion.T n η u.val *ᵥ v = τ u • v)
    (hs : SolvesOnRay n η τ (Q n x)) : TQ x η e := by
  intro u
  have h := hs u
  simp only [Step60.Fusion.normDen,Step60.Fusion.numeratorA,Step60.Fusion.numeratorD,
    Step60.Fusion.sitePower,Pi.zero_apply,s,sinh_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sub_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul] at h
  rw [row,scalar_A hη hv he ht]
  exact normalize (2*(2*n)) _ _ _ _ _ _ _ _ _ _ (sn_add hη u) (cn u.val) h

theorem wronskian (hη : 0 < η) (hx : site n (cosh η) x = Polynomial.X^(2*n))
    {u : ℝ} (hu : 0 < u) :
    pm x η u * r x η u - rm x η u * p x η u =
      2 * μ η u * s u ^ (2*n) := by
  have hn : s (u+(η:ℂ)/2) ≠ s ((u:ℂ)-(η:ℂ)/2) := by
    apply sub_ne_zero.mp
    rw [first]
    exact mul_ne_zero (sn hη) (mul_ne_zero (mul_ne_zero two_ne_zero (sn hu)) (cn u))
  have h := site_eval_rapidity n x u η hn
  rw [hx,Polynomial.eval_pow,Polynomial.eval_X] at h
  have hd : (1+s u) * (2 * μ η u) = s (u+(η:ℂ)/2) - s ((u:ℂ)-(η:ℂ)/2) := by
    rw [(shifts η u (cn u)).1,(shifts η u (cn u)).2]
    ring
  let b := (T n x).eval (s (u+(η:ℂ)/2)) * pm x η u -
    (T n x).eval (s ((u:ℂ)-(η:ℂ)/2)) * p x η u
  have hk : 2 * μ η u * (1+s u) *
      (b / (s (u+(η:ℂ)/2) - s ((u:ℂ)-(η:ℂ)/2))) = b := by
    rw [mul_comm (2 * μ η u),hd,mul_div_cancel₀ _ (sub_ne_zero.mpr hn)]
  unfold b pm p at hk
  unfold r rm p pm
  linear_combination -2 * μ η u * h - hk

theorem shifted (hη : 0 < η) (hx : site n (cosh η) x = Polynomial.X^(2*n))
    (u : FcParameter) :
    p x η u.val * rr x η u.val - r x η u.val * (E η u.val * pp x η u.val) =
      E η u.val * (2 * μ η ((u.val:ℂ)+η) * s ((u.val:ℂ)+η) ^ (2*n)) := by
  have h := wronskian hη hx (add_pos u.property hη)
  unfold rr r pp p
  unfold r rm p pm at h
  rw [ofReal_add,show (u.val:ℂ)+η+(η:ℂ)/2 = u.val+3*(η:ℂ)/2 by ring,
    show (u.val:ℂ)+η-(η:ℂ)/2 = u.val+(η:ℂ)/2 by ring] at h
  linear_combination E η u.val * h

theorem second (hη : 0 < η) (hx : site n (cosh η) x = Polynomial.X^(2*n))
    (h : TQ x η e) (u : FcParameter) :
    p x η u.val * (rm x η u.val - row n e η u.val * r x η u.val) =
      -(t η u.val ^ (2*(2*n)+1)) * p x η u.val * rr x η u.val := by
  have hc := cn u.val
  have ha := sn_add hη u
  have hd : cosh ((u.val:ℂ)+η) ≠ 0 := by rw [←ofReal_add]; exact cn _
  have he : 2 * μ η u.val * s u.val ^ (2*n) =
      t η u.val ^ (2*(2*n)+1) *
      (E η u.val * (2 * μ η ((u.val:ℂ)+η) * s ((u.val:ℂ)+η) ^ (2*n))) := by
    simp only [t,μ,s,E,pow_succ,div_pow]
    field_simp
    rw [←pow_mul,←pow_mul]
  linear_combination -(wronskian hη hx u.property) - r x η u.val * (h u)
    + t η u.val ^ (2*(2*n)+1) * (shifted hη hx u) - he

end XXZ.Step65.Det.Ray
