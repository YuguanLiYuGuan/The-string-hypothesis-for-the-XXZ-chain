import ProofLimitDegree
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! §2, 232–234. Cancelling leading coefficients. Both types of Baxter
polynomial have the form exp(-u)^r P(Y(u)) in the uncentred variable.
A decrease of k in the degree changes each shift by exp(±2kη). -/
noncomputable section
namespace XXZ.Annals55.Separate
open Polynomial Complex Filter RegularLimit
open scoped Topology
set_option maxHeartbeats 850000

def wave (r : ℕ) (Y : ℂ → ℂ) (P : ℂ[X]) (u : ℂ) := exp (-u)^r * P.eval (Y u)

def Solves (η : ℂ) (a d f Q : ℂ → ℂ) : Prop :=
  ∀ u, f u * Q u = a u * Q (u-η) + d u * Q (u+η)

def Growth (Y : ℂ → ℂ) (c : ℂ) : Prop :=
  c ≠ 0 ∧ ∀ v : ℂ, Tendsto (fun x : ℝ => exp (-x)^2 * Y (x+v)) atTop (𝓝 (c * exp v ^ 2))

theorem decay :
    Tendsto (fun x : ℝ => exp (-(x:ℂ))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ofReal_zero,ofReal_exp,ofReal_neg] using
    (continuous_ofReal.tendsto _).comp Real.tendsto_exp_neg_atTop_nhds_zero

theorem poly_lim (P : ℂ[X]) {Y : ℝ → ℂ} {c : ℂ}
    (h : Tendsto (fun x : ℝ => exp (-x)^2 * Y x) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => (exp (-x)^2)^P.natDegree * P.eval (Y x)) atTop
      (𝓝 (P.leadingCoeff * c^P.natDegree)) := by
  let n := P.natDegree
  have h₀ : Tendsto (fun x : ℝ => exp (-x)^2) atTop (𝓝 0) := by
    simpa using decay.pow 2
  have hs := tendsto_finsetSum (Finset.range (n+1))
    (fun i _ => ((h.pow i).const_mul (P.coeff i)).mul (h₀.pow (n-i)))
  have he : (∑ i ∈ Finset.range (n+1), P.coeff i * c^i * (0:ℂ)^(n-i)) =
      P.leadingCoeff * c^n := by
    rw [Finset.sum_eq_single n]
    · simp [n]
    · intro i hi hn
      have hi' := Finset.mem_range.mp hi
      rw [zero_pow (show n-i ≠ 0 by omega),mul_zero]
    · simp
  rw [he] at hs
  refine hs.congr fun x => ?_
  rw [eval_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [mul_pow,show P.natDegree = i+(n-i) from (Nat.add_sub_of_le hi').symm,pow_add]
  ring

variable {η c A D : ℂ} {a d f Y B : ℂ → ℂ} {M r : ℕ} {P R : ℂ[X]}

private theorem wave_lim (hY : Growth Y c) (P : ℂ[X]) (r : ℕ) (v : ℂ) :
    Tendsto (fun x : ℝ => (exp x^r * (exp (-x)^2)^P.natDegree) * wave r Y P (x+v)) atTop
      (𝓝 (P.leadingCoeff * c^P.natDegree * (exp (-v)^r * (exp v ^ 2)^P.natDegree))) := by
  have ht := (poly_lim P (hY.2 v)).const_mul (exp (-v)^r)
  rw [mul_pow c,show exp (-v)^r * (P.leadingCoeff * (c^P.natDegree *
      (exp v ^ 2)^P.natDegree)) = P.leadingCoeff * c^P.natDegree * (exp (-v)^r * (exp v ^ 2)^P.natDegree) by ring] at ht
  refine ht.congr fun x => ?_
  simp only [wave,neg_add,exp_add,mul_pow,exp_neg (x:ℂ),inv_pow]
  have hn := pow_ne_zero r (exp_ne_zero (x:ℂ))
  field_simp

private theorem ratio_lim (hY : Growth Y c) (hP : P ≠ 0) (r : ℕ) (v : ℂ) :
    Tendsto (fun x : ℝ => wave r Y P (x+v) / wave r Y P x) atTop
      (𝓝 (exp (-v)^r * (exp v ^ 2)^P.natDegree)) := by
  have hz : P.leadingCoeff * c^P.natDegree ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (pow_ne_zero _ hY.1)
  have ht := wave_lim hY P r 0
  simp only [add_zero,neg_zero,exp_zero,one_pow,mul_one] at ht
  have hh := (wave_lim hY P r v).div ht hz
  rw [mul_div_cancel_left₀ _ hz] at hh
  exact hh.congr fun x => mul_div_mul_left _ _
    (mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) (pow_ne_zero _ (pow_ne_zero _ (exp_ne_zero _))))

def weight (r n : ℕ) (v : ℂ) := exp (-v)^r * (exp v ^ 2)^n

private theorem transfer_lim (hY : Growth Y c)
    (ha : Tendsto (fun x : ℝ => a x / B x) atTop (𝓝 A))
    (hd : Tendsto (fun x : ℝ => d x / B x) atTop (𝓝 D))
    (hP : P ≠ 0) (hs : Solves η a d f (wave r Y P)) :
    Tendsto (fun x : ℝ => f x / B x) atTop
      (𝓝 (A * weight r P.natDegree (-η) + D * weight r P.natDegree η)) := by
  have hn : ∀ᶠ x : ℝ in atTop, wave r Y P x ≠ 0 := by
    have hh := ratio_lim hY hP r 0
    simp only [add_zero,neg_zero,exp_zero,one_pow,mul_one] at hh
    filter_upwards [hh.eventually_ne one_ne_zero] with x hx
    exact fun he => hx (by simp [he])
  refine ((ha.mul (ratio_lim hY hP r (-η))).add (hd.mul (ratio_lim hY hP r η))).congr' ?_
  filter_upwards [hn] with x hx
  rw [← sub_eq_add_neg,div_mul_div_comm,div_mul_div_comm,← add_div,← hs]
  exact mul_div_mul_right _ _ hx

private theorem weight_drop {k : ℕ} (hr : r ≤ 2*M) (hk : k ≤ M) (v : ℂ) :
    weight r (M-k) v = exp v ^ (2*M-r) / exp v ^ (2*k) := by
  rw [weight,exp_neg,inv_pow,← pow_mul,Nat.mul_sub,
    pow_sub₀ _ (exp_ne_zero _) (Nat.mul_le_mul_left 2 hk),
    pow_sub₀ _ (exp_ne_zero _) hr]
  simp only [div_eq_mul_inv]
  ring

/-- One maximal-degree solution suffices. Any second solution of
degree at most M must be proportional, even at multiple roots. -/
theorem unique (hY : Growth Y c) (hr : r ≤ 2*M)
    (ha : Tendsto (fun x : ℝ => a x / B x) atTop (𝓝 A))
    (hd : Tendsto (fun x : ℝ => d x / B x) atTop (𝓝 D))
    (hg : ∀ k, 1 ≤ k → k ≤ M →
      changes (A * exp (-η)^(2*M-r)) (D * exp η^(2*M-r)) (exp η) k)
    (hp : P ≠ 0) (hm : P.natDegree = M) (hn : R.natDegree ≤ M)
    (h₁ : Solves η a d f (wave r Y P)) (h₂ : Solves η a d f (wave r Y R)) :
    ∃ z : ℂ, R = C z * P := by
  let z := R.coeff M / P.leadingCoeff
  let S := R - C z * P
  refine ⟨z,sub_eq_zero.mp ?_⟩
  change S = 0
  by_contra hS
  have hs : S.natDegree ≤ M :=
    (natDegree_sub_le ..).trans (max_le hn ((natDegree_C_mul_le ..).trans hm.le))
  have hlt : S.natDegree < M := by
    refine lt_of_le_of_ne hs ?_
    intro he
    apply leadingCoeff_ne_zero.mpr hS
    rw [leadingCoeff,he]
    change (R - C z * P).coeff M = 0
    rw [coeff_sub,coeff_C_mul,← hm,← leadingCoeff]
    exact sub_eq_zero.mpr (by rw [hm]; exact (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hp)).symm)
  have hs' : Solves η a d f (wave r Y S) := by
    intro u
    have hx (w) : wave r Y S w = wave r Y R w - z * wave r Y P w := by
      simp only [wave,S,eval_sub,eval_mul,eval_C]
      ring
    simp only [hx]
    linear_combination h₂ u - z * h₁ u
  let k := M - S.natDegree
  have hk : 1 ≤ k := by unfold k; omega
  have hl : k ≤ M := Nat.sub_le _ _
  have ht := tendsto_nhds_unique (transfer_lim hY ha hd hp h₁) (transfer_lim hY ha hd hS hs')
  have hw (v : ℂ) : weight r M v = exp v ^ (2*M-r) := by
    simpa using weight_drop hr (Nat.zero_le M) v
  rw [hm,hw,hw,show S.natDegree = M-k by unfold k; omega,
    weight_drop hr hl,weight_drop hr hl] at ht
  apply hg k hk hl
  rw [exp_neg,inv_pow,inv_pow,div_inv_eq_mul] at ht
  rw [exp_neg,inv_pow]
  convert ht using 1
  ring

#print axioms unique
end XXZ.Annals55.Separate

