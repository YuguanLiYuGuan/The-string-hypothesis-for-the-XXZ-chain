import StringsIX.RatDifferentGrowth

/-! No finite polynomial relation over meromorphic germs. Equality of
germs throughout means equality on a punctured neighborhood of zero.
This is stated for representatives, so no quotient ring is required. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {n i : ℕ} {A : ℕ → ℂ → ℂ}

def PowerIndependent (E : ℂ → ℂ) : Prop :=
  ∀ (n : ℕ) (A : ℕ → ℂ → ℂ), (∀ i < n, MeromorphicAt (A i) 0) →
    (∀ᶠ z in 𝓝[≠] (0:ℂ), ∑ i ∈ range n, A i z * E z ^ i = 0) →
    ∀ i < n, ∀ᶠ z in 𝓝[≠] (0:ℂ), A i z = 0

theorem lower_power (ha : a ≠ 0) (hf : Tendsto (fun z => z * f z) (𝓝[≠] 0) (𝓝 (2*a)))
    (hg : MeromorphicAt g 0) (hi : i < n) :
    Tendsto (fun t => g (ray a t) * exp (f (ray a t)) ^ i / exp (f (ray a t)) ^ n)
      atTop (𝓝 0) := by
  have h := (negligible ha hf hg).mul
    ((negligible ha hf (MeromorphicAt.const 1 0)).pow (n-i-1))
  rw [zero_mul] at h
  refine h.congr fun t => ?_
  have he (w : ℂ) : w ^ n = w ^ i * (w * w ^ (n-i-1)) := by
    rw [← pow_succ',← pow_add,show i+(n-i-1+1) = n by omega]
  rw [he (exp (f (ray a t))),div_pow,one_pow]
  field_simp

theorem leading_zero (ha : a ≠ 0)
    (hf : Tendsto (fun z => z * f z) (𝓝[≠] 0) (𝓝 (2*a)))
    (hA : ∀ i < n+1, MeromorphicAt (A i) 0)
    (hp : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∑ i ∈ range (n+1), A i z * exp (f z) ^ i = 0) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), A n z = 0 := by
  have hn := hA n (by omega)
  rcases hn.eventually_eq_zero_or_eventually_ne_zero with hz | hz
  · exact hz
  have h := tendsto_finsetSum (range n) fun i hi =>
    lower_power ha hf ((hA i (by have := mem_range.mp hi; omega)).div hn) (mem_range.mp hi)
  rw [Finset.sum_const_zero] at h
  have he : Tendsto (fun _ : ℝ => (-1:ℂ)) atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [(ray_zero ha).eventually hp,(ray_zero ha).eventually hz] with t h₁ h₂
    rw [sum_range_succ] at h₁
    simp only [Pi.div_apply,div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [show (∑ i ∈ range n, A i (ray a t) * exp (f (ray a t)) ^ i) =
      -(A n (ray a t) * exp (f (ray a t)) ^ n) from eq_neg_of_add_eq_zero_left h₁]
    field_simp
  exact False.elim (neg_ne_zero.mpr one_ne_zero (tendsto_nhds_unique tendsto_const_nhds he))

theorem power_independent (hc : c ≠ 0)
    (hf : Tendsto (fun z => z * f z) (𝓝[≠] 0) (𝓝 c)) :
    PowerIndependent (fun z => exp (f z)) := by
  have ha : c/2 ≠ 0 := div_ne_zero hc two_ne_zero
  have hf' : Tendsto (fun z => z * f z) (𝓝[≠] 0) (𝓝 (2*(c/2))) := by
    rw [show 2*(c/2) = c by ring]; exact hf
  intro n A hA hp
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have ht := leading_zero ha hf' hA hp
    intro i hi
    by_cases h : i=n
    · subst i; exact ht
    refine ih (fun j hj => hA j (by omega)) ?_ i (by omega)
    filter_upwards [hp,ht] with z h₁ h₂
    simpa only [sum_range_succ,h₂,zero_mul,add_zero] using h₁

theorem exponential_difference (hb : b ≠ 0) (hc : c ≠ 0)
    (hf : Tendsto (fun z => z * f z) (𝓝[≠] 0) (𝓝 c))
    (hg : Tendsto (fun z => z * g z) (𝓝[≠] 0) (𝓝 (-c))) :
    PowerIndependent (fun z => exp (b * (f z - g z))) := by
  have h : c - -c ≠ 0 := by rw [sub_neg_eq_add,← two_mul]; exact mul_ne_zero two_ne_zero hc
  apply power_independent (f:=fun z => b * (f z - g z)) (mul_ne_zero hb h)
  exact ((hf.sub hg).const_mul b).congr fun z => by ring

#print axioms XXZ.AnnalsGibbs.Distinct.lower_power
#print axioms XXZ.AnnalsGibbs.Distinct.leading_zero
#print axioms XXZ.AnnalsGibbs.Distinct.power_independent
#print axioms XXZ.AnnalsGibbs.Distinct.exponential_difference
end XXZ.AnnalsGibbs.Distinct
end
