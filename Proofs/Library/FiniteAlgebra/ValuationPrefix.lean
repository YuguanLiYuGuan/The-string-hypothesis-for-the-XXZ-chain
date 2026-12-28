import XXZ.PhaseThreeValuation

/-! Step 42, (2)–(4). Fixed shell orders are read from the actual
determinant by the smallest order as u varies. Choosing the smallest
order implements the generic-u convention without picking a root labelling. -/
noncomputable section
open Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step42
open Step37 Step33

def specialized (n h : ℕ) (u q : ℂ) :=
  ((transferPoly n).map (tr_ev (q+q⁻¹) (q*(1-u*q^h)))).det

def orders (n h : ℕ) : Set ℕ :=
  {t | ∃ (u : ℂ) (p : ℂ[X]), p ≠ 0 ∧ p.natTrailingDegree = t ∧
    ∀ q : ℂ, q ≠ 0 → specialized n h u q = p.eval q}

def depth (n h : ℕ) := sInf (orders n h)

def mass (n h : ℕ) : ℝ :=
  (depth n h:ℝ) / ((Fintype.card (Sector (2*n) n):ℝ) * (2*n:ℕ))

/-- At layer one the average wall count is n, exactly L/2. -/
def cumulative (n j : ℕ) : ℝ :=
  if j=0 then 1/2 else mass n (j+1)

def increment (n i : ℕ) := cumulative n (i+1) - cumulative n i

theorem sum_increment (n j : ℕ) :
    ∑ i ∈ range j, increment n i = cumulative n j - 1/2 := by
  unfold increment
  rw [sum_range_sub]
  rfl

theorem depth_lower {n h k : ℕ}
    (hn : ∃ p : ℂ[X], p ≠ 0 ∧ ∀ q : ℂ, q ≠ 0 → specialized n h 1 q = q^k*p.eval q)
    (he : ∀ u : ℂ, ∃ p : ℂ[X], ∀ q : ℂ, q ≠ 0 → specialized n h u q = q^k*p.eval q) :
    k ≤ depth n h := by
  obtain ⟨p,hp,hp'⟩ := hn
  have hne : (orders n h).Nonempty := by
    refine ⟨_,1,X^k*p,mul_ne_zero (pow_ne_zero _ X_ne_zero) hp,rfl,fun q hq => ?_⟩
    rw [hp' q hq,eval_mul,eval_pow,eval_X]
  refine le_csInf hne ?_
  rintro _ ⟨u,Q,hQ,rfl,hQ'⟩
  obtain ⟨T,hT⟩ := he u
  have e : Q = T*X^k := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono
    intro q hq
    have hh : q ≠ 0 := hq.2
    change Q.eval q = _
    rw [←hQ' q hh,hT q hh,eval_mul,eval_pow,eval_X,mul_comm]
  have ht : T ≠ 0 := fun h => hQ (by simp [e,h])
  rw [e,natTrailingDegree_mul_X_pow ht]
  omega

theorem prefix_of_lower (b : ℕ → ℕ → ℕ)
    (h : ∀ h : ℕ, 0 < h → ∀ n, b h n ≤ depth n h)
    (hh : ∀ j : ℕ, 0 < j → Tendsto
      (fun n => (b j n:ℝ) / ((Fintype.card (Sector (2*n) n):ℝ)*(2*n:ℕ)))
        atTop (𝓝 (j/(j+1:ℝ)))) : Prefix increment := by
  intro j ε he
  by_cases h0 : j = 0
  · subst j
    filter_upwards with n
    norm_num
    linarith
  have hp := hh (j+1) (by omega)
  have hj : ((j:ℝ)+1)/(j+2)-ε < (↑(j+1:ℕ):ℝ)/((↑(j+1:ℕ):ℝ)+1) := by
    push_cast
    rw [show (j:ℝ)+1+1=j+2 by ring]
    linarith
  filter_upwards [hp.eventually_const_lt hj] with n hn
  rw [sum_increment,cumulative,if_neg h0,mass]
  have hm := div_le_div_of_nonneg_right
    (show (b (j+1) n:ℝ) ≤ depth n (j+1) by exact_mod_cast h (j+1) (by omega) n)
    (show 0 ≤ (Fintype.card (Sector (2*n) n):ℝ)*(2*n:ℕ) by positivity)
  linarith only [hn,hm]

end XXZ.Step42
