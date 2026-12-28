import ReadScatterBase

/-! The double product of §7.1. The S8 cross multiplication is applied before taking
any logarithmic derivative. Finitely many shifted factors are nonzero on a common
complex punctured neighbourhood, even if some vanish at the centre. -/
noncomputable section
open Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Scatter
open Raw Scat

def top (f : ℤ → ℂ → ℂ) (n m : ℕ) (z : ℂ) :=
  ∏ k ∈ range m, ∏ r ∈ range n, f (2*(r+1) - 2*(k+1) - n + m + 2) z

def bot (f : ℤ → ℂ → ℂ) (n m : ℕ) (z : ℂ) :=
  ∏ k ∈ range m, ∏ r ∈ range n, f (2*(r+1) - 2*(k+1) - n + m - 2) z

def weighted (F : ℤ → ℂ → ℂ) (n m : ℕ) (z : ℂ) :=
  ∏ l ∈ range (m+1), F (n - m + 2*l) z ^ w m l

abbrev Pair (ϕ : ℂ → ℂ) (t φ ψ : ℝ) (n m : ℕ) (F : ℂ → ℂ) (x : ℝ) (b : ℂ) :=
  Reduced (top (shift ϕ t (φ - ψ)) n m) (bot (shift ϕ t (φ - ψ)) n m) F x b

variable {n m : ℕ} {x : ℝ} {f F : ℤ → ℂ → ℂ} {ϕ : ℂ → ℂ} {t φ ψ : ℝ}

theorem weighted_eq (hm : 1 ≤ m)
    (hf : ∀ l, ∀ᶠ z in 𝓝[≠] (x : ℂ), f l z ≠ 0)
    (hr : ∀ l, ∀ᶠ z in 𝓝[≠] (x : ℂ), f (-l) z ≠ 0 ∧ F l z = f l z / f (-l) z) :
    ∀ᶠ z in 𝓝[≠] (x : ℂ), bot f n m z ≠ 0 ∧ weighted F n m z = top f n m z / bot f n m z := by
  have hB : ∀ᶠ z in 𝓝[≠] (x : ℂ), ∀ k ∈ range m, ∀ r ∈ range n,
      f (2*(r+1) - 2*(k+1) - n + m - 2) z ≠ 0 :=
    (eventually_all_finset _).2 fun _ _ => (eventually_all_finset _).2 fun _ _ => hf _
  have hQ : ∀ᶠ z in 𝓝[≠] (x : ℂ), ∀ l ∈ range (m+1),
      f (-(n - m + 2*l)) z ≠ 0 ∧ F (n - m + 2*l) z =
        f (n - m + 2*l) z / f (-(n - m + 2*l)) z :=
    (eventually_all_finset _).2 fun _ _ => hr _
  filter_upwards [hB, hQ] with z hz hq
  have hb : bot f n m z ≠ 0 := prod_ne_zero_iff.2 fun k hk =>
    prod_ne_zero_iff.2 fun r hr' => hz k hk r hr'
  refine ⟨hb, ?_⟩
  have hq' : (∏ l ∈ range (m+1), f (-(n - m + 2*l)) z ^ w m l) ≠ 0 :=
    prod_ne_zero_iff.2 fun l hl => pow_ne_zero _ (hq l hl).1
  symm
  calc
    _ = (∏ l ∈ range (m+1), f (n - m + 2*l) z ^ w m l) /
        (∏ l ∈ range (m+1), f (-(n - m + 2*l)) z ^ w m l) :=
      (div_eq_div_iff hb hq').2 ((cancel (n := n) (fun l => f l z) hm).trans (mul_comm _ _))
    _ = _ := by
      rw [← prod_div_distrib]
      exact prod_congr rfl fun l hl => by rw [(hq l hl).2, div_pow]

theorem product (hd : Differentiable ℂ ϕ) (hn : ∃ a, ϕ a ≠ 0) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hr : ∀ j, Single ϕ t (φ - ψ) j (F j) x)
    (hs : ∀ j, rawA ϕ t j (φ - ψ) x = rawA ϕ t j (φ + ψ) x) :
    Pair ϕ t φ ψ n m (weighted F n m) x (rawB ϕ t n m φ ψ x) := by
  refine ⟨?_, ?_, weighted_eq hm (fun j => shift_near hd hn t (φ - ψ) j x)
    (fun j => (hr j).agree), ?_⟩
  · exact Finset.analyticAt_fun_prod _ fun l _ => (hr _).hol.pow (w m l)
  · exact prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hr _).nz
  · have h := logDeriv_fun_prod (s := range (m+1)) (x := (x:ℂ))
      (f := fun (l : ℕ) (z : ℂ) => F (n - m + 2*l) z ^ w m l)
      (fun l _ => pow_ne_zero _ (hr _).nz)
      (fun l _ => (hr _).hol.differentiableAt.fun_pow _)
    unfold weighted rawB
    rw [h, mul_sum, min_eq_right hmn, abs_of_nonneg (show 0 ≤ (n:ℤ) - m by omega)]
    refine sum_congr rfl fun l _ => ?_
    rw [logDeriv_fun_pow (hr _).hol.differentiableAt, mul_left_comm, (hr _).kernel, hs]

/-- The double product in Raw.rawS is exactly top/bot, even under totalized division. -/
theorem rawS_as_quotient (ϕ : ℂ → ℂ) (t φ ψ : ℝ) (n m : ℕ) (x : ℝ) :
    rawS ϕ t n m φ ψ x = -(1 / (2 * π * Complex.I)) *
      logDeriv (fun z => top (shift ϕ t (φ - ψ)) n m z / bot (shift ϕ t (φ - ψ)) n m z) x := by
  simp only [rawS, top, bot, shift, prod_div_distrib]

#print axioms weighted_eq
#print axioms product
#print axioms rawS_as_quotient
end XXZ.AnnalsGibbs.TBA.Scatter
end
