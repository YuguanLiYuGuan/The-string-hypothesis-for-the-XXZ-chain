import StringsIX.CoreCut

/-! Absorb the factor from the cut and the sum over auxiliary
heights **once per fixed block**, independently of the length. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Filter hiding join
variable {S : Product.State} {B C K : ℝ}

variable {b w Δ D ε T H : ℝ} {d : ℕ}

structure Block (c : Model) (b w Δ : ℝ) (d : ℕ) (D ε K : ℝ) : Prop where
  size : 0 < d
  base : 1 ≤ D
  small : 0 ≤ ε
  cost : 0 ≤ K
  cut : Cut (rootAt b w Δ) K
  loss : (Fintype.card c.Height:ℝ) * (√K*ε) ≤ 1/2
  inner : ∀ r i j, c.innerHeight i → c.innerHeight j →
    fee (rootAt b w Δ) r (c.run₀ r i j d) ≤ ε
  finite₀ : ∀ l, l ≤ d → ∀ r i j, ‖c.run₀ r i j l‖ ≤ D
  finite₁ : ∀ l, l ≤ d → ∀ r i j, ‖c.run₁ r i j l‖ ≤ D

def allowance (c : Model) (D K H : ℝ) :=
  D + 2 * (Fintype.card c.Height:ℝ) * (√K*D*H)

theorem first_part (c : Model) (hd : 1 ≤ D) (K : ℝ) (hh : 0 ≤ H) :
    D ≤ c.allowance D K H := by
  have : 0 < D := lt_of_lt_of_le zero_lt_one hd
  exact le_add_of_nonneg_right (by positivity)

theorem absorb (h : c.Block b w Δ d D ε K) (hh : 0 ≤ H) :
    Fintype.card c.Height * (√K*D*H + √K*ε*c.allowance D K H) ≤
      c.allowance D K H := by
  have ht := first_part c h.base K hh
  have ht' : 0 ≤ c.allowance D K H := zero_le_one.trans (h.base.trans ht)
  have ha := mul_le_mul_of_nonneg_right h.loss ht'
  have he : c.allowance D K H =
      D + 2 * (Fintype.card c.Height:ℝ) * (√K*D*H) := rfl
  linarith only [he,h.base,ha]

theorem Block.zero_order (h : c.Block b w Δ d D ε K) (r : Bool)
    (i j : c.Height) (l : ℕ) :
    fee (rootAt b w Δ) r (c.run₀ r i j l) ≤ c.allowance D K 1 := by
  have hd := h.base
  have hd' : 0 ≤ D := zero_le_one.trans hd
  have hb := first_part c h.base K (H:=1) zero_le_one
  have hh := hd'.trans hb
  have he := h.small
  induction l using Nat.strong_induction_on generalizing i with
  | ind l ih =>
    by_cases hi : c.innerHeight i
    · by_cases hl : l ≤ d
      · exact (fee_of_norm _ _).trans ((h.finite₀ l hl r i j).trans hb)
      obtain ⟨p,rfl⟩ := (show ∃ p, l = p+d from ⟨l-d,by omega⟩)
      have hp : p < p+d := Nat.lt_add_of_pos_right h.size
      rw [c.split₀]
      refine le_trans ?_ (absorb h (H:=1) zero_le_one)
      refine fee_sum (by positivity) fun k => ?_
      by_cases hk : c.innerHeight k
      · have hu := fee_join h.cost h.cut (ih p hp k) (h.inner r i k hi hk)
        exact hu.trans (by
          rw [mul_right_comm (√K)]
          exact le_add_of_nonneg_left (by positivity))
      have hu := fee_join h.cost h.cut ((fee_of_norm r _).trans
        (start_norm (j:=j) hk p r)) ((fee_of_norm _ _).trans (h.finite₀ d le_rfl r i k))
      exact hu.trans (by
        rw [mul_right_comm (√K)]
        exact le_add_of_nonneg_right (by positivity))
    exact (fee_of_norm _ _).trans ((start_norm hi _ _).trans (hd.trans hb))

theorem Block.first_order (h : c.Block b w Δ d D ε K) (r : Bool)
    (i j : c.Height) (hj : c.innerHeight j) (l : ℕ) :
    fee (rootAt b w Δ) r (c.run₁ r i j l) ≤
      c.allowance D K (c.allowance D K 1) := by
  have hd := h.base
  have hd' : 0 ≤ D := zero_le_one.trans hd
  have hh := hd'.trans (first_part c h.base K zero_le_one)
  have hb := first_part c h.base K hh
  have ht := hd'.trans hb
  have he := h.small
  induction l using Nat.strong_induction_on generalizing j with
  | ind l ih =>
    by_cases hl : l ≤ d
    · exact (fee_of_norm _ _).trans ((h.finite₁ l hl r i j).trans hb)
    obtain ⟨p,rfl⟩ := (show ∃ p, l = d+p from ⟨l-d,by omega⟩)
    have hp : p < d+p := Nat.lt_add_of_pos_left h.size
    rw [c.split₁]
    refine le_trans ?_ (absorb h hh)
    refine fee_sum (by positivity) fun k => (fee_add _ _ _).trans (add_le_add
      (fee_join h.cost h.cut ((fee_of_norm _ _).trans (h.finite₁ d le_rfl r k j))
        (h.zero_order r i k p)) ?_)
    by_cases hk : c.innerHeight k
    · exact fee_join h.cost h.cut (h.inner r k j hk hj) (ih p hp k hk)
    unfold innerHeight at hk
    push Not at hk
    obtain ⟨a,rfl⟩ := hk
    rw [run₀,c.pass_start,Matrix.one_apply_ne (hj a).symm,zero_smul]
    have hz (A : Physical p) : join r (0:Physical d) A = 0 := by ext; simp [join]
    rw [hz]
    have : √K*ε*c.allowance D K (c.allowance D K 1) ≥ 0 := by positivity
    simpa [fee,freeNorm,weighted,square] using this

#print axioms Block.zero_order
#print axioms Block.first_order
end XXZ.StringsIX.Resonance.Model
end
