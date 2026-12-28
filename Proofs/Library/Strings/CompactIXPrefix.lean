import StringsIX.CoreBulk
import StringsIX.ClusterIXTensor

/-! Relate local indistinguishability for the marginal on a prefix
to both one-sided estimates for a matrix inserted in a free chain.
The distance in the marginal estimate counts links, including the
link crossing into the added interval. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open Centered Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 270000
variable {b w z Δ B C γ D δ : ℝ} {H : Product.State} {n d : ℕ}

variable {p q m : ℕ} {ε : ℕ → ℝ}

/-- Compare AB with ABC on observations in A. Here q is the length
of B and the full distance between A and C is q+1. -/
def PrefixEstimate (H : Product.State) (ε : ℕ → ℝ) : Prop :=
  ∀ d q Q : ℕ, 0 < d → 0 < q → q < Q → ∀ X : Physical d,
    ‖mean (H (d+q)) (join false X (1 : Physical q)) -
      mean (H (d+Q)) (join false X (1 : Physical Q))‖ ≤ ε (q+1) * ‖X‖

theorem window_reorder (H : Product.State) (X : Physical d) (p q : ℕ) :
    window H true X p q = window H false X q p := by
  have he : pack (insertAt true p q X) = pack (insertAt false q p X) := by
    unfold insertAt
    rw [cat_rev,cat_rev,←cat_assoc]
    rfl
  have hw := congrArg (fun A : Segment => mean (H A.1) A.2) he
  exact hw

theorem reflect_join (A : Physical d) (Y : Physical n) :
    reflect (d+n) (join false A Y) = join true (reflect d A) (reflect n Y) := by
  ext x y
  change join false A Y (words (order true (d+n)) x) (words (order true (d+n)) y) =
    A (words (order true d) (first true d n x)) (words (order true d) (first true d n y)) *
    Y (words (order true n) (last true d n x)) (words (order true n) (last true d n y))
  simp only [join,Matrix.of_apply,first,last,Equiv.apply_symm_apply]
  rfl

theorem window_mirror (b w Δ : ℝ) (X : Physical d) (p q : ℕ) :
    window (freeExponent b w Δ) false X p q =
      window (freeExponent b w Δ) false (reflect d X) q p := by
  rw [← window_reorder _ (reflect d X) p q]
  unfold window insertAt
  rw [← reflect_mean b w Δ (join false _ _),reflect_join,reflect_join,map_one,map_one]

theorem window_norm (b w Δ : ℝ) (X : Physical d) (p q : ℕ) :
    ‖window (freeExponent b w Δ) false X p q‖ ≤ ‖X‖ :=
  (norm_state_trace (free_self b w Δ _) _).trans_eq (norm_insert false p q X)

theorem prefix_right (hp : PrefixEstimate (freeExponent b w Δ) ε)
    (hD : 2 ≤ D) (he : ∀ q m : ℕ, 0 < m → 2*m ≤ q → ε (q+1) ≤ D * Real.exp (-δ*m))
    (X : Physical d) (hd : 0 < d) (p q m : ℕ) (hm : 2*m ≤ q) (Q : ℕ) (hq : q ≤ Q) :
    ‖window (freeExponent b w Δ) false X p q - window (freeExponent b w Δ) false X p Q‖ ≤
      D * ‖X‖ * Real.exp (-δ*m) := by
  have hD' : 0 ≤ D := by linarith
  rcases m.eq_zero_or_pos with rfl|hm'
  · rw [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    refine (norm_sub_le _ _).trans ((add_le_add (window_norm ..) (window_norm ..)).trans ?_)
    rw [←two_mul]
    exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
  rcases hq.eq_or_lt with rfl|hlt
  · rw [sub_self,norm_zero]
    positivity
  let Y := join false (1 : Physical p) X
  have hy : ‖Y‖ ≤ ‖X‖ := (norm_join ..).trans_eq (by rw [norm_one,one_mul])
  rw [mul_right_comm]
  exact (hp (p+d) q Q (by omega) (by omega) hlt Y).trans
    (mul_le_mul (he q m hm' hm) hy (norm_nonneg _) (by positivity))

theorem prefix_deletion (hp : PrefixEstimate (freeExponent b w Δ) ε)
    (hD : 2 ≤ D) (he : ∀ q m : ℕ, 0 < m → 2*m ≤ q → ε (q+1) ≤ D * Real.exp (-δ*m)) :
    Deletion (freeExponent b w Δ) D δ := by
  intro r d X hd p q m
  have hr := prefix_right hp hD he X hd
  have hl (p q : ℕ) (hm : 2*m ≤ p) (P : ℕ) (hp' : p ≤ P) :
      ‖window (freeExponent b w Δ) false X p q - window (freeExponent b w Δ) false X P q‖ ≤
        D * ‖X‖ * Real.exp (-δ*m) := by
    rw [window_mirror b w Δ X,window_mirror b w Δ X,←reflect_norm X]
    exact prefix_right hp hD he (reflect d X) hd q p m hm P hp'
  cases r
  · exact ⟨hl p q,hr p q m⟩
  simp only [window_reorder]
  exact ⟨hr q p m,hl q p⟩

#print axioms XXZ.StringsIX.Resonance.Model.window_reorder
#print axioms XXZ.StringsIX.Resonance.Model.reflect_join
#print axioms XXZ.StringsIX.Resonance.Model.window_mirror
#print axioms XXZ.StringsIX.Resonance.Model.window_norm
#print axioms XXZ.StringsIX.Resonance.Model.prefix_right
#print axioms XXZ.StringsIX.Resonance.Model.prefix_deletion
end XXZ.StringsIX.Resonance.Model
end
