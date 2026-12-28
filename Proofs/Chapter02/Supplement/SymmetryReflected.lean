import AFEExchange

/-! Lemma 2.5 (iv), one site. Keep the argument of the exchange matrix
constant. The reflected local inversion suffices on a dense set, and both
sides of the identity are continuous even at singular local matrices. -/
noncomputable section
namespace XXZ.Reading.AFE
open Matrix Complex Finset
open scoped Topology Matrix.Norms.Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Exchange Step61.Site.Fusion.Spin.MetricForm
open XXZ.Reading.RLL
set_option maxHeartbeats 1100000
variable {M N : ℕ} {η v w r : ℂ} {φ : ℂ → ℂ}

theorem countable_shifted_zeros (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (a : ℂ) :
    Set.Countable {u | φ (u+a) = 0} := by
  rcases hφ with rfl|rfl|rfl
  · refine (Set.countable_range (fun k : ℤ => (k * Real.pi : ℂ) / I - a)).mono ?_
    intro u hu
    have h : sin ((u+a)*I) = 0 := by rw [sin_mul_I, show sinh (u+a) = 0 from hu, zero_mul]
    obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp h
    exact ⟨k, by dsimp only; rw [(div_eq_iff I_ne_zero).mpr hk.symm, add_sub_cancel_right]⟩
  · refine (Set.countable_range (fun k : ℤ => (k * Real.pi : ℂ) - a)).mono ?_
    intro u hu
    obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp (show sin (u+a) = 0 from hu)
    exact ⟨k, by dsimp only; rw [← hk, add_sub_cancel_right]⟩
  · refine (Set.countable_singleton (-a)).mono ?_
    intro u hu
    exact eq_neg_of_add_eq_zero_left hu

theorem continuous_local (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (M : ℕ) (η : ℂ)
    {u : ℂ → ℂ} (hu : Continuous u) : Continuous fun t => localL φ M η (u t) := by
  have hc : Continuous φ := by rcases hφ with rfl|rfl|rfl <;> fun_prop
  apply continuous_matrix
  intro i j
  simp only [localL, Matrix.of_apply]
  exact ((hc.comp (hu.add continuous_const)).mul continuous_const).add continuous_const

theorem crossing_fixed (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (M N : ℕ) (η r u : ℂ) :
    liftA N (localL φ M η (r+u)) * liftR (exchangeMatrix φ M N η r) *
      liftB M (localL φ N η (reflected N η u)) =
    liftB M (localL φ N η (reflected N η u)) * liftR (exchangeMatrix φ M N η r) *
      liftA N (localL φ M η (r+u)) := by
  let R := liftR (exchangeMatrix φ M N η r)
  let A := fun t => liftA N (localL φ M η (r+t))
  let B := fun t => liftB M (localL φ N η (reflected N η t))
  have ha : Continuous A := continuous_liftA N (continuous_local hφ M η
    (continuous_const.add continuous_id))
  have hb : Continuous B := continuous_liftB M (continuous_local hφ N η
    (by unfold reflected; fun_prop))
  have hd := (countable_shifted_zeros hφ (N*η)).union (countable_shifted_zeros hφ (-η))
  have he : Set.EqOn (fun t => A t * R * B t) (fun t => B t * R * A t)
      ({t | φ (t+N*η) = 0} ∪ {t | φ (t+ -η) = 0})ᶜ := by
    intro t ht
    have h := rll hφ M N η (r+t) t
    rw [add_sub_cancel_right] at h
    have hg : B t * liftB M (localL φ N η t) =
        (-(φ (t+N*η) * φ (t-η))) • (1 : WideMatrix M N) := by
      unfold B
      rw [liftB_mul, inversion hφ, liftB_scalar]
    have hn : -(φ (t+N*η) * φ (t-η)) ≠ 0 := by
      rw [sub_eq_add_neg]
      exact neg_ne_zero.mpr (mul_ne_zero (fun e => ht (Or.inl e)) (fun e => ht (Or.inr e)))
    exact (reflected_exchange h hg hn).symm
  exact he.closure ((ha.mul continuous_const).mul hb) ((hb.mul continuous_const).mul ha)
    (hd.dense_compl ℂ u)

def crossed (φ : ℂ → ℂ) (M N : ℕ) (η v w : ℂ) : PairMatrix M N :=
  exchangeMatrix φ M N η (v+w+(N-1:ℂ)*η)

theorem crossing (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (M N : ℕ) (η v w : ℂ) :
    liftA N (localL φ M η v) * liftR (crossed φ M N η v w) * liftB M (localL φ N η w) =
      liftB M (localL φ N η w) * liftR (crossed φ M N η v w) * liftA N (localL φ M η v) := by
  have h := crossing_fixed hφ M N η (v+w+(N-1:ℂ)*η) (reflected N η w)
  rw [show v+w+(N-1:ℂ)*η+reflected N η w = v by unfold reflected; ring,
    show reflected N η (reflected N η w) = w by unfold reflected; ring] at h
  exact h

#print axioms crossing
end XXZ.Reading.AFE
end
