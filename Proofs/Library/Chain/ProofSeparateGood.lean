import ProofSeparateABA

/-! There is no extra genericity assumption near the distinct-site
construction. At η=0 the two leading summands are unequal. For small
η≠0 the factors exp(2kη)−1 are simultaneously nonzero. -/
namespace XXZ.Annals55.Separate
open Complex Filter RegularLimit
open AnnalsGibbs.Q.Generic.ABA
open scoped Topology
set_option maxHeartbeats 700000

private theorem active {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ η : ℂ in 𝓝 0, sinh η ≠ 0 → exp η ^ (2*k) ≠ 1 := by
  have h : ∀ᶠ w : ℂ in 𝓝 0, w ≠ 0 → sinh w ≠ 0 := by
    have ha := eventually_nhdsWithin_iff.mp (Open.avoid 0)
    simpa using ha
  have ht : Tendsto (fun η : ℂ => (k:ℂ)*η) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0) from tendsto_id).const_mul (k:ℂ)
  filter_upwards [ht.eventually h] with η hs hη he
  have h₁ : η ≠ 0 := by intro ez; exact hη (by simp [ez])
  have h₂ : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  apply hs (mul_ne_zero h₂ h₁)
  rw [Nat.mul_comm,pow_mul,← exp_nat_mul] at he
  have heq : exp ((k:ℂ)*η) = (exp ((k:ℂ)*η))⁻¹ := by
    apply mul_right_cancel₀ (exp_ne_zero ((k:ℂ)*η))
    rw [inv_mul_cancel₀ (exp_ne_zero _),← sq,he]
  rw [sinh,exp_neg,sub_eq_zero.mpr heq,zero_div]

private theorem good_near {Z : Type} [TopologicalSpace Z] {x : Z}
    (M : ℕ) (u A B : Z → ℂ) (hu : ContinuousAt u x) (hu₀ : u x = 0)
    (ha : ContinuousAt A x) (hb : ContinuousAt B x) (hne : A x ≠ B x) :
    ∀ᶠ y in 𝓝 x, sinh (u y) ≠ 0 →
      ∀ k, 1 ≤ k → k ≤ M → changes (A y) (B y) (exp (u y)) k := by
  have hh (i : Fin M) : ∀ᶠ y in 𝓝 x, sinh (u y) ≠ 0 →
      changes (A y) (B y) (exp (u y)) (i.val+1) := by
    let k := i.val + 1
    have h : ContinuousAt (fun y => A y * exp (u y)^(2*k) - B y) x :=
      (ha.mul ((continuous_exp.continuousAt.comp hu).pow _)).sub hb
    have ht : Tendsto u (𝓝 x) (𝓝 0) := by rw [← hu₀]; exact hu.tendsto
    filter_upwards [ht.eventually (active (Nat.succ_pos i.val)),
      h.eventually_ne (by simpa [hu₀] using sub_ne_zero.mpr hne)] with y hy hn he
    intro heq
    have hz : (A y+B y)*exp (u y)^(2*k) =
        A y*exp (u y)^(2*k)*exp (u y)^(2*k)+B y := by
      rw [heq,add_mul,div_mul_cancel₀ _ (pow_ne_zero _ (exp_ne_zero _))]
    apply mul_ne_zero (sub_ne_zero.mpr (hy he)) hn
    unfold k at *
    rw [Nat.succ_eq_add_one]
    linear_combination -hz
  filter_upwards [eventually_all.mpr hh] with y hy he k hk hM
  cases k with
  | zero => omega
  | succ k => exact hy ⟨k,hM⟩ he

theorem per_good (L M : ℕ) :
    ∀ᶠ y in 𝓝 (initial L), sinh y.1 ≠ 0 → PerGood L M y.1 y.2.2 :=
  good_near (x := initial L) M Prod.fst (fun y => exp y.1 ^ (L-M)) (fun y => y.2.2 * exp y.1 ^ M)
    continuousAt_fst rfl (by fun_prop) (by fun_prop) (by norm_num [initial])

theorem op_good (L M : ℕ) :
    ∀ᶠ y in 𝓝 (Open.initial L), sinh y.1 ≠ 0 → OpGood L M y.1 y.2.2.1 y.2.2.2 :=
  good_near (x := Open.initial L) M Prod.fst
    (fun y => boundaryCoeff y.2.2.1 y.2.2.2 * exp y.1 ^ (2*(L-M)))
    (fun y => boundaryCoeff (-y.2.2.1) (-y.2.2.2) * exp y.1 ^ (2*M))
    continuousAt_fst rfl (by unfold boundaryCoeff; fun_prop)
    (by unfold boundaryCoeff; fun_prop) (by norm_num [Open.initial,boundaryCoeff])

#print axioms per_good
#print axioms op_good
end XXZ.Annals55.Separate

