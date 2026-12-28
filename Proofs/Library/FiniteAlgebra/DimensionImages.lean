import XXZ.PhaseThreeDimensionPerturb

/-! Step 61 §4.1, rank lower bound for the actual linear form (10).
All the tests vary the low coefficients only. -/
noncomputable section
open Polynomial Complex Finset Module
namespace XXZ.Step61.Dimension
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d n k : ℕ} {R P : ℂ[X]} {u a v : ℂ} {γ : Type}

def col (n m d : ℕ) (R : ℂ[X]) (U : γ → ℂ) (i : Fin (2*n)) (j : γ) :=
  Φ m d R (X^i.val) (U j)

theorem image_mem (m d : ℕ) (R : ℂ[X]) (U : γ → ℂ) (hP : P.natDegree < 2*n) :
    (fun j => Φ m d R P (U j)) ∈ Submodule.span ℂ (Set.range (col n m d R U)) := by
  have e : (fun j => Φ m d R P (U j)) =
      ∑ i : Fin (2*n), P.coeff i.val • col n m d R U i := by
    funext j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col] using Φ_mono m d (U j) R hP
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

theorem pole_preimage (hm : 0 < m) (hR : R.Monic) (h : R.natDegree < n)
    (hv : v ∈ groups (orbitLambda m d) R ∨ v = 0) :
    ∃ a P, (orbitEll m d).eval a = v ∧ den m d R = (X-C a)*P ∧ P.natDegree < 2*n := by
  have hex : ∃ a, (orbitEll m d).eval a = v ∧ (den m d R).eval a = 0 := by
    rcases hv with ⟨⟨α,hα,rfl⟩,_⟩ | rfl
    · have hz : R.eval α = 0 :=
        (mem_roots hR.ne_zero).mp (Multiset.mem_toFinset.mp hα)
      obtain ⟨u,hu⟩ := sinh_sq_surj (angle d m) α
      change s (u+angle d m/2) = α at hu
      rw [←hu] at hz ⊢
      exact ⟨s u,(orbit_values (angle_eq hm d) u).1.symm,by rw [den_eval,hz,zero_mul,mul_zero]⟩
    · exact ⟨-1,by simp [orbitEll],by simp [den]⟩
  obtain ⟨a,ha,hz⟩ := hex
  obtain ⟨P,hP⟩ := dvd_iff_isRoot.mpr hz
  have hn := den_degree m d hR
  rw [hP] at hn
  have h0 : P ≠ 0 := by
    intro hc; rw [hc,mul_zero,natDegree_zero] at hn;omega
  rw [natDegree_mul (X_sub_C_ne_zero _) h0,natDegree_X_sub_C] at hn
  exact ⟨a,P,ha,hP,by omega⟩

theorem rank_lower (hm : 0 < m) (hd : d.Coprime m) (hR : R.Monic) (hk : 0 < k)
    (hn : R.natDegree + k*m = n)
    (U : γ → ℂ) (hu : ∀ j, Good m d R (U j))
    (hx : (Set.range (fun j => (orbitEll m d).eval (s (U j)))).Infinite)
    (hc : ∀ j, (orbitEll m d).eval (s (U j)) ∉ groups (orbitLambda m d) R) :
    (groups (orbitLambda m d) R).ncard + 2*k ≤
      finrank ℂ (Submodule.span ℂ (Set.range (col n m d R U))) := by
  classical
  let x (t : γ) := (orbitEll m d).eval (s (U t))
  let T := groups (orbitLambda m d) R
  let := (groups_finite (orbitLambda m d) R).fintype
  have h : R.natDegree < n := by have := Nat.mul_pos hk hm; omega
  have hv (i : T) : i.val ≠ 0 := i.property.2
  have hcv (t : γ) (i : T) : x t ≠ i.val :=
    fun he => hc t (show x t ∈ T from he.symm ▸ i.property)
  have hp (b : ℂ) (hb : b ∈ T ∨ b = 0) (he : ∀ t, x t ≠ b) :
      (fun t => x t / (x t-b)) ∈ Submodule.span ℂ (Set.range (col n m d R U)) := by
    obtain ⟨a,P,ha,hP,hdeg⟩ := pole_preimage hm hR h hb
    have h0 := image_mem m d R U hdeg
    convert h0 using 1
    funext t
    rw [pole_eval hm hd (hu t) (by rw [ha];exact he _) hP,ha]
  rw [←Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine tests_rank Subtype.val_injective hv hx hcv (fun i => hp _ (.inl i.property)
    (fun t => hcv t i)) ?_
  intro i
  obtain ⟨i,hi⟩ := i
  cases i with
  | zero =>
    have he (t : γ) : x t ≠ 0 := by
      simp only [x,orbitEll,eval_mul,eval_C,eval_sub]
      exact mul_ne_zero (by simp) (sub_ne_zero.mpr (hu t).2.1)
    simpa [he,div_self] using hp 0 (.inr rfl) he
  | succ i =>
    have h0 := image_mem m d R U (shift_degree (d:=d) hm hR hn i hi)
    convert h0 using 1
    funext t
    exact (shift_eval hm hd (hu t) i).symm

end XXZ.Step61.Dimension

