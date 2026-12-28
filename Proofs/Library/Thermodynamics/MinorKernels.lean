import XXZ.PhaseFourMinorFamilies
import XXZ.PhaseFourMinorLogSinh

/-! Step 70, §4.2. Approximate the logarithmic derivatives uniformly
in the sampling points. Each site or translation contributes two kernels. -/
noncomputable section
open Complex Matrix Set
namespace XXZ.Step70.Volume.Series

theorem kernels {s : Set ℂ} (hs : IsCompact s) {d : ℝ} (hd : 0 < d) :
    ∃ r : ℕ, ∀ {I J T : Type} (w : I → ℂ) (u : J → ℂ) (b t p : T → J → ℂ)
      (mask : T → I → ℂ) (S : Finset T) (K : ℝ),
      (∀ i, exp (w i) ∈ s) →
      (∀ a ∈ S, ∀ i, ‖mask a i‖ ≤ 1) →
      (∀ a ∈ S, ∀ j, ∀ y ∈ ({t a j,p a j} : Set ℂ),
        ‖b a j * pole (b a j) y (u j)‖ ≤ K ∧
        ∀ c ∈ s, 2*d ≤ ‖pole (b a j) y (u j) - c‖) →
      ∀ k : ℕ, Decomp
        (∑ a ∈ S, of (fun i j => mask a i *
          logDeriv (factor (w i) (b a j) (t a j) (p a j)) (u j)))
        (S.card*(r*k)) 1 (K/d) (S.card * (2 * ((1/2:ℝ)^k*(K/d)))) := by
  obtain ⟨r,hr⟩ := compact hs hd
  refine ⟨r+r,?_⟩
  intro I J T w u b t p mask S K hx hm hb k
  rw [add_mul,two_mul]
  apply Decomp.sum
  intro a ha
  let y (v : T → J → ℂ) (j : J) := pole (b a j) (v a j) (u j)
  have ht (j : J) := hb a ha j (t a j) (by simp)
  have hp (j : J) := hb a ha j (p a j) (by simp)
  have ne (z c : ℂ) (h : 2*d ≤ ‖z-c‖) : z ≠ c :=
    sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h))
  have h₁ := hr (exp ∘ w) (y t) (fun j => -b a j * y t j) K hx
    (fun j => (ht j).2) (fun j => by rw [neg_mul,norm_neg];exact (ht j).1) k
  have h₂ := hr (exp ∘ w) (y p) (fun j => b a j * y p j) K hx
    (fun j => (hp j).2) (fun j => (hp j).1) k
  convert (h₁.add h₂).left (mask a) (hm a ha) using 1
  ext i j : 1
  simp only [of_apply, Matrix.add_apply,Function.comp_apply]
  rw [derivative _ _ _ _ _ (ne _ _ ((ht j).2 _ (hx i))) (ne _ _ ((hp j).2 _ (hx i)))]

end XXZ.Step70.Volume.Series
end
