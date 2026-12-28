import AFZOpAction
import AFZOpFactor
import AFZPerRow

/-! An analytic representative of the actual fused eigenvalue for open
ends. The two rows contribute 2L site factors. The sum over the spin
states between the rows has 2^L terms. Only the boundary factors require
clearing poles, and their order is independent of L. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open AxPass Set Metric Inversion.Reorder Lim
open Inversion.Reorder.Fusion (SineEnds RatEnds)
open Step61.Site.Fusion.Spin.Pass (Bits)
open Complex (I)
open IntegerGrid (openTransfer boundary)
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {s c : ℂ → ℂ} {E : Set ℝ} {Ω : ℕ → Type*}
  {τ : ∀ n, Ω n → ℂ → ℂ} {t b g : ℝ} {k l : ℕ} {a : ℂ}

private theorem op_pair {n : ℕ} {C D R S : ℝ} {p q r : ℂ → ℂ}
    (hn : 0 < n) (hD : 0 < D) (hp : DiscBound 1 D S p)
    (hq : DiscBound n C R q) (hr : DiscBound n C R r) :
    DiscBound (2*n) (D+C) (min S R) (fun z => p z * (q z * r z)) := by
  have hs : closedBall (0:ℂ) (min S R) ⊆ closedBall 0 S :=
    closedBall_subset_closedBall (min_le_left S R)
  have ht : closedBall (0:ℂ) (min S R) ⊆ closedBall 0 R :=
    closedBall_subset_closedBall (min_le_right S R)
  refine ⟨fun z hz => (hp.1 z (hs hz)).mul
    ((hq.1 z (ht hz)).mul (hr.1 z (ht hz))),fun z hz => ?_⟩
  rw [norm_mul,norm_mul]
  refine le_trans (mul_le_mul (hp.2 z (hs hz)) (mul_le_mul (hq.2 z (ht hz))
    (hr.2 z (ht hz)) (norm_nonneg _) (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  nlinarith

private theorem op_card (m : ℕ) {n : ℕ} (hn : 0 < n) :
    (Fintype.card (Fin (m+1)) : ℝ) ≤ Real.exp (((m:ℝ)+1)*n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Fintype.card_fin,Nat.cast_add_one]
  exact le_trans (by linarith [Real.add_one_le_exp ((m:ℝ)+1)] :
    (m:ℝ)+1 ≤ Real.exp ((m:ℝ)+1)) (Real.exp_le_exp.mpr (le_mul_of_one_le_right (by positivity) hn'))

private theorem cap_open (Y : EndChart s c E) (hsc : EndChart.Sym s c)
    (h : ∀ n, 0 < n → ∀ i, ∃ v : State n, v ≠ 0 ∧ OpenAction s c E t b g n v (τ n i))
    (hkl : k < l) (ha : a.re = 0) :
    Cap Y (fun n => 2*n) (fun n i => Inv.fusedT (.op b g) s c t n (τ n i) k l) a := by
  let m := l-k-1
  let η := (t:ℂ)*I
  let u := a/2 + k*η
  obtain ⟨d,D,S,hD,hS,hd⟩ := Y.cap_boundary hsc η b g k m a
  obtain ⟨C,R,hC,hR,hr⟩ := Y.cap_row m η u
  let M := (m:ℝ)+1
  have hM : 0 < M := by unfold M; positivity
  refine ⟨d,2+(M+(M+(2+(D+C)))),min S R,by positivity,lt_min hS hR,?_⟩
  intro n hn i
  change 0 < 2*n at hn
  have hn' : 0 < n := by omega
  obtain ⟨v,hv,he⟩ := h n hn' i
  choose p hp ep using hd
  choose f hf ef using hr n Fin.revPerm
  choose g' hg eg using hr n 1
  let T (j l : Fin (m+1)) (w y : Bits n) (z : ℂ) :=
    ∑ r, p j l z * (f j l w r z * g' l j r y z)
  have ht (j l : Fin (m+1)) (w y : Bits n) :
      DiscBound (2*n) (2+(D+C)) (min S R) (T j l w y) :=
    DiscBound.sum (f := fun r z => p j l z * (f j l w r z * g' l j r y z))
      (fun r => op_pair hn' hD (hp j l) (hf j l w r) (hg l j r y)) (card_bits_exp (by omega))
  let A (w y : Bits n) (z : ℂ) := ∑ j, ∑ l, T j l w y z
  have hA (w y : Bits n) :
      DiscBound (2*n) (M+(M+(2+(D+C)))) (min S R) (A w y) :=
    DiscBound.sum (f := fun j z => ∑ l, T j l w y z) (fun j =>
      DiscBound.sum (f := fun l => T j l w y) (fun l => ht j l w y) (op_card m hn)) (op_card m hn)
  obtain ⟨B,hB,hval⟩ := DiscBound.state hA (by omega) hv
  refine ⟨B,hB,?_⟩
  intro x hx hy _
  let u₀ := (x:ℂ)/2+u
  let z := (Y.y x:ℂ)
  have hu : ((x:ℂ)+a)/2+k*((t:ℂ)*I) = u₀ := by unfold u₀ u η; ring
  have hu' : (2*u₀).re = x := by
    rw [← hu, show 2*(((x:ℂ)+a)/2+k*((t:ℂ)*I)) = x+a+(2*k*t)*I by ring]
    simp [ha]
  let r := rEnd s c η b g k ((x:ℂ)+a)
  refine hval _ _ ((z^d * Y.scale z^(2*n) * r) • openTransfer s c η b g m n u₀) ?_ ?_
  · intro w y
    simp only [A,T,openTransfer,openF,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,
      Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun q _ => ?_
    rw [ep j l x hx hy, ef j l w q x hx, eg l j q y x hx,two_mul,pow_add]
    unfold r u₀ u z
    ring
  · have he' := he m u₀ (by rwa [hu'])
    dsimp only
    rw [show ∀ (z : ℂ) (M : Product.Physical n), op (z • M) v = z • op M v
          from fun z M => by simp only [op,map_smul,smul_apply],he',smul_smul,
      show l = k+(m+1) by omega, fusedT_open_translate,hu]
    rw [mul_assoc _ r]

theorem EndChart.cap_op_id (Y : EndChart id (fun _ => 1) {0})
    (h : ∀ n, 0 < n → ∀ i, ∃ v : State n, v ≠ 0 ∧
      (RatEnds.mk b g).Eigen n v (τ n i))
    (hkl : k < l) (ha : a.re = 0) :
    Cap Y (fun n => 2*n) (fun n i => Inv.fusedT (.op b g) id (fun _ => 1) 1 n (τ n i) k l) a := by
  refine cap_open Y .linear ?_ hkl ha
  intro n hn i
  obtain ⟨v,hv,he⟩ := h n hn i
  exact ⟨v,hv,open_action_id he⟩

theorem EndChart.cap_op_sinh (Y : EndChart Complex.sinh Complex.cosh {0})
    (h : ∀ n, 0 < n → ∀ i, ∃ v : State n, v ≠ 0 ∧
      (Inversion.Reorder.Fusion.Ends.mk t b g).Eigen n v (τ n i))
    (hkl : k < l) (ha : a.re = 0) :
    Cap Y (fun n => 2*n) (fun n i => Inv.fusedT (.op b g) Complex.sinh Complex.cosh t n (τ n i) k l) a := by
  refine cap_open Y .sinh ?_ hkl ha
  intro n hn i
  obtain ⟨v,hv,he⟩ := h n hn i
  exact ⟨v,hv,open_action_sinh he⟩

theorem EndChart.cap_op_sin (Y : EndChart Complex.sin Complex.cos {x | Real.sin x = 0})
    (h : ∀ n, 0 < n → ∀ i, ∃ v : State n, v ≠ 0 ∧
      (SineEnds.mk t b g).Eigen n v (SineEnds.rescale n (τ n i)))
    (hkl : k < l) (ha : a.re = 0) :
    Cap Y (fun n => 2*n) (fun n i => Inv.fusedT (.op b g) Complex.sin Complex.cos t n (τ n i) k l) a := by
  refine cap_open Y .sin ?_ hkl ha
  intro n hn i
  obtain ⟨v,hv,he⟩ := h n hn i
  exact ⟨v,hv,open_action_sin he⟩

#print axioms EndChart.cap_op_id
#print axioms EndChart.cap_op_sinh
#print axioms EndChart.cap_op_sin
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
