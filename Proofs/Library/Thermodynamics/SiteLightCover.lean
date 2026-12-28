import XXZ.PhaseFourSiteLightCount
import XXZ.PhaseFourSiteLightRate

/-! Markov's inequality for the maximum modulus on a disk.
The input majorant may depend on the column. -/
noncomputable section
open Real Metric Filter Finset
open scoped Topology Classical
namespace XXZ.Step70.Fusion.Band
variable {W : Type} [Fintype W] {z : ℂ}

theorem markov_disk {c R δ : ℝ} (n : ℕ) (_hc : 0<c) (hR : 0<R)
    (f : W → ℂ → ℂ)
    (hb' : ∃ b : W → ℝ, (∀ r w, w ∈ closedBall z (R/2) → ‖f r w‖ ≤ b r) ∧
      (∑ r, b r) ≤ 2*((Fintype.card W:ℝ)*exp (-(3*c)*n)))
    (he : 2*exp (-(2*c)*n) ≤ δ * exp (-√(n:ℝ))) :
    ∃ E : Finset W, (E.card:ℝ) ≤ δ*((Fintype.card W:ℝ)*exp (-√(n:ℝ))) ∧
      ∀ r, r ∉ E → ∀ w ∈ closedBall z (R/2), ‖f r w‖ ≤ exp (-c*n) := by
  obtain ⟨b,hb₁,hb₂⟩ := hb'
  let E := univ.filter fun r => exp (-c*n) < b r
  refine ⟨E,?_,?_⟩
  · have ht (r : W) : 0 ≤ b r := (norm_nonneg _).trans
      (hb₁ r z (mem_closedBall_self (half_pos hR).le))
    have hf' : (E.card:ℝ)*exp (-c*n) ≤ ∑ r, b r := by
      rw [←nsmul_eq_mul,←sum_const]
      exact (sum_le_sum (fun r hr => (mem_filter.mp hr).2.le)).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => ht r))
    apply le_of_mul_le_mul_right _ (exp_pos (-c*n))
    apply (hf'.trans hb₂).trans
    rw [show -(3*c)*n = -(2*c)*n + -c*n by ring,exp_add]
    have hm := mul_le_mul_of_nonneg_right he
      (show 0 ≤ (Fintype.card W:ℝ) * exp (-c*n) by positivity)
    convert hm using 1 <;> ring
  · intro r hr w hw
    exact (hb₁ r w hw).trans (le_of_not_gt (fun h => hr (mem_filter.mpr ⟨mem_univ _,h⟩)))

end XXZ.Step70.Fusion.Band
end

/-! Step 70 fusion §1.1 and the product in (5).
The exceptional set is chosen once for every permitted segment
and every point off the imaginary axis. -/
noncomputable section
open Real Metric Filter
open scoped Topology Classical
namespace XXZ.Step70.Fusion.Band
variable {W : ℕ → Type} [∀ n, Fintype (W n)] {budget : ℕ → ℝ}

theorem countable_disks (budget_nonneg : ∀ n, 0 ≤ budget n)
    (A : ℕ → ℤ → ℂ → Prop) (F : ∀ n, ℕ → ℤ → ℂ → W n → ℂ)
    (local_bound : ∀ (z : ℂ) (i : ℤ) (M : ℕ), A M i z →
      ∃ R c : ℝ, 0<R ∧ 0<c ∧ ∀ δ : ℝ, 0<δ → ∀ᶠ n in atTop,
        ∃ E : Finset (W n), (E.card:ℝ) ≤ δ*budget n ∧
        ∀ r, r ∉ E → ∀ w ∈ closedBall z R, ‖F n M i w r‖ ≤ exp (-c*n)) :
    ∃ E : ∀ n, Finset (W n), (∀ n, ((E n).card:ℝ) ≤ budget n) ∧
      ∀ r : ∀ n, W n, (∀ᶠ n in atTop, r n ∉ E n) →
        ∀ (z : ℂ) (i : ℤ) (M : ℕ), A M i z →
          ∃ R c : ℝ, 0<R ∧ 0<c ∧ ∀ᶠ n in atTop, ∀ w ∈ closedBall z R,
            ‖F n M i w (r n)‖ ≤ exp (-c*n) := by
  let V := {p : ℤ × ℕ × ℂ | A p.2.1 p.1 p.2.2}
  have hh (p : V) := local_bound p.val.2.2 p.val.1 p.val.2.1 p.property
  choose R c hR hc h using hh
  let U := fun p : V => {q : V |
    q.val.1=p.val.1 ∧ q.val.2.1=p.val.2.1 ∧ q.val.2.2 ∈ ball p.val.2.2 (R p/2)}
  have hU (p : V) : U p ∈ 𝓝 p := by
    have h₁ : ∀ᶠ q : V in 𝓝 p, q.val.1=p.val.1 :=
      (show ContinuousAt (fun q : V => q.val.1) p from continuous_subtype_val.fst.continuousAt).eventually
        (show ∀ᶠ y : ℤ in 𝓝 p.val.1, y=p.val.1 by simp [nhds_discrete])
    have h₂ : ∀ᶠ q : V in 𝓝 p, q.val.2.1=p.val.2.1 :=
      (show ContinuousAt (fun q : V => q.val.2.1) p from continuous_subtype_val.snd.fst.continuousAt).eventually
        (show ∀ᶠ y : ℕ in 𝓝 p.val.2.1, y=p.val.2.1 by simp [nhds_discrete])
    have h₃ : ∀ᶠ q : V in 𝓝 p, q.val.2.2 ∈ ball p.val.2.2 (R p/2) :=
      (show ContinuousAt (fun q : V => q.val.2.2) p from continuous_subtype_val.snd.snd.continuousAt).eventually
        (show ∀ᶠ y : ℂ in 𝓝 p.val.2.2, y ∈ ball p.val.2.2 (R p/2) from
          ball_mem_nhds _ (half_pos (hR p)))
    exact h₁.and (h₂.and h₃)
  obtain ⟨S,hS,hcov⟩ := TopologicalSpace.countable_cover_nhds hU
  let P := fun (p : S) (n : ℕ) (l : W n) => ∀ w ∈ closedBall p.val.val.2.2 (R p.val),
    ‖F n p.val.val.2.1 p.val.val.1 w l‖ ≤ exp (-c p.val*n)
  let _ := hS.to_subtype
  obtain ⟨E,hE,hE'⟩ := countable_choice budget_nonneg P (fun p => h p.val)
  refine ⟨E,hE,?_⟩
  intro r hr z i M hz
  let q : V := ⟨(i,M,z),hz⟩
  have hq : q ∈ ⋃ p ∈ S, U p := by rw [hcov];exact Set.mem_univ _
  obtain ⟨p,hp,hpq⟩ := Set.mem_iUnion₂.mp hq
  have hj : i=p.val.1 := hpq.1
  have hk : M=p.val.2.1 := hpq.2.1
  have ht : dist z p.val.2.2 < R p/2 := hpq.2.2
  refine ⟨R p/2,c p,half_pos (hR _),hc _,?_⟩
  filter_upwards [hr,hE' ⟨p,hp⟩] with n hn he
  intro w hw
  rw [hj,hk]
  exact he _ hn w (mem_closedBall.mpr (by
    linarith [dist_triangle w z p.val.2.2,mem_closedBall.mp hw]))

end XXZ.Step70.Fusion.Band
end

