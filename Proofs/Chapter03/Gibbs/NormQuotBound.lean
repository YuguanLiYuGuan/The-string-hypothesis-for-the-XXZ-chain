import AnnalsGibbs.NormQuotLift

/-! Uniform operator norm bounds pass from auxiliary entries to quotient
entries. The constant does not depend on length, order or the spectral
variable. Regularity is required for the varying auxiliary coordinates.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Matrix Filter Finset
open scoped Topology
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 900000

open scoped Matrix.Norms.L2Operator
open Step61.Site.Fusion.Spin.MetricForm.Line

variable {M n : ℕ} {η v : ℂ} {C H : ℝ} {T : Type} [TopologicalSpace T] {α : T → ℂ}

theorem norm_entry_sum (hp : Regular (M+1) η) (hs : S η v (M+1) ≠ 0)
    (p : Equiv.Perm (Fin n)) (hu : ∀ i j a b, ‖U M η v p i j a b‖ ≤ H)
    (k l : Index M) (hC : 0 ≤ C)
    (hc : ∀ (i j a b : Fin (M+2)), ‖quotientLift hp (Pi.single l 1) i j *
      quotientMap (M+1) η (Matrix.single a b 1) k‖ ≤ C) :
    ‖entry M η v p k l‖ ≤ ((M:ℝ)+2)^4 * C * H := by
  rw [entry_from_U hp hs p k l _ (quotientLift_right hp _)]
  refine le_trans (b:=∑ _i : Fin (M+2), ∑ _j : Fin (M+2),
    ∑ _a : Fin (M+2), ∑ _b : Fin (M+2), C * H) ?_ ?_
  · refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ =>
      norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_smul]
    exact mul_le_mul (hc i j a b) (hu i j a b) (norm_nonneg _) hC
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    exact le_of_eq (by ring)

theorem local_norm_entry_of_U (hα : Continuous α) (hp : ∀ z, Regular (M+1) (α z)) (s : T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 s, ∀ (v : ℂ), S (α z) v (M+1) ≠ 0 →
      ∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (H : ℝ),
      (∀ i j a b, ‖U M (α z) v p i j a b‖ ≤ H) →
      ∀ k l, ‖entry M (α z) v p k l‖ ≤ C * H := by
  obtain ⟨C,hC,h⟩ := quotient_coefficients hα hp s
  refine ⟨((M:ℝ)+2)^4 * C,by positivity,h.mono ?_⟩
  intro z hz v hs n p H hu k l
  exact norm_entry_sum (hp z) hs p hu k l hC (hz k l)

theorem norm_entry_of_U (hp : Regular (M+1) η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : ℂ), S η v (M+1) ≠ 0 →
      ∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (H : ℝ),
      (∀ i j a b, ‖U M η v p i j a b‖ ≤ H) →
      ∀ k l, ‖entry M η v p k l‖ ≤ C * H := by
  obtain ⟨C,hC,h⟩ := local_norm_entry_of_U continuous_const (fun _ : Unit => hp) ()
  exact ⟨C,hC,h.self_of_nhds⟩

theorem bounded_of_U (hp : Regular (M+1) η) (hs : S η v (M+1) ≠ 0)
    (hu : ∀ (r : Bool) (n : ℕ) (i j a b : Fin (M+2)),
      ‖U M η v (order r n) i j a b‖ ≤ H) :
    ∃ B : ℝ, Bounded M η v B := by
  obtain ⟨C,_,h⟩ := norm_entry_of_U hp
  exact ⟨C*H,bounded_from_entry (fun r n => h v hs n (order r n) H (hu r n))⟩

theorem local_U_W {a x t : T → ℝ} {b : Bool}
    (ha : Continuous a) (hx : Continuous x) (ht : Continuous t)
    (h : ∀ z, Valid (M+1) b (a z) (t z)) (hne : ∀ z, x z ≠ 0) (s : T)
    (hu : ∀ᶠ z in 𝓝 s, ∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (i j r u : Fin (M+2)),
      ‖U M (anisotropy (a z)) (point (M+1) b (a z) (x z) (t z)) p i j r u‖ ≤ H) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 s, ∀ (n : ℕ) (p : Equiv.Perm (Fin n))
      (i j r u : Fin (M+2)) (k l : Index M),
      let η := anisotropy (a z)
      let v := point (M+1) b (a z) (x z) (t z)
      ‖U M η v p i j r u‖ + ‖entry M η v p k l‖ ≤ B := by
  have hg := strip ha hx ht h hne
  obtain ⟨C,hC,hq⟩ := local_norm_entry_of_U hg.angle hg.regular s
  refine ⟨|H + C*H|+1, by positivity, (hu.and hq).mono ?_⟩
  rintro z ⟨hz,hz'⟩ n p i j r u k l
  have hs : S (anisotropy (a z)) (point (M+1) b (a z) (x z) (t z)) (M+1) ≠ 0 :=
    sinh_off (by simp [hg.pure z,hg.first_ne z])
  refine (add_le_add (hz n p i j r u) (hz' _ hs n p H (hz n p) k l)).trans ?_
  exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)

#print axioms norm_entry_sum
#print axioms local_norm_entry_of_U
#print axioms norm_entry_of_U
#print axioms bounded_of_U
#print axioms local_U_W
end XXZ.AnnalsGibbs.Product
end
