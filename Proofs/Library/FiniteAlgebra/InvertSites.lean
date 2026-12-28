import XXZ.PhaseThreeInvertBase
import XXZ.BetheSectorSiteInversion
import XXZ.FcInterpolation

/-! Separate the sites linearly as s, 2s, ..., Ls.  Both signs of every site
give inversion identities and all 2L values of t tend to zero. -/
noncomputable section
open Complex Filter
open scoped Topology
namespace XXZ.Step37.Reduce
variable {η : ℝ} {L : ℕ}

theorem pos_sinh {u : ℝ} (hu : 0 < u) : sinh (u : ℂ) ≠ 0 := by
  rw [← ofReal_sinh, ofReal_ne_zero]
  exact (Real.sinh_pos_iff.mpr hu).ne'

theorem pos_denom (hη : 0 < η) {u : ℝ} (hu : 0 < u) : sinh ((u:ℂ)+η) ≠ 0 := by
  rw [← ofReal_add]
  exact pos_sinh (add_pos hu hη)

theorem t_infinite (hη : 0 < η) : Set.Infinite (t η '' Set.Ioi 0) := by
  apply ((fc_infinite_t hη).image ofReal_injective.injOn).mono
  rintro _ ⟨_, ⟨u,hu,rfl⟩, rfl⟩
  exact ⟨u,hu, by simp only [t, ofReal_div, ofReal_sinh, ofReal_add]⟩

private theorem t_inj (hη : 0 < η) {u v : ℝ}
    (hu : sinh ((u:ℂ)+η) ≠ 0) (hv : sinh ((v:ℂ)+η) ≠ 0)
    (e : t η u = t η v) : u = v := by
  have h := (div_eq_div_iff hu hv).mp e
  rw [sinh_add, sinh_add] at h
  have hz : sinh ((u:ℂ)-v)*sinh η = 0 := by
    rw [sinh_sub]
    linear_combination h
  have z := (mul_eq_zero.mp hz).resolve_right (pos_sinh hη)
  rw [← ofReal_sub, ← ofReal_sinh, ofReal_eq_zero, Real.sinh_eq_zero, sub_eq_zero] at z
  exact z

private def speed (j : Bool × Fin L) : ℝ :=
  if j.1 then (j.2.val : ℝ) + 1 else -((j.2.val : ℝ) + 1)

private theorem speed_inj : Function.Injective (speed (L:=L)) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ e
  cases b <;> cases c <;> simp [speed] at e
  · exact Prod.ext rfl (Fin.ext e)
  · have h₁ : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have h₂ : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
    linarith
  · have h₁ : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have h₂ : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
    linarith
  · exact Prod.ext rfl (Fin.ext e)

def movingSites (s : ℝ) (i : Fin L) : ℂ := (speed (true,i) * s : ℝ)
def movingNodes (η s : ℝ) (j : Bool × Fin L) : ℂ := t η (speed j * s)

private theorem scaled_tendsto (j : Bool × Fin L) :
    Tendsto (fun s : ℝ => ((speed j * s : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
  have hc : Continuous (fun s : ℝ => ((speed j * s : ℝ) : ℂ)) := by fun_prop
  simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))

theorem movingSites_tendsto (i : Fin L) :
    Tendsto (fun s => movingSites s i) (𝓝[≠] 0) (𝓝 0) :=
  scaled_tendsto (true,i)

theorem movingNodes_tendsto (hη : 0 < η) (j : Bool × Fin L) :
    Tendsto (fun s => movingNodes η s j) (𝓝[≠] 0) (𝓝 0) := by
  have hz := scaled_tendsto j
  have hd := (continuous_sinh.tendsto _).comp (hz.add_const (η:ℂ))
  have hn := (continuous_sinh.tendsto _).comp hz
  simpa only [Function.comp_def, sinh_zero, zero_div] using!
    hn.div hd (by simpa only [zero_add] using pos_sinh hη)

private theorem regular_nodes (hη : 0 < η) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ j : Bool × Fin L,
      sinh (((speed j * s : ℝ) : ℂ) + η) ≠ 0 ∧
      sinh (2 * ((speed j * s : ℝ) : ℂ) + η) ≠ 0 := by
  apply eventually_all.mpr
  intro j
  have hz := scaled_tendsto j
  have h₁ := (continuous_sinh.tendsto _).comp (hz.add_const (η:ℂ))
  have h₂ := (continuous_sinh.tendsto _).comp ((hz.const_mul 2).add_const (η:ℂ))
  exact (h₁.eventually_ne (by simpa only [zero_add] using pos_sinh hη)).and
    (h₂.eventually_ne (by simpa only [mul_zero,zero_add] using pos_sinh hη))

theorem movingNodes_inj (hη : 0 < η) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), Function.Injective (movingNodes (L:=L) η s) := by
  filter_upwards [regular_nodes (L:=L) hη, self_mem_nhdsWithin] with s hr hs
  intro i j h
  exact speed_inj (mul_right_cancel₀ (show s ≠ 0 from hs)
    (t_inj hη (hr i).1 (hr j).1 h))

/-- At a node with the negative sign the two transfer matrices appear in
reverse order. Commutativity gives the same scalar as at the positive node. -/
theorem movingNodes_scalar (L M : ℕ) (hη : 0 < η) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ j : Bool × Fin L,
      ∃ u : ℝ, movingNodes η s j = t η u ∧ sinh ((u:ℂ) + η) ≠ 0 ∧
        ∃ c : ℂ, Bethe.inhomogeneousSectorTransfer L M η (movingSites s) (-(u:ℂ)) *
          Bethe.inhomogeneousSectorTransfer L M η (movingSites s) u = c • 1 := by
  filter_upwards [regular_nodes (L:=L) hη] with s hr
  rintro ⟨b,i⟩
  refine ⟨speed (b,i) * s, rfl, (hr (b,i)).1, ?_⟩
  have en : ((speed (false,i) * s : ℝ) : ℂ) = -movingSites s i := by
    simp [speed,movingSites]
    ring
  have hn := (hr (false,i)).2
  rw [en] at hn
  have h := Bethe.sectorTransfer_site_inversion (M:=M) (pos_sinh hη)
    (movingSites s) (0 : Fin 0 → ℂ) i (hr (true,i)).2 hn (fun j => j.elim0)
  cases b
  · rw [en,neg_neg, (Bethe.inhomogeneousSectorTransfer_commute L M η (pos_sinh hη)
      (movingSites s) (movingSites s i) (-movingSites s i)).eq]
    exact ⟨_,h⟩
  · exact ⟨_,h⟩

end XXZ.Step37.Reduce
