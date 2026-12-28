import StringsIX.UniformSector
import AnnalsGibbs.GibbsSector
import AnnalsGibbs.Inversion

/-! One exponent for a compact family of couplings. For fixed
coupling, estimates for every sequence of sector choices imply a
common exponent, by the diagonal argument for finite sectors. The
norm bound on energies then supplies a neighbourhood of each
coupling where at least half that exponent survives. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs.Gibbs AnnalsGibbs.Inversion Filter Finset
open scoped Topology
set_option maxHeartbeats 1450000

theorem positive_finite {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i ∈ s, c ≤ x i := by
  by_cases he : s.Nonempty
  · obtain ⟨i,hi,h⟩ := exists_min_image s x he
    exact ⟨_,hx i hi,h⟩
  exact ⟨1,one_pos,fun i hi => (he ⟨i,hi⟩).elim⟩

theorem weight_compare {I : Type} [Fintype I] (b c R : ℝ) (E : I → ℝ)
    (h : ∀ i, |(c-b)*E i| ≤ R) (i : I) :
    boltzmann (fun j => -b*E j) i ≤
      Real.exp (2*R) * boltzmann (fun j => -c*E j) i := by
  let : Nonempty I := ⟨i⟩
  have ht (j : I) : Real.exp (-c*E j) ≤ Real.exp R * Real.exp (-b*E j) := by
    rw [← Real.exp_add,Real.exp_le_exp]; linarith [(abs_le.mp (h j)).1]
  have hu : Real.exp (-b*E i) ≤ Real.exp R * Real.exp (-c*E i) := by
    rw [← Real.exp_add,Real.exp_le_exp]; linarith [(abs_le.mp (h i)).2]
  have hv : ∑ j, Real.exp (-c*E j) ≤ Real.exp R * ∑ j, Real.exp (-b*E j) := by
    rw [Finset.mul_sum]; exact sum_le_sum fun j _ => ht j
  unfold boltzmann
  rw [← mul_div_assoc,div_le_div_iff₀ (sum_weight_pos _) (sum_weight_pos _)]
  refine (mul_le_mul hu hv (sum_weight_pos _).le (by positivity)).trans_eq ?_
  rw [two_mul,Real.exp_add]; ring

theorem shrink_rate {m : ℕ → ℝ} {A γ : ℝ} (hg : 0 < γ)
    (hb : ∀ᶠ L : ℕ in atTop, m L ≤ A*Real.exp (-γ*L)) :
    ∀ᶠ L : ℕ in atTop, m L ≤ Real.exp (-(γ/2)*L) := by
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr (half_pos hg))
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have ht := h.const_mul A
  rw [mul_zero] at ht
  filter_upwards [hb, ht.eventually (gt_mem_nhds zero_lt_one)] with L hl ha
  change A * Real.exp (-(γ/2)*L) < 1 at ha
  refine hl.trans ?_
  rw [show -γ*(L:ℝ) = -(γ/2)*L + -(γ/2)*L by ring,
    Real.exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le ha.le

variable {T : Type} [Nonempty T] {ι : T → ℕ → Type} [∀ t L, Fintype (ι t L)]
  (E : ∀ t L, ι t L → ℝ) (F : ∀ t L, ι t L → ℂ)

def mean_error (c : ℝ) (t : T) (L : ℕ) :=
  ∑ i, boltzmann (fun j => -c*E t L j) i * ‖F t L i‖

theorem uniform_choices (f : T → ℕ → ℝ)
    (h : ∀ u : ℕ → T, ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ L : ℕ in atTop,
      f (u L) L ≤ Real.exp (-γ*L)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ L : ℕ in atTop, ∀ t : T, f t L ≤ Real.exp (-γ*L) := by
  let P (k : ℕ) (_ : ℝ) (L : ℕ) (t : T) := f t L ≤ Real.exp (-(1/((k:ℝ)+1))*L)
  have hall (u : ℕ → T) (_ : ∀ L, u L ∈ (Set.univ : Set T)) :
      ∃ k, ∀ ε > 0, ∀ᶠ L in atTop, P k ε L (u L) := by
    obtain ⟨γ,hγ,hg⟩ := h u
    obtain ⟨k,hk⟩ := exists_nat_gt (1/γ)
    have hc : 1/((k:ℝ)+1) ≤ γ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ hγ).mp hk]
    refine ⟨k,fun ε _ => hg.mono fun L hL => hL.trans (Real.exp_le_exp.mpr ?_)⟩
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc) (by positivity)
  obtain ⟨k,hk⟩ := Ensemble.simultaneous (S:=fun _ => Set.univ) P (fun _ => Set.univ_nonempty) hall
  exact ⟨1/((k:ℝ)+1),by positivity,(hk 1 one_pos).mono fun L hL t => hL t trivial⟩

theorem uniform_coupling {C : ℝ} (c : T → ℝ) (hc : IsCompact (Set.range c))
    (he : ∀ᶠ L : ℕ in atTop, ∀ t i, |E t L i| ≤ C * L)
    (h : ∀ b : ℝ, ∀ u : ℕ → T, ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ L : ℕ in atTop,
      mean_error E F b (u L) L ≤ Real.exp (-γ*L)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ L : ℕ in atTop, ∀ t : T,
      mean_error E F (c t) t L ≤ Real.exp (-γ*L) := by
  classical
  choose γ hγ hg using fun b => uniform_choices (mean_error E F b) (h b)
  let U (b : ℝ) := {a : ℝ | |b-a| * C < γ b/4}
  have ho (b : ℝ) : IsOpen (U b) := isOpen_lt
    (show Continuous (fun a : ℝ => |b-a| * C) by fun_prop) continuous_const
  have hu : Set.range c ⊆ ⋃ b, U b := by
    intro b _
    refine Set.mem_iUnion.mpr ⟨b,?_⟩
    change |b-b| * C < γ b/4
    rw [sub_self,abs_zero,zero_mul]
    exact div_pos (hγ b) (by norm_num)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U ho hu
  obtain ⟨δ,hδ,hl⟩ := positive_finite s (fun b => γ b/2) (fun b _ => half_pos (hγ b))
  refine ⟨δ,hδ,?_⟩
  have hh : ∀ᶠ L : ℕ in atTop, ∀ b ∈ s, ∀ t : T,
      mean_error E F b t L ≤ Real.exp (-γ b*L) :=
    (eventually_all_finset s).mpr (fun b _ => hg b)
  filter_upwards [hh,he] with L hh he t
  obtain ⟨b,hb,hU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_range_self t))
  have hR (i : ι t L) : |(b-c t)*E t L i| ≤ γ b/4 * L := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (he t i) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_lt (show |b-c t| * C < γ b/4 from hU)) (Nat.cast_nonneg _)
  have h₁ : mean_error E F (c t) t L ≤ Real.exp (2*(γ b/4*L)) * mean_error E F b t L := by
    unfold mean_error
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_compare _ _ _ _ hR i) (norm_nonneg _)
  refine h₁.trans ((mul_le_mul_of_nonneg_left (hh b hb t) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp,show 2*(γ b/4*(L:ℝ)) + -γ b*L = -(γ b/2)*L by ring]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (hl b hb)) (Nat.cast_nonneg _)

#print axioms XXZ.StringsIX.Segment.Plane.weight_compare
#print axioms XXZ.StringsIX.Segment.Plane.uniform_choices
#print axioms XXZ.StringsIX.Segment.Plane.uniform_coupling
end XXZ.StringsIX.Segment.Plane
end
