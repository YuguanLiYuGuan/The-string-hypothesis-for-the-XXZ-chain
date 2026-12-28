import XXZ.PhaseFourGAnglePotentialCover

/-! Step 70, step70_assignment.md §§4–5. Translate real-level
spacing into spacing of the zero projections on the same component.
This avoids making an assumption on the number of roots of the
polynomial inside a short interval. -/
noncomputable section
open Set Metric Filter MeasureTheory Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Assignment.Discs Harmonic Fusion
open Contour Contour.Extension Rouche Phase
attribute [local instance] XXZ.Step70.Harmonic.period

variable {n : ℕ} {f : ℂ → ℂ} {l M b r c C σ : ℝ} {K : Set ℂ}

def phaseCount (f : ℂ → ℂ) (K : Set ℂ) :=
  (Rouche.count (fun w => 1+f w) K).toNat

theorem packed_zeros (h : Phase.Band f σ n l M r c C)
    (hK : IsCompact K) (hb : 0 < b) (hr : b < r)
    (hloc : ∀ z ∈ K, ∃ a ∈ Icc (l+b) (M-b), z ∈ closedBall (a:ℂ) (min b (c*b/C)))
    (hz : ∀ z ∈ frontier K, 1+f z ≠ 0) (hsmall : n*C*fusionError n ≤ 1/4) :
    ∃ y : Fin (phaseCount f K) → ℂ,
      (∀ k, y k ∈ K) ∧ Spaced Finset.univ (fun _ => ()) (Complex.re ∘ y) (n*(2*C)) := by
  obtain ⟨E,x,hc,he,hs,hx⟩ := h.numbering hK hb hr hloc hz
  let t : Fin (phaseCount f K) ≃ ↥E :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe E).trans hc)).symm
  let y := fun k => (t k : ℂ)
  have hy (k) : y k ∈ E := (t k).2
  have hh : 0 < (n:ℝ)*C := mul_pos h.size h.upper
  refine ⟨y,fun k => ((he _).mp (hy k)).1,?_⟩
  rw [show (n:ℝ)*(2*C) = 2*(n*C)/1 by ring]
  refine Spaced.of_centers (c:=x ∘ y) hh one_pos ?_ ?_
  · intro i _ j _ _ hne
    exact hs _ (hy i) _ (hy j) rfl (fun heq => hne (t.injective (Subtype.ext heq)))
  intro i _
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hh.le) hsmall
  have hv := (hx _ (hy i)).2.2
  rw [dist_eq_norm] at hv
  simpa only [Function.comp_apply,Complex.sub_re,Complex.ofReal_re] using
    (Complex.abs_re_le_norm _).trans hv

end XXZ.Step70.Angles.Potential
end

noncomputable section
open Set Metric Real
open scoped Classical
namespace XXZ.Step70.Angles.Potential
open Assignment Assignment.Discs

variable {n : ℕ} {p D R C : ℝ} {ι : Type*} {F : Family p ι} {V : Finset (Set ℂ)}
  {f : ℂ → ℂ}

theorem bound_phase (hv : F.Valid) (hC : 0 ≤ C) (hV : V ⊆ F.pieces)
    (hp : ∀ K ∈ V, ∃ y : Fin (phaseCount f K) → ℂ,
      (∀ k, y k ∈ K) ∧ Spaced Finset.univ (fun _ => ()) (Complex.re ∘ y) (n*C)) :
    ∀ K ∈ V, (phaseCount f K:ℝ) ≤
      4*(n*C)*(∑ i ∈ labels F.indices F.pos K, F.radius i)+1 := by
  intro K hK
  obtain ⟨y,hy,hs⟩ := hp K hK
  have hm := Discs.connected hv.radius_nonneg (hV hK)
  obtain ⟨w,hw⟩ := hm.nonempty
  have hc := fun (z : ℂ) (hz : z ∈ K) => Discs.cover hv.radius_nonneg (hV hK) hz
  have hr (i) (hi : i ∈ labels F.indices F.pos K) : 0 ≤ F.radius i :=
    hv.radius_nonneg i (labels_subset hi)
  have h₀ := hs.count (a:=w.re) (mul_nonneg (Nat.cast_nonneg n) hC)
    (mul_nonneg zero_le_two (Finset.sum_nonneg hr)) (by
      intro k _
      have hb := connected_diameter hm.isPreconnected hc hr (hy k) hw
      rw [dist_eq_norm] at hb
      simpa only [Function.comp_apply,Complex.sub_re] using (Complex.abs_re_le_norm _).trans hb)
  simp only [Fintype.card_unit,Finset.card_univ,Fintype.card_fin,Nat.cast_one,one_mul] at h₀
  linarith

theorem bound_exceptional (hn : 0 < n) (hv : F.Valid) (hC : 0 ≤ C) (hV : V ⊆ F.pieces)
    (hs : F.Sizes D ((log n)^4) n (radiusCost R)) (hη : F.eta = minRadius n)
    (hp : ∀ K ∈ V, ∃ y : Fin (phaseCount f K) → ℂ,
      (∀ k, y k ∈ K) ∧ Spaced Finset.univ (fun _ => ()) (Complex.re ∘ y) (n*C)) :
    (∑ K ∈ V.filter F.Exceptional, (phaseCount f K:ℝ))/n ≤
      ComponentTable.coverError (Family.bigCoeff D) (Family.smallCoeff D) C n R := by
  let S := V.filter F.Exceptional
  have h₁ : S ⊆ V := Finset.filter_subset _ _
  have h₂ := hs.disjoint_sum hv (h₁.trans hV)
  rw [hη] at h₂
  have h₃ := hs.exceptional_card (h₁.trans hV) (fun _ h => (Finset.mem_filter.mp h).2)
  have h₄ := Finset.sum_le_sum (s:=S) fun _ h => bound_phase hv hC hV hp _ (h₁ h)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one] at h₄
  have h₅ := h₄.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity)) h₃)
  apply (div_le_div_of_nonneg_right h₅ (Nat.cast_nonneg n)).trans
  rw [add_div,ComponentTable.coverError]
  exact add_le_add (le_of_eq (by
    unfold ComponentTable.coverRadius
    have hn' := (Nat.cast_pos.mpr hn : 0 < (n:ℝ)).ne'
    field_simp)) le_rfl

end XXZ.Step70.Angles.Potential
end

noncomputable section
open scoped Classical
namespace XXZ.Step70.Angles.Potential

theorem selected_difference {ι : Type*} (V : Finset ι) (p : ι → Prop) (u v k : ι → ℕ)
    (h : ∀ i ∈ V, v i ≤ u i ∧ u i ≤ v i + k i ∧ (¬ p i → k i ≤ 1)) (n : ℕ) :
    let S := V.filter (fun i => ¬ p i ∧ v i < u i)
    |(S.card:ℝ)/n - (((∑ i ∈ V, u i):ℝ)/n - ((∑ i ∈ V, v i):ℝ)/n)| ≤
      (∑ i ∈ V.filter p, (k i:ℝ))/n := by
  let q := fun i => ¬ p i ∧ v i < u i
  let S := V.filter q
  have ha : S.card + ∑ i ∈ V, v i ≤ ∑ i ∈ V, u i := by
    rw [show S.card = ∑ i ∈ V, if q i then (1:ℕ) else 0 by simp [S],
      ←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h1,_,_⟩ := h i hi
    simp only [q]
    split <;> omega
  have hb : ∑ i ∈ V, u i ≤ S.card + (∑ i ∈ V, v i) + (∑ i ∈ V.filter p, k i) := by
    rw [show S.card = ∑ i ∈ V, if q i then (1:ℕ) else 0 by simp [S],
      Finset.sum_filter,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h1,h2,h3⟩ := h i hi
    by_cases hp : p i
    · simpa [q,hp] using h2
    simp only [q,hp,ite_false,not_false_eq_true,true_and]
    specialize h3 hp
    split <;> omega
  have h₁ : (S.card:ℝ) + ((∑ i ∈ V, v i):ℝ) ≤ ((∑ i ∈ V, u i):ℝ) := by exact_mod_cast ha
  have h₂ : ((∑ i ∈ V, u i):ℝ) ≤
      (S.card:ℝ) + ((∑ i ∈ V, v i):ℝ) + ∑ i ∈ V.filter p, (k i:ℝ) := by exact_mod_cast hb
  dsimp only
  rw [←sub_div,←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  change |(S.card:ℝ) - _| ≤ _
  rw [abs_of_nonpos (by linarith)]
  linarith

end XXZ.Step70.Angles.Potential
end

noncomputable section
open Set Metric Filter MeasureTheory Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Assignment Assignment.Discs Harmonic Fusion Contour Contour.Extension Rouche Phase
attribute [local instance] XXZ.Step70.Harmonic.period

variable {n : ℕ} {f : ℂ → ℂ} {l M b r c C σ δ ρ : ℝ} {K : Set ℂ}
  {ι : Type*} {p D R : ℝ} {F : Family p ι}

theorem member_location (hs : F.short r) (hK : K ∈ F.chosen l M r)
    (hr : 2*r ≤ δ) (hh : 2*r ≤ min b (c*b/C)) (hb : b ≤ δ) :
    ∀ z ∈ K, ∃ a ∈ Icc (l-2*δ+b) (M+2*δ-b),
      z ∈ closedBall (a:ℂ) (min b (c*b/C)) := by
  intro z hz
  obtain ⟨a,ha,_,hd⟩ := enlarged_iff.mp (hs.enlarged hr hh hK hz)
  exact ⟨a,⟨by linarith [ha.1],by linarith [ha.2]⟩,hd⟩

theorem selected_estimate (h : Phase.Band f σ n (l-2*δ) (M+2*δ) ρ c C)
    (hv : F.Valid) (hs : F.short r) (hd : F.Sizes D ((log n)^4) n (radiusCost R))
    (hη : F.eta = minRadius n) (hr : 2*r ≤ δ) (hh : 2*r ≤ min b (c*b/C))
    (hb : 0 < b) (hb' : b ≤ δ) (hr' : b < ρ)
    (hsmall : n*C*fusionError n ≤ 1/4)
    (u v : Set ℂ → ℕ)
    (hz : ∀ K ∈ F.chosen l M r, ∀ z ∈ frontier K, 1+f z ≠ 0)
    (hn : ∀ K ∈ F.chosen l M r, v K ≤ u K ∧ u K ≤ v K + phaseCount f K ∧
      (¬ F.Exceptional K → phaseCount f K ≤ 1)) :
    let V := F.chosen l M r
    let S := V.filter (fun K => ¬ F.Exceptional K ∧ v K < u K)
    |(S.card:ℝ)/n - (((∑ K ∈ V, u K):ℝ)/n - ((∑ K ∈ V, v K):ℝ)/n)| ≤
      ComponentTable.coverError (Family.bigCoeff D) (Family.smallCoeff D) (2*C) n R := by
  apply (selected_difference (F.chosen l M r) F.Exceptional u v (phaseCount f) hn n).trans
  refine bound_exceptional (Nat.cast_pos.mp h.size) hv (mul_pos zero_lt_two h.upper).le
    Family.chosen_subset hd hη ?_
  intro K hK
  exact packed_zeros h (hv.compact (Family.chosen_subset hK)) hb hr'
    (member_location hs hK hr hh hb') (hz K hK) hsmall

end XXZ.Step70.Angles.Potential
end
