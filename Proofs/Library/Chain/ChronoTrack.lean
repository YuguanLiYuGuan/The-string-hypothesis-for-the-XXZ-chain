import ChronoDensity

/-! On the half-open interval preceding the last hop, the trajectory is
unchanged. From the last hop onward it is the final configuration. This
splits the diagonal energy integral into two ordinary set integrals. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original
open Step61.Site.Fusion.Spin.Pass
namespace Chronology
open EventTimes

variable {L k : ℕ} {x y : Bits L} {w : List (HopEvent L)} {e : HopEvent L}

theorem track_final (h : HopChain x y w) {r : ℝ} (hr : ∀ a ∈ w, a.2.1 ≤ r) :
    track y w r = x := by
  have hp : prefixAt w r = w :=
    List.filter_eq_self.mpr fun a ha => decide_eq_true (hr a ha)
  funext i
  have hs : (if x i then 1 else 0 : ℤ) = afterEvents y w i := h.site_balance i
  simp only [track, hp, ← hs]
  cases x i <;> simp

theorem track_nil (y : Bits L) (r : ℝ) : track y [] r = y :=
  track_final (.nil y) (by simp)

theorem unsnoc (h : HopChain x y (w ++ [e])) :
    ∃ u : Bits L, HopChain u y w ∧ IsHop e x u := by
  obtain ⟨u,hu,he⟩ := h.split w.length
  rw [List.take_left] at hu
  rw [List.drop_left] at he
  refine ⟨u,hu,?_⟩
  cases he with
  | cons step tail =>
    cases tail
    exact step

theorem track_integral_snoc (D : Bits L → ℝ) (h : HopChain x y (w ++ [e]))
    {T : ℝ} (hs : e.2.1 ∈ Ioo 0 T) (ho : ∀ a ∈ w, a.2.1 < e.2.1)
    (hi : IntegrableOn (fun r => D (track y w r)) (Ico 0 e.2.1)) :
    IntegrableOn (fun r => D (track y (w ++ [e]) r)) (Ico 0 T) ∧
      (∫ r in Ico 0 T, D (track y (w ++ [e]) r)) =
      (∫ r in Ico 0 e.2.1, D (track y w r)) + (T-e.2.1) * D x := by
  let f := fun r => D (track y (w ++ [e]) r)
  have hl : EqOn f (fun r => D (track y w r)) (Ico 0 e.2.1) := by
    intro r hr
    apply congrArg D
    funext i
    have hp : prefixAt (w ++ [e]) r = prefixAt w r := by
      rw [prefixAt, List.filter_append, List.filter_cons, ite_eq_right (by
        simp [not_le.mpr hr.2]), List.filter_nil, List.append_nil]
      rfl
    unfold track
    rw [hp]
  have hr : EqOn f (fun _ => D x) (Ico e.2.1 T) := by
    intro r hr
    exact congrArg D (track_final h (by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact (ho _ ha).le.trans hr.1
      · rw [List.mem_singleton.mp ha]
        exact hr.1))
  have il := hi.congr_fun hl.symm measurableSet_Ico
  have ic : IntegrableOn (fun _ : ℝ => D x) (Ico e.2.1 T) := integrableOn_const (by simp)
  have ir := ic.congr_fun hr.symm measurableSet_Ico
  have hd : Disjoint (Ico 0 e.2.1) (Ico e.2.1 T) :=
    disjoint_left.mpr fun _ h1 h2 => h1.2.not_ge h2.1
  rw [← Ico_union_Ico_eq_Ico hs.1.le hs.2.le]
  refine ⟨il.union ir,?_⟩
  rw [setIntegral_union hd measurableSet_Ico il ir, setIntegral_congr_fun measurableSet_Ico hl,
    setIntegral_congr_fun measurableSet_Ico hr, setIntegral_const, Real.volume_real_Ico,
    max_eq_left (sub_nonneg.mpr hs.2.le), smul_eq_mul]

theorem density_zero (b z Δ T : ℝ) (a : Labels L k) (t : Times k)
    (h : ¬ HopChain x y (word a t)) : density b z Δ L k T x y a t = 0 := by
  induction k generalizing T x with
  | zero =>
    have hn : x ≠ y := by
      rintro rfl
      exact h (by simp [word,HopChain.nil])
    simp [density,hn]
  | succ k ih =>
    rw [word_succ] at h
    rw [density]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [entry]
    split
    next he =>
      exact mul_eq_zero_of_right _ (ih _ _ _ fun hu => h (hu.snoc he))
    next => exact zero_mul _

theorem density_chain {b : ℝ} (hb : 0 ≤ b) (z Δ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (a : Labels L k) (t : Times k) (ht : ∀ i, t i ∈ Ioo 0 T) (ho : StrictMono t)
    (h : HopChain x y (word a t)) :
    IntegrableOn (fun r => diagonalEnergy b z Δ (track y (word a t) r)) (Ico 0 T) ∧
    density b z Δ L k T x y a t = ENNReal.ofReal
      (b ^ k * Real.exp (∫ r in Ico 0 T, diagonalEnergy b z Δ (track y (word a t) r))) := by
  induction k generalizing T x with
  | zero =>
    simp only [word,List.ofFn_zero] at h ⊢
    cases h
    simp only [track_nil,density,ite_true,pow_zero,one_mul,setIntegral_const,
      Real.volume_real_Ico, sub_zero,max_eq_left hT,smul_eq_mul]
    exact ⟨integrableOn_const (by simp),trivial⟩
  | succ k ih =>
    rw [word_succ] at h ⊢
    obtain ⟨u,hu,he⟩ := unsnoc h
    have hs := ht (Fin.last k)
    have ht' (i : Fin k) : Fin.init t i ∈ Ioo 0 (t (Fin.last k)) :=
      ⟨(ht i.castSucc).1, ho (Fin.castSucc_lt_last i)⟩
    have ho' : StrictMono (Fin.init t) :=
      fun _ _ hij => ho (Fin.castSucc_lt_castSucc_iff.mpr hij)
    obtain ⟨hi,hd⟩ := ih hs.1.le (Fin.init a) (Fin.init t) ht' ho' hu
    have hlt : ∀ c ∈ word (Fin.init a) (Fin.init t), c.2.1 < t (Fin.last k) := by
      intro c hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      exact (ht' i).2
    obtain ⟨hi',hint⟩ := track_integral_snoc (diagonalEnergy b z Δ) h hs hlt hi
    refine ⟨hi',?_⟩
    rw [density, Finset.sum_eq_single u]
    · have he' : entry b x u (a (Fin.last k)) = ENNReal.ofReal b := ite_eq_left he
      rw [he',hd,hint, Real.exp_add, pow_succ]
      dsimp only
      rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      ring
    · intro v _ hv
      exact mul_eq_zero_of_right _ (density_zero b z Δ _ _ _ fun hv' => hv (end_unique hv' hu))
    · simp

end Chronology

end XXZ.AnnalsGibbs.Original
