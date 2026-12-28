import Bridge.ColumnP
import AnnalsGibbs.ClaudeTBATayP4

/-!
Functions of n variables whose derivatives at 0 of order at most one in each variable vanish (`Taylor.Null`), for the comparison
of the columns with n temperature pairs with functions of b = β_1 + ⋯ + β_n, (6.8), 13c_distinct.tex:50-54, 82-91.

`null_source`: two sources with the same derivatives at 0 give the same function up to `Null`.  `null_series`: a function whose
derivatives ∂_S at 0 are the derivatives of order |S| of one function H is H(β_1 + ⋯ + β_n) up to `Null`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter Set
open scoped Topology Real ContDiff

namespace XXZ.AnnalsGibbs.TBA.Bridge.ImpZ
open XXZ.AnnalsGibbs.TBA.Taylor Distinct.ColumnTrace

/-! ### Functions of a source -/

section Source
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem source_tendsto {n : ℕ} {e : Fin n → 𝕜 → E} (c : E) (h0 : ∀ i, e i 0 = 0) (h : ∀ i, ContinuousAt (e i) 0) :
    Tendsto (fun β : Fin n → 𝕜 => c + ∑ i, e i (β i)) (𝓝 0) (𝓝 c) := by
  have h2 : Tendsto (fun β : Fin n → 𝕜 => c + ∑ i, e i (β i)) (𝓝 0) (𝓝 (c + ∑ _i : Fin n, 0)) := by
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => ?_)
    have h3 := (h i).tendsto
    rw [h0] at h3
    exact h3.comp ((continuous_apply i).tendsto' (0 : Fin n → 𝕜) 0 rfl)
  simpa using h2

/-- The derivative of f(c + Σ e_i(β_i)) in the first variable at β_1 = 0. -/
theorem source_step {n : ℕ} {f : E → F} {c : E} (hf : ContDiffAt 𝕜 ω f c) {e : Fin (n+1) → 𝕜 → E} {s : Fin (n+1) → E}
    (h0 : ∀ i, e i 0 = 0) (h : ∀ i, HasDerivAt (e i) (s i) 0) :
    ∀ᶠ β : Fin n → 𝕜 in 𝓝 0, HasDerivAt (fun t : 𝕜 => f (c + ∑ i, e i ((Fin.cons t β : Fin (n+1) → 𝕜) i)))
      (fderiv 𝕜 f (c + ∑ i : Fin n, e i.succ (β i)) (s 0)) 0 := by
  filter_upwards [(source_tendsto c (fun i : Fin n => h0 i.succ) fun i => (h i.succ).continuousAt).eventually
    (hf.eventually (by simp))] with β hβ
  have h4 : HasDerivAt (fun t : 𝕜 => c + (e 0 t + ∑ i : Fin n, e i.succ (β i))) (s 0) 0 := ((h 0).add_const _).const_add c
  have h5 : HasFDerivAt f (fderiv 𝕜 f (c + ∑ i : Fin n, e i.succ (β i))) (c + (e 0 0 + ∑ i : Fin n, e i.succ (β i))) := by
    rw [h0, zero_add]; exact (hβ.differentiableAt (by simp)).hasFDerivAt
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  exact h5.comp_hasDerivAt (0:𝕜) h4

/-- Let e_i and e'_i vanish at 0 and have the same derivative there.  Then f(c + Σ e_i(β_i)) and f(c + Σ e'_i(β_i)) have the same
derivatives at β = 0 of order at most one in each variable. -/
theorem null_source : ∀ {n : ℕ} {f : E → F} {c : E}, ContDiffAt 𝕜 ω f c → ∀ {e e' : Fin n → 𝕜 → E} {s : Fin n → E},
    (∀ i, e i 0 = 0) → (∀ i, e' i 0 = 0) → (∀ i, HasDerivAt (e i) (s i) 0) → (∀ i, HasDerivAt (e' i) (s i) 0) →
      Null n fun β : Fin n → 𝕜 => f (c + ∑ i, e i (β i)) - f (c + ∑ i, e' i (β i))
  | 0, f, c, _, e, e', s, _, _, _, _ => by change f (c + ∑ i : Fin 0, _) - f (c + ∑ i : Fin 0, _) = 0; simp
  | n+1, f, c, hf, e, e', s, h0, h0', h, h' => by
    have t := source_tendsto c h0 fun i => (h i).continuousAt
    have t' := source_tendsto c h0' fun i => (h' i).continuousAt
    have d := source_step hf h0 h
    have d' := source_step hf h0' h'
    have hc : ∀ {e : Fin (n+1) → 𝕜 → E}, (∀ i, e i 0 = 0) → Tendsto (fun β : Fin (n+1) → 𝕜 => c + ∑ i, e i (β i)) (𝓝 0) (𝓝 c) →
        ContinuousAt (fun β : Fin (n+1) → 𝕜 => f (c + ∑ i, e i (β i))) 0 := fun {e} h0 t => by
      have h1 := hf.continuousAt.tendsto.comp t
      have h2 : f c = f (c + ∑ i, e i ((0 : Fin (n+1) → 𝕜) i)) := by simp [h0]
      rw [h2] at h1; exact h1
    refine ⟨(hc h0 t).sub (hc h0' t'), ?_, ?_, ?_⟩
    · filter_upwards [d, d'] with β h1 h2 using (h1.sub h2).differentiableAt
    · refine (null_source hf (fun i => h0 i.succ) (fun i => h0' i.succ) (fun i => h i.succ) fun i => h' i.succ).congr
        (Eventually.of_forall fun β => ?_)
      unfold at0
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h0, h0', zero_add]
    · refine (null_source ((hf.fderiv_right (m := ω) (by simp)).clm_apply (contDiffAt_const (c := s 0))) (fun i => h0 i.succ)
        (fun i => h0' i.succ) (fun i => h i.succ) fun i => h' i.succ).congr ?_
      filter_upwards [d, d'] with β h1 h2
      exact ((h1.sub h2).deriv).symm

end Source

/-! ### Functions with given derivatives -/

theorem partial_cons {n : ℕ} {F : (Fin (n+1) → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) : ∀ᶠ β : Fin n → ℂ in 𝓝 0,
    HasDerivAt (fun s : ℂ => F (Fin.cons s β)) (Jets.partialAt (direction (0 : Fin (n+1))) F (consL n β)) 0 := by
  have h3 : Tendsto (consL n) (𝓝 0) (𝓝 0) := (consL n).continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [h3.eventually hF.eventually_analyticAt] with β hβ
  have h4 : HasDerivAt (fun s : ℂ => (Fin.cons s β : Fin (n+1) → ℂ)) (direction 0) 0 := by
    rw [hasDerivAt_pi]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [direction] using hasDerivAt_id' (0:ℂ)
    · simpa [direction, Pi.single_apply, Fin.succ_ne_zero j] using hasDerivAt_const (0:ℂ) (β j)
  have h5 : HasFDerivAt F (fderiv ℂ F (consL n β)) (Fin.cons (0:ℂ) β) := by
    rw [← consL_apply]; exact hβ.differentiableAt.hasFDerivAt
  exact h5.comp_hasDerivAt (0:ℂ) h4

/-- A function that is analytic at 0 and whose derivatives ∂_S F(0) vanish is in the ideal. -/
theorem null_jets : ∀ {n : ℕ} {F : (Fin n → ℂ) → ℂ}, AnalyticAt ℂ F 0 →
    (∀ l : List (Fin n), l.Nodup → dirFold (l.map direction) F 0 = 0) → Null n F
  | 0, F, _, h => h [] List.nodup_nil
  | n+1, F, hF, h => by
    have h0 : consL n 0 = 0 := map_zero _
    have h1 : AnalyticAt ℂ F (consL n 0) := by rwa [h0]
    have h2 : AnalyticAt ℂ (Jets.partialAt (direction (0 : Fin (n+1))) F) (consL n 0) := Jets.partial_analytic h1 _
    have e : ∀ l : List (Fin n), (l.map direction).map (consL n) = (l.map Fin.succ).map direction := fun l => by
      rw [List.map_map, List.map_map]; exact List.map_congr_left fun i _ => consL_dir i
    have hd := partial_cons hF
    refine ⟨hF.continuousAt, hd.mono fun β h => h.differentiableAt, ?_, ?_⟩
    · have e1 : at0 F = fun β => F (consL n β) := funext fun β => by rw [consL_apply]; rfl
      rw [e1]
      refine null_jets (h1.comp ((consL n).analyticAt 0)) fun l hl => ?_
      rw [(dirFold_comp (consL n) _ h1).self_of_nhds]
      beta_reduce
      rw [e, h0]
      exact h _ (hl.map (Fin.succ_injective n))
    · refine (null_jets (F := fun β => Jets.partialAt (direction (0 : Fin (n+1))) F (consL n β))
        (h2.comp ((consL n).analyticAt 0)) fun l hl => ?_).congr ?_
      · rw [(dirFold_comp (consL n) _ h2).self_of_nhds]
        beta_reduce
        rw [e, h0]
        have e3 : dirFold ((l.map Fin.succ).map direction) (Jets.partialAt (direction (0 : Fin (n+1))) F) =
            dirFold ((l.map Fin.succ).map direction ++ [direction 0]) F := by
          unfold dirFold; rw [List.foldr_append]; rfl
        rw [e3, (dirFold_perm List.perm_append_comm hF).self_of_nhds]
        refine h (0 :: l.map Fin.succ) ?_
        rw [List.nodup_cons]
        exact ⟨by simp [Fin.succ_ne_zero], hl.map (Fin.succ_injective n)⟩
      · filter_upwards [hd] with β h using h.deriv.symm

section Lin
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem dirFold_lin (c : ℂ) (l : List E) {f g : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    dirFold l (fun y => c * f y - g y) =ᶠ[𝓝 x] fun y => c * dirFold l f y - dirFold l g y := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    refine (partial_congr v ih).trans ?_
    filter_upwards [(dirFold_analytic l hf).eventually_analyticAt, (dirFold_analytic l hg).eventually_analyticAt] with y h1 h2
    have h3 := (h1.differentiableAt.hasFDerivAt.const_mul c).sub h2.differentiableAt.hasFDerivAt
    change fderiv ℂ (fun y => c * dirFold l f y - dirFold l g y) y v =
      c * fderiv ℂ (dirFold l f) y v - fderiv ℂ (dirFold l g) y v
    rw [show fderiv ℂ (fun y => c * dirFold l f y - dirFold l g y) y = _ from h3.fderiv]
    simp

end Lin

theorem dirFold_one (k : ℕ) (H : ℂ → ℂ) : dirFold (List.replicate k (1:ℂ)) H = iteratedDeriv k H := by
  induction k with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [List.replicate_succ, iteratedDeriv_succ]
    change Jets.partialAt 1 (dirFold (List.replicate k (1:ℂ)) H) = _
    rw [ih]; funext x; exact fderiv_apply_one_eq_deriv

/-- β ↦ β_1 + ⋯ + β_n. -/
def sumL (n : ℕ) : (Fin n → ℂ) →L[ℂ] ℂ := ∑ i, ContinuousLinearMap.proj i

theorem sumL_apply {n : ℕ} (β : Fin n → ℂ) : sumL n β = ∑ i, β i := by simp [sumL]

theorem dirFold_sum {n : ℕ} {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (l : List (Fin n)) :
    dirFold (l.map direction) (fun β : Fin n → ℂ => H (sumL n β)) 0 = iteratedDeriv l.length H 0 := by
  have h0 : sumL n 0 = 0 := map_zero _
  have e : (l.map direction).map (sumL n) = List.replicate l.length (1:ℂ) := by
    rw [List.map_map, List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    simp [sumL_apply, direction]
  rw [(dirFold_comp (sumL n) _ (by rwa [h0])).self_of_nhds]
  beta_reduce
  rw [e, h0, dirFold_one]

/-- If c ∂_S F(0) is the derivative of H of order |S| at 0 for every S, then cF(β) and H(β_1 + ⋯ + β_n) have the same
derivatives at 0 of order at most one in each variable. -/
theorem null_series {n : ℕ} {F : (Fin n → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (c : ℂ)
    (h : ∀ S : Finset (Fin n), c * Jets.mixed direction S F 0 = iteratedDeriv S.card H 0) :
    Null n fun β => c * F β - H (∑ i, β i) := by
  simp only [← sumL_apply]
  have h0 : sumL n 0 = 0 := map_zero _
  have hG : AnalyticAt ℂ (fun β => H (sumL n β)) 0 :=
    AnalyticAt.comp (g := H) (f := sumL n) (by rwa [h0]) ((sumL n).analyticAt 0)
  refine null_jets ((analyticAt_const.mul hF).sub hG) fun l hl => ?_
  rw [(dirFold_lin c _ hF hG).self_of_nhds]
  beta_reduce
  rw [dirFold_sum hH, ← List.toFinset_card_of_nodup hl, ← h, sub_eq_zero]
  congr 1
  have p : l.Perm (l.toFinset.sort (· ≤ ·)) :=
    ((Finset.sort_perm_toList _ _).trans (List.toFinset_toList hl)).symm
  rw [(dirFold_perm (p.map direction) hF).self_of_nhds, Jets.mixed, dirFold, List.foldr_map]

/-! ### Equality up to the ideal -/

/-- F - G is in the ideal and G is regular. -/
def Eqv (n : ℕ) (F G : (Fin n → ℂ) → ℂ) : Prop := (Null n fun β => F β - G β) ∧ Reg n G

theorem Eqv.mul {n : ℕ} {F G F' G' : (Fin n → ℂ) → ℂ} (h : Eqv n F G) (h' : Eqv n F' G') :
    Eqv n (fun β => F β * F' β) fun β => G β * G' β := by
  have r : Reg n F' := (h'.1.reg.add h'.2).congr (Eventually.of_forall fun β => by simp)
  exact ⟨((h.1.mul_right r).add (Null.mul_left h.2 h'.1)).congr (Eventually.of_forall fun β => by beta_reduce; ring),
    h.2.mul h'.2⟩

#print axioms null_source
#print axioms null_series
end XXZ.AnnalsGibbs.TBA.Bridge.ImpZ
end
