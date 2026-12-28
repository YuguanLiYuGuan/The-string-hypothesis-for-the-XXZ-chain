import XXZ.PhaseThreeGlueSource
import XXZ.FcSitesDense

/-! §2, lines 217–224. Chevalley's theorem for the simultaneous equations and
nonvanishing conditions. The polynomial encoding of a particular system
and the nonempty open set must still be supplied when applying the result. -/

namespace XXZ.Annals55.RegularLimit

open MvPolynomial Set
open Step61.Nearby.Glue.Projection

variable {σ τ : Type} [Fintype σ] [Fintype τ]

def HasSolutions (P D : Finset (MvPolynomial (σ ⊕ τ) ℂ)) (y : σ → ℂ) : Prop :=
  ∃ x : σ ⊕ τ → ℂ, (∀ i, x (.inl i) = y i) ∧
    (∀ p ∈ P, eval x p = 0) ∧ ∀ d ∈ D, eval x d ≠ 0

private def embed : σ ⊕ τ → σ ⊕ (τ ⊕ Unit) :=
  Sum.map id Sum.inl

/-- One extra variable inverts the product of the excluded factors. -/
theorem encode (P D : Finset (MvPolynomial (σ ⊕ τ) ℂ)) :
    ∃ F : Finset (MvPolynomial (σ ⊕ (τ ⊕ Unit)) ℂ), ∀ y : σ → ℂ,
      HasSolutions P D y ↔ pt y ∈ rangeSet F := by
  classical
  let d := ∏ p ∈ D, p
  let e : MvPolynomial (σ ⊕ (τ ⊕ Unit)) ℂ :=
    X (.inr (.inr ())) * rename embed d - 1
  refine ⟨insert e (P.image (rename embed)), fun y => ?_⟩
  rw [projects]
  constructor
  · rintro ⟨x,hx,hp,hd⟩
    have hn : eval x d ≠ 0 := by
      rw [show d = ∏ p ∈ D, p from rfl, map_prod]
      exact Finset.prod_ne_zero_iff.mpr hd
    let w : σ ⊕ (τ ⊕ Unit) → ℂ :=
      Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr) fun _ => (eval x d)⁻¹)
    have hw : w ∘ embed = x := by funext i; cases i <;> rfl
    refine ⟨w,hx,?_⟩
    intro p h
    rcases Finset.mem_insert.mp h with rfl | h
    · simp only [e,map_sub,map_mul,map_one,eval_X,eval_rename,hw]
      exact sub_eq_zero.mpr (inv_mul_cancel₀ hn)
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    rw [eval_rename,hw,hp q hq]
  · rintro ⟨w,hw,he⟩
    refine ⟨w ∘ embed,hw,?_,?_⟩
    · intro p hp
      rw [← eval_rename]
      exact he _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
    have hd := he e (Finset.mem_insert_self _ _)
    simp only [e,map_sub,map_mul,map_one,eval_X,eval_rename,sub_eq_zero] at hd
    have hn : eval (w ∘ embed) d ≠ 0 := right_ne_zero_of_mul (hd.trans_ne one_ne_zero)
    rw [show d = ∏ p ∈ D, p from rfl,map_prod] at hn
    exact Finset.prod_ne_zero_iff.mp hn

theorem generic (P D : Finset (MvPolynomial (σ ⊕ τ) ℂ))
    {U : Set (σ → ℂ)} (ho : IsOpen U) (hu : U.Nonempty)
    (hs : ∀ y ∈ U, HasSolutions P D y) :
    ∃ p : MvPolynomial σ ℂ, p ≠ 0 ∧
      Dense {y | eval y p ≠ 0} ∧ ∀ y, eval y p ≠ 0 → HasSolutions P D y := by
  obtain ⟨F,hF⟩ := encode P D
  have h (b : MvPolynomial σ ℂ) (hb : b ≠ 0) :
      ∃ y, eval y b ≠ 0 ∧ pt y ∈ rangeSet F := by
    obtain ⟨y,hy,hn⟩ := (Step37.fc_dense_nonzero hb).inter_open_nonempty U ho hu
    exact ⟨y,hn,(hF y).mp (hs y hy)⟩
  obtain ⟨p,hp,hp'⟩ := principal (constructible F) h
  exact ⟨p,hp,Step37.fc_dense_nonzero hp,fun y hy => (hF y).mpr (hp' y hy)⟩

omit [Fintype σ] in
/-- Exponentiated physical coordinates can be restricted independently
to arbitrary infinite sets, including intervals or arcs. -/
theorem avoid_on_product (p : MvPolynomial σ ℂ) (hp : p ≠ 0)
    (A : σ → Set ℂ) (ha : ∀ i, (A i).Infinite) :
    ∃ y : σ → ℂ, (∀ i, y i ∈ A i) ∧ eval y p ≠ 0 := by
  by_contra! he
  apply hp
  apply MvPolynomial.funext_set A ha
  exact fun y hy => (he y fun i => hy i (mem_univ i)).trans (map_zero _).symm

/-- A finite separating list of evaluations, with a nonempty principal
open set of coefficients on which all the linear combinations differ. -/
theorem separate {I : Type} [Fintype I] {X : Type} [Nonempty X]
    {f : I → X → ℂ} (hf : Function.Injective f) :
    ∃ (u : I × I → X) (p : MvPolynomial (I × I) ℂ), p ≠ 0 ∧
      ∀ c, eval c p ≠ 0 → Function.Injective (fun i => ∑ k, c k * f i (u k)) := by
  classical
  have h (k : I × I) : ∃ x : X, k.1 ≠ k.2 → f k.1 x ≠ f k.2 x := by
    by_cases he : k.1 = k.2
    · exact ⟨Classical.arbitrary _,fun hn => (hn he).elim⟩
    exact (Function.ne_iff.mp (hf.ne he)).imp (fun _ hx _ => hx)
  choose u hu using h
  let F (i : I) : MvPolynomial (I × I) ℂ := ∑ k, MvPolynomial.X k * C (f i (u k))
  let E := Finset.univ.filter (fun k : I × I => k.1 ≠ k.2)
  have he (k : I × I) (hk : k ∈ E) : F k.1 - F k.2 ≠ 0 := by
    intro hv
    have hd := congrArg (eval (fun j : I × I => if j = k then (1:ℂ) else 0))
      (sub_eq_zero.mp hv)
    exact hu k (Finset.mem_filter.mp hk).2 (by simpa [F,ite_mul] using hd)
  refine ⟨u,∏ k ∈ E, (F k.1 - F k.2),Finset.prod_ne_zero_iff.mpr he,?_⟩
  intro c hc i j hij
  by_contra hn
  rw [map_prod,Finset.prod_ne_zero_iff] at hc
  have hne := hc (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  apply hne
  simpa only [F,map_sub,map_sum,map_mul,eval_X,eval_C,sub_eq_zero] using hij

#print axioms separate
#print axioms generic
#print axioms avoid_on_product

end XXZ.Annals55.RegularLimit

