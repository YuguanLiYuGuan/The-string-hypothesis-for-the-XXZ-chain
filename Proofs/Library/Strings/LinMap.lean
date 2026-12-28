import StringsIX.RatTrace
import StringsIX.SinCoordinates

/-! The projection and packing arguments are specialised from
XXZ.PhaseFourSiteStripProjection with removable weights in the limit. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Complex Function Module Filter
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open scoped Topology
variable {M k : ℕ} {η z : ℂ}
def pZ (z : ℂ) (k : ℕ) := Q.Generic.ABA.Limit.s z (k * I)
theorem pZ_zero (z : ℂ) : pZ z 0 = 0 := by
  by_cases h : z = 0
  · simp [pZ,h,Q.Generic.ABA.Limit.s_zero]
  simp [pZ,Q.Generic.ABA.Limit.s_ne h]
theorem pZ_scale (hz : z ≠ 0) (k : ℕ) : pZ z k = z⁻¹ * Spin.p (z*I) k := by
  rw [pZ,Q.Generic.ABA.Limit.s_ne hz,Spin.p]; ring_nf
theorem pZ_cont (k : ℕ) : ContinuousAt (fun z => pZ z k) 0 :=
  (Q.Generic.ABA.Limit.s_analytic 0 _).continuousAt
def projectionZ (M : ℕ) (η : ℂ) : Before M →ₗ[ℂ] After M where
  toFun f q := pZ η (M+1-q.2.val) * coeff f q.1.val q.2.val +
    pZ η q.2.val * coeff f (q.1.val+1) (q.2.val-1)
  map_add' f g := by funext q; simp [coeff];ring
  map_smul' b f := by funext q; simp [coeff];ring

theorem projectionZ_zero {f : Before M} (h : projectionZ M η f = 0)
    (hp : ∀ j, 0<j → j≤M+1 → pZ η j ≠ 0)
    (hz : coeff f 0 M = 0) : f=0 := by
  have he (k l : ℕ) (hk : k<M) (hl : l≤M+1) :
      pZ η (M+1-l)*coeff f k l + pZ η l*coeff f (k+1) (l-1) = 0 :=
    congrFun h (⟨k,hk⟩,⟨l,by omega⟩)
  have lo (l k : ℕ) (hkl : k+l<M) : coeff f k l = 0 := by
    induction l generalizing k with
    | zero =>
      have H := he k 0 (by omega) (by omega)
      rw [pZ_zero,zero_mul,add_zero] at H
      exact (mul_eq_zero.mp H).resolve_left (hp _ (by omega) (by omega))
    | succ l ih =>
      have H := he k (l+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel,ih (k+1) (by omega),mul_zero,add_zero] at H
      exact (mul_eq_zero.mp H).resolve_left (hp _ (by omega) (by omega))
  have up (k l : ℕ) (h₁ : k≤M) (h₂ : l≤M) (h₃ : M≤k+l) : coeff f k l = 0 := by
    induction k generalizing l with
    | zero => rwa [show l=M by omega]
    | succ k ih =>
      have H := he k (l+1) (by omega) (by omega)
      have h₄ : pZ η (M+1-(l+1))*coeff f k (l+1)=0 := by
        rcases h₂.eq_or_lt with e|e
        · simp [e,pZ_zero]
        rw [ih (l+1) (by omega) (by omega) (by omega),mul_zero]
      rw [Nat.add_sub_cancel,h₄,zero_add] at H
      exact (mul_eq_zero.mp H).resolve_left (hp _ (by omega) (by omega))
  funext q
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := q
  have H : coeff f k l = 0 := (lt_or_ge (k+l) M).elim (lo l k) (up k l (by omega) (by omega))
  unfold coeff at H
  have e₁ : (⟨min k M,by omega⟩ : Fin (M+1)) = ⟨k,hk⟩ := Fin.ext (min_eq_left (by omega))
  have e₂ : (⟨min l M,by omega⟩ : Fin (M+1)) = ⟨l,hl⟩ := Fin.ext (min_eq_left (by omega))
  rw [e₁,e₂] at H
  exact H

def augmentedZ (M : ℕ) (η : ℂ) : Before M →ₗ[ℂ] (ℂ × After M) where
  toFun f := (coeff f 0 M,projectionZ M η f)
  map_add' f g := by simp [coeff]
  map_smul' b f := by simp [coeff]

theorem projectionZ_rank (hp : ∀ j, 0<j → j≤M+1 → pZ η j ≠ 0) :
    Surjective (projectionZ M η) ∧ finrank ℂ (LinearMap.ker (projectionZ M η))=1 := by
  have hi : Injective (augmentedZ M η) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    exact projectionZ_zero (congrArg Prod.snd hf) hp (congrArg Prod.fst hf)
  have he : finrank ℂ (Before M) = 1+finrank ℂ (After M) := by
    simp [Before,After]
    ring
  have hs : Surjective (augmentedZ M η) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_prod,Module.finrank_self,he])).mp hi
  have hs' : Surjective (projectionZ M η) := by
    intro f
    obtain ⟨g,hg⟩ := hs (0,f)
    exact ⟨g,congrArg Prod.snd hg⟩
  have hd := (projectionZ M η).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs',finrank_top,he] at hd
  exact ⟨hs',by omega⟩
def wtZ (M : ℕ) (η : ℂ) : ℕ → ℂ :=
  Nat.rec 1 (fun k a => -a * pZ η (k+1)/pZ η (M-k))

theorem wtZ_step (M k : ℕ) (η : ℂ) :
    wtZ M η (k+1) = -wtZ M η k * pZ η (k+1)/pZ η (M-k) := rfl
def RegularZ (M : ℕ) (η : ℂ) := ∀ j, 0<j → j≤M+1 → pZ η j ≠ 0
theorem regular_at_zero (M : ℕ) : RegularZ M 0 := by
  intro j hj _
  simp [pZ,Q.Generic.ABA.Limit.s_zero,hj.ne']
theorem wtZ_ne (hp : RegularZ M η) (hk : k≤M) : wtZ M η k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih =>
    rw [wtZ_step]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (ih (by omega)))
      (hp _ (by omega) (by omega))) (hp _ (by omega) (by omega))

theorem wtZ_succ (hp : RegularZ M η) (hk : k<M) :
    pZ η (M-k) * wtZ M η (k+1) = -wtZ M η k * pZ η (k+1) := by
  rw [wtZ_step,mul_div_cancel₀ _ (hp _ (by omega) (by omega))]

def packZ (M : ℕ) (η : ℂ) : EndSpace M →ₗ[ℂ] Before M where
  toFun A q := A q.1 q.2.rev * wtZ M η q.2.rev.val
  map_add' f g := by funext q; simp [add_mul]
  map_smul' b f := by funext q; simp [mul_assoc]

theorem packZ_bijective (hp : RegularZ M η) : Bijective (packZ M η) := by
  constructor
  · intro A B he
    ext i j
    have ht := congrFun he (i,j.rev)
    simp only [packZ,LinearMap.coe_mk,AddHom.coe_mk,Fin.rev_rev] at ht
    exact mul_right_cancel₀ (wtZ_ne hp (show j.val≤M by omega)) ht
  intro f
  refine ⟨Matrix.of fun i j => f (i,j.rev)/wtZ M η j.val,?_⟩
  funext q
  obtain ⟨i,j⟩ := q
  simp only [packZ,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Fin.rev_rev,
    div_mul_cancel₀ _ (wtZ_ne hp (show j.rev.val≤M by omega))]
def mapZ (M : ℕ) (η : ℂ) : EndSpace M →ₗ[ℂ] After M :=
  (projectionZ M η).comp (packZ M η)

theorem mapZ_surjective (hp : RegularZ M η) : Function.Surjective (mapZ M η) :=
  (projectionZ_rank hp).1.comp (packZ_bijective hp).2
theorem wtZ_scale (M : ℕ) (hz : z ≠ 0) (k : ℕ) : wtZ M z k = wt M (z*I) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wtZ_step,wt,ih,pZ_scale hz,pZ_scale hz,mul_left_comm,
      mul_div_mul_left _ _ (inv_ne_zero hz)]
theorem wtZ_cont (hk : k ≤ M) : ContinuousAt (fun z => wtZ M z k) 0 := by
  induction k with
  | zero => exact continuousAt_const
  | succ k ih =>
    simp only [wtZ_step]
    exact ((ih (by omega)).neg.mul (pZ_cont _)).div (pZ_cont _)
      (regular_at_zero M _ (by omega) (by omega))

theorem mapZ_scale (M : ℕ) (hz : z ≠ 0) (A : EndSpace M) :
    mapZ M z A = z⁻¹ • quotientMap M (z*I) A := by
  ext1 i
  simp only [mapZ,quotientMap,LinearMap.comp_apply,projectionZ,projection,
    LinearMap.coe_mk,AddHom.coe_mk,pZ_scale hz,Pi.smul_apply,smul_eq_mul,
    coeff,packZ,pack,wtZ_scale M hz]
  ring

theorem equal_near {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℂ → X}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, f t = g t) : f 0 = g 0 := by
  have hh : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  exact tendsto_nhds_unique (Tendsto.congr'
    (show (f ∘ (↑)) =ᶠ[𝓝[>] (0:ℝ)] (g ∘ (↑)) from h) (hf.tendsto.comp hh))
    (hg.tendsto.comp hh)

theorem element_at {α β : Type} {A : ℂ → Matrix α β ℂ} (h : ContinuousAt A 0)
    (i : α) (j : β) : ContinuousAt (fun z => A z i j) 0 :=
  ((continuous_id (X:=Matrix α β ℂ)).matrix_elem i j).continuousAt.comp h

theorem mapZ_cont {A : ℂ → EndSpace M} (ha : ContinuousAt A 0) :
    ContinuousAt (fun z => mapZ M z (A z)) 0 := by
  have hp : ∀ k l, ContinuousAt (fun z => coeff (packZ M z (A z)) k l) 0 := by
    intro a b
    unfold coeff
    simp only [packZ,LinearMap.coe_mk,AddHom.coe_mk]
    exact (element_at ha _ _).mul (wtZ_cont (by omega))
  apply continuousAt_pi.mpr
  intro i
  exact ((pZ_cont _).mul (hp _ _)).add ((pZ_cont _).mul (hp _ _))

theorem mapZ_one (M : ℕ) : mapZ M 0 1 = 0 := by
  refine equal_near (mapZ_cont (A:=fun _ => (1:EndSpace M)) continuousAt_const)
    (continuousAt_const (y:=(0:After M))) ?_
  filter_upwards [self_mem_nhdsWithin,regular_near M] with t ht hr
  have hn : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
  rw [mapZ_scale _ hn,(quotientMap_kernel hr 1).mpr ⟨1,(one_smul _ _).symm⟩,smul_zero]

#print axioms mapZ_one
#print axioms mapZ_surjective
end XXZ.AnnalsGibbs.Product.Rational
end
