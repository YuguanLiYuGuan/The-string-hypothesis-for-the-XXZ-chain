import XXZ.PhaseFourDetOrbitTangentUniform
import Mathlib.Analysis.InnerProductSpace.PiL2
import XXZ.PhaseFourDetNodeCore

/-! Step 63 resonance §4. Any initial choice of transversal
coordinates gives an orthonormal one by projection and a change
of basis. The comparison of the coefficient sup norm with
the Euclidean norm only costs the number of coordinates. -/
noncomputable section
open Module WithLp
namespace XXZ.Step65.Orbits.Nodes
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem l2_le (x : ι → ℂ) :
    ‖(toLp 2 x : EuclideanSpace ℂ ι)‖ ≤ Fintype.card ι * ‖x‖ := by
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),EuclideanSpace.norm_sq_eq,mul_pow]
  calc
    _ ≤ ∑ _ : ι, ‖x‖^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
    _ = Fintype.card ι * ‖x‖^2 := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show Fintype.card ι ≤ Fintype.card ι ^ 2 by
        generalize Fintype.card ι=t;nlinarith)) (by positivity)

theorem sup_le (x : EuclideanSpace ℂ ι) : ‖ofLp x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le x)

theorem choose_orthogonal (K : Submodule ℂ (ι → ℂ))
    (f : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (hf : ∀ v, f v ∈ K → v=0) :
    ∃ w : (κ → ℂ) →ₗ[ℂ] (ι → ℂ),
      (∀ u, ‖w u‖ ≤ Fintype.card κ * ‖u‖) ∧
      (∀ u v, v-w u ∈ K → ‖u‖ ≤ Fintype.card ι * ‖v‖) := by
  let e := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  let D : Submodule ℂ (EuclideanSpace ℂ ι) := K.comap e.toLinearMap
  let p := Dᗮ.starProjection
  have hz (u : EuclideanSpace ℂ ι) : p u = 0 ↔ e u ∈ K := by
    rw [show p u = Dᗮ.starProjection u by rfl,Submodule.starProjection_apply_eq_zero_iff,
      Submodule.orthogonal_orthogonal]
    rfl
  let g := p.toLinearMap.comp (e.symm.toLinearMap.comp f)
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply hf
    simpa only [LinearEquiv.apply_symm_apply] using (hz (e.symm (f v))).mp hv
  let U := LinearMap.range g
  have hn : Fintype.card κ = finrank ℂ U := by
    simpa only [finrank_pi] using (LinearEquiv.ofInjective g hi).finrank_eq
  let b := (stdOrthonormalBasis ℂ U).reindex (Fintype.equivFinOfCardEq hn).symm
  let a := b.repr.symm
  let w := e.toLinearMap.comp
    (U.subtype.comp (a.toLinearEquiv.toLinearMap.comp (WithLp.linearEquiv 2 ℂ (κ → ℂ)).symm.toLinearMap))
  refine ⟨w,fun u => ?_,fun u v hv => ?_⟩
  · apply (sup_le (a (toLp 2 u)).val).trans
    change ‖a (toLp 2 u)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact l2_le u
  have hs : p (e.symm (w u)) = e.symm (w u) := by
    change p (e.symm (e (a (toLp 2 u)).val)) = e.symm (e (a (toLp 2 u)).val)
    rw [LinearEquiv.symm_apply_apply]
    apply Submodule.starProjection_eq_self_iff.mpr
    obtain ⟨t,ht⟩ := (a (toLp 2 u)).property
    rw [←ht]
    exact Submodule.starProjection_apply_mem _ _
  have hp := (hz (e.symm (v-w u))).mpr (by rw [e.apply_symm_apply];exact hv)
  rw [map_sub,map_sub,hs,sub_eq_zero] at hp
  apply (sup_le (toLp 2 u)).trans
  rw [←a.norm_map]
  change ‖(a (toLp 2 u)).val‖ ≤ _
  have he : e.symm (w u) = (a (toLp 2 u)).val := e.symm_apply_apply _
  rw [←he,←hp]
  exact (Dᗮ.norm_starProjection_apply_le _).trans (l2_le v)

end XXZ.Step65.Orbits.Nodes

end

/-! Choose the normal directions in Step 61 (14) orthonormally in
the space of the two arrays of coefficients. The estimate compares
the normal coordinates with *any* pair giving the same differential. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
variable {n m d k : ℕ} {w : Normal n m k 0} {x : Param n m k 0}

def low (n : ℕ) (U V : ℂ[X]) : Values n 0 :=
  Sum.elim (fun i => U.coeff i.val) (fun i => V.coeff i.val)

theorem low_norm {U V : ℂ[X]} {H : ℝ} (h : 0 ≤ H)
    (hu : ∀ j : Fin n, ‖U.coeff j.val‖ ≤ H) (hv : ∀ j : Fin n, ‖V.coeff j.val‖ ≤ H) :
    ‖low n U V‖ ≤ H := by
  apply (pi_norm_le_iff_of_nonneg h).mpr
  rintro (i|i)
  · exact hu i
  exact hv i

theorem left_degree (w : Normal n m k 0) (b : Step61.Chart.Coordinates n m k) :
    (leftMap w b).degree < n := by
  have h := mem_degreeLT.mp (w b).1.property
  have h' : (leftMap w b).degree < ↑(n-0*m) := h
  rw [Nat.zero_mul,Nat.sub_zero] at h'
  exact h'

theorem right_degree (w : Normal n m k 0) (b : Step61.Chart.Coordinates n m k) :
    (rightMap w b).degree < n := by
  have h := mem_degreeLT.mp (w b).2.val.property
  have h' : (rightMap w b).degree < ↑(n+0*m) := h
  rw [Nat.zero_mul,Nat.add_zero] at h'
  exact h'

theorem lowEquiv (n t : ℕ) (ht : t=0) :
    ∃ e : Input (n-t) (n+t) ≃ₗ[ℂ] Values n 0,
      ∀ t, e t = low n t.1.val t.2.val.val := by
  subst t
  let f : Input n n →ₗ[ℂ] Values n 0 :=
    { toFun t := low n t.1.val t.2.val.val
      map_add' := by
        intro x y
        funext i
        rcases i with j|j <;> simp [low]
      map_smul' := by
        intro c x
        funext i
        rcases i with j|j <;> simp [low,smul_eq_C_mul,coeff_C_mul] }
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Prod.ext
      · exact (degreeLTEquiv ℂ n).injective (funext fun i => congrFun h (.inl i))
      exact Subtype.ext ((degreeLTEquiv ℂ n).injective (funext fun i => congrFun h (.inr i)))
    intro u
    let g := degreeLTEquiv ℂ n
    refine ⟨(g.symm (u ∘ Sum.inl),⟨g.symm (u ∘ Sum.inr),fun h => (lt_irrefl n h).elim⟩),?_⟩
    funext i
    rcases i with j|j
    · exact congrFun (g.apply_symm_apply (u ∘ Sum.inl)) j
    exact congrFun (g.apply_symm_apply (u ∘ Sum.inr)) j
  exact ⟨LinearEquiv.ofBijective f hf,fun _ => rfl⟩

def Projected (d : ℕ) (A B : ℂ[X]) (w : Normal n m k 0) : Prop :=
  (∀ b, ‖low n (leftMap w b) (rightMap w b)‖ ≤ (2*n:ℝ) * ‖b‖) ∧
  (∀ b (U V : ℂ[X]), U.degree < n → V.degree < n →
    linearW (angle d m) B A U V = linearW (angle d m) B A (leftMap w b) (rightMap w b) →
    ‖b‖ ≤ (2*n:ℝ) * ‖low n U V‖)

theorem projected {A B : ℂ[X]} (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : Base d A B w x) : ∃ w' : Normal n m k 0, Base d A B w' x ∧ Projected d A B w' := by
  have hm' : 0 < m := by omega
  have hs := xi_sinh hm hd
  obtain ⟨e,he⟩ := lowEquiv n _ (Nat.zero_mul m)
  obtain ⟨L,hL⟩ := W_linear hs B A
  let l : Input (n-0*m) (n+0*m) →ₗ[ℂ] ℂ[X] × ℂ[X] :=
    ((degreeLT ℂ _).subtype.comp (LinearMap.fst ℂ _ _)).prod
      ((degreeLT ℂ _).subtype.comp ((right _ _).subtype.comp (LinearMap.snd ℂ _ _)))
  let D := L.comp (l.comp e.symm.toLinearMap)
  have hD (t : Input (n-0*m) (n+0*m)) :
      D (e t) = linearW (angle d m) B A t.1.val t.2.val.val := by
    simp only [D,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact hL _ _
  have hU {U V : ℂ[X]} (hu : U.degree < n) (hv : V.degree < n) :
      D (low n U V) = linearW (angle d m) B A U V := by
    let u : Input (n-0*m) (n+0*m) :=
      (⟨U,mem_degreeLT.mpr (by simpa using hu)⟩,
       ⟨⟨V,mem_degreeLT.mpr (by simpa using hv)⟩,fun h => by simp at h⟩)
    rw [←show e u = low n U V from he u,hD]
  let f := e.toLinearMap.comp w
  have hf (b) (hb : f b ∈ LinearMap.ker D) : b=0 := by
    change D (e (w b)) = 0 at hb
    rw [hD,h.first_eq,h.second_eq,linearW,t0,q0,linear_term hm' hs] at hb
    exact h.transverse b (w_shift hb)
  obtain ⟨u,hu,hv⟩ := choose_orthogonal _ f hf
  let w' := e.symm.toLinearMap.comp u
  have hw (b) : low n (leftMap w' b) (rightMap w' b) = u b := by
    exact (he (w' b)).symm.trans (e.apply_symm_apply _)
  have ht : Projected d A B w' := by
    constructor
    · intro b
      rw [hw]
      apply (hu b).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hl : Fintype.card (Step61.Chart.Index n m k) ≤ 2*n := by
        simp only [Step61.Chart.Index,Fintype.card_coe]
        have := Step61.Limit.slots_card hm' h.bound
        omega
      exact_mod_cast hl
    intro b U V h₁ h₂ h₃
    have hv' := hv b (low n U V) (by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero,←hw,hU h₁ h₂,
        hU (left_degree _ _) (right_degree _ _),h₃])
    simpa [Var,Idx,two_mul] using hv'
  refine ⟨w',⟨h.bound,h.origin,h.noOrbit,h.first_eq,h.second_eq,h.coprime,?_⟩,ht⟩
  intro b hb
  have hz := ht.2 b 0 0 (by rw [degree_zero];exact WithBot.bot_lt_coe _)
    (by rw [degree_zero];exact WithBot.bot_lt_coe _) (by
      rw [←hL,show ((0:ℂ[X]),(0:ℂ[X]))=0 by rfl,map_zero,h.first_eq,h.second_eq,linearW,
        t0,q0,linear_term hm' hs]
      symm
      apply positive_ext
      intro v hv
      apply mul_left_cancel₀ (shifted_ne hs hv)
      rw [eval_zero,mul_zero,W_eval,←companion,hb v,sub_self,mul_zero])
  rw [show low n 0 0=0 by funext i;rcases i with j|j <;> simp [low],norm_zero,mul_zero] at hz
  exact norm_le_zero_iff.mp hz

end XXZ.Step65.Orbits.Nodes
