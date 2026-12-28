import XXZ.Step22Trace
import Mathlib.Analysis.Meromorphic.Order
import XXZ.PhaseThreeChartLift
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Step 65 §2, the order of a determinant at a point where the
map from the kernel to the cokernel induced by the first derivative
is injective. We use the block determinant identity of Step22Trace
and the factorization through the range from Step33Weight. -/
noncomputable section
open Matrix Filter
open scoped Topology
namespace XXZ.Step65.Det
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem block_nonsingular {X : Matrix ι κ ℂ} {Y : Matrix κ ι ℂ} {D : Matrix ι ι ℂ}
    (hx : Function.Injective X.mulVec) (hy : Function.Surjective Y.mulVec)
    (hd : ∀ a b, (X * Y) *ᵥ a = 0 → D *ᵥ a = (X * Y) *ᵥ b → a = 0) :
    (fromBlocks D X (-Y) 0).det ≠ 0 := by
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  apply (injective_iff_map_eq_zero (fromBlocks D X (-Y) 0).mulVecLin).mpr
  intro u hu
  change fromBlocks D X (-Y) 0 *ᵥ u = 0 at hu
  rw [fromBlocks_mulVec,zero_mulVec,add_zero,neg_mulVec] at hu
  let a := u ∘ Sum.inl
  let b := u ∘ Sum.inr
  have h₁ : D *ᵥ a + X *ᵥ b = 0 := funext fun i => congrFun hu (.inl i)
  have h₂ : -(Y *ᵥ a) = 0 := funext fun i => congrFun hu (.inr i)
  rw [neg_eq_zero] at h₂
  obtain ⟨c,hc⟩ := hy (-b)
  have ha : a = 0 := hd a c
    (by rw [←mulVec_mulVec,h₂,mulVec_zero])
    (by rw [←mulVec_mulVec,hc,mulVec_neg];exact eq_neg_of_add_eq_zero_left h₁)
  rw [ha,mulVec_zero,zero_add] at h₁
  have hb : b = 0 := hx (h₁.trans (mulVec_zero _).symm)
  funext i
  cases i with
  | inl i => exact congrFun ha i
  | inr i => exact congrFun hb i

def firstMatrix (M : ℂ → Matrix ι ι ℂ) (a : ℂ) : Matrix ι ι ℂ :=
  fun i j => deriv (fun z => M z i j) a

theorem factor_deriv {a : ℂ} {f g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g a) (he : ∀ᶠ z in 𝓝 a, f z = (z-a)*g z + f a) :
    g a = deriv f a := by
  have h := (((hasDerivAt_id' a).sub_const a).mul hg.differentiableAt.hasDerivAt).add_const (f a)
  simpa using (h.congr_of_eventuallyEq he).deriv.symm

theorem order_factor_deriv {a : ℂ} {M : ℂ → Matrix ι ι ℂ}
    {X : Matrix ι κ ℂ} {Y : Matrix κ ι ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) a)
    (ha : M a = X * Y)
    (hx : Function.Injective X.mulVec) (hy : Function.Surjective Y.mulVec)
    (hd : ∀ u v, (M a) *ᵥ u = 0 → firstMatrix M a *ᵥ u = (M a) *ᵥ v → u = 0) :
    meromorphicOrderAt (fun z => (M z).det) a =
      ((Fintype.card ι - Fintype.card κ : ℤ) : WithTop ℤ) := by
  choose g hg he using fun i j => Step22.analytic_sub_factor (hM i j)
  let R := fun z => Matrix.of (fun i j => g i j z)
  let W := fun z => fromBlocks (R z) X (-Y) ((z-a) • (1 : Matrix κ κ ℂ))
  have hW : AnalyticAt ℂ (fun z => (W z).det) a := by
    apply Step22.analytic_det
    rintro (i | i) (j | j)
    · exact hg i j
    · exact analyticAt_const
    · exact analyticAt_const
    · exact (analyticAt_id.sub analyticAt_const).mul analyticAt_const
  have hr : R a = firstMatrix M a :=
    Matrix.ext fun i j => factor_deriv (hg i j) (he i j)
  have hw : (W a).det ≠ 0 := by
    rw [show W a = fromBlocks (firstMatrix M a) X (-Y) 0 by simp only [W,hr,sub_self,zero_smul]]
    rw [ha] at hd
    exact block_nonsingular hx hy hd
  have hE : ∀ᶠ z in 𝓝 a, M z = (z-a) • R z + X * Y := by
    filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (he i))] with z hz
    rw [← ha]
    exact Matrix.ext hz
  apply (meromorphicOrderAt_eq_int_iff (Step22.analytic_det hM).meromorphicAt).mpr
  refine ⟨fun z => (W z).det,hW,hw,?_⟩
  filter_upwards [hE.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz'
  have h : z-a ≠ 0 := sub_ne_zero.mpr hz'
  rw [smul_eq_mul,zpow_sub₀ h,zpow_natCast,zpow_natCast,div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero _ h),mul_comm,hz]
  exact Step22.scaled_det (z-a) (R z) X Y

open LinearMap Module

theorem order_kernel {a : ℂ} {M : ℂ → Matrix ι ι ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) a)
    (hd : ∀ u v, (M a) *ᵥ u = 0 → firstMatrix M a *ᵥ u = (M a) *ᵥ v → u = 0) :
    meromorphicOrderAt (fun z => (M z).det) a =
      ((finrank ℂ (ker (M a).toLin') : ℤ) : WithTop ℤ) := by
  let f := (M a).toLin'
  let b := (Module.finBasis ℂ (range f)).equivFun
  let x := (range f).subtype.comp b.symm.toLinearMap
  let y := b.toLinearMap.comp f.rangeRestrict
  have hxy : M a = toMatrix' x * toMatrix' y := by
    rw [←toMatrix'_comp]
    have h : x.comp y = f := by
      apply LinearMap.ext
      intro v
      simp [x,y]
    rw [h]
    exact (toMatrix'_toLin' (M a)).symm
  have hx : Function.Injective (toMatrix' x).mulVec := by
    intro u v h
    rw [toMatrix'_mulVec,toMatrix'_mulVec] at h
    exact b.symm.injective (Subtype.ext h)
  have hy : Function.Surjective (toMatrix' y).mulVec := by
    intro u
    obtain ⟨v,hv⟩ := f.surjective_rangeRestrict (b.symm u)
    exact ⟨v,by rw [toMatrix'_mulVec]; simp [y,hv]⟩
  have e := f.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at e
  rw [order_factor_deriv hM hxy hx hy hd,Fintype.card_fin,←e,Nat.cast_add,add_sub_cancel_left]

end XXZ.Step65.Det

end

/-! Step 65 §2. Coordinates for the kernel of the Sylvester matrix.
The pair is ordered as (A,V) and maps to Q V - T₁ A.
The coefficient bound allows the second polynomial to vanish. -/
noncomputable section
open Polynomial Module Matrix
namespace XXZ.Step65.Det
open Step61.Chart
variable {n : ℕ} {R p b Q T U V : ℂ[X]}

def coordinates (n : ℕ) : (Space n × Space n) ≃ₗ[ℂ] (Fin (n+n) → ℂ) :=
  (((degreeLT.basis ℂ n).prod (degreeLT.basis ℂ n)).reindex finSumFinEquiv).equivFun

def outputPoly (n : ℕ) : (Fin (n+n) → ℂ) ≃ₗ[ℂ] Space (n+n) :=
  (degreeLT.basis ℂ (n+n)).equivFun.symm

theorem output_eq (hQ : Q.natDegree ≤ n) (hT : T.natDegree ≤ n) (v : Space n × Space n) :
    (outputPoly n (sylvester Q (-T) n n *ᵥ coordinates n v)).val =
      Q * v.2.val - T * v.1.val := by
  have hT' : (-T).natDegree ≤ n := by rwa [natDegree_neg]
  let f := sylvesterMap Q (-T) hQ hT'
  let u := ((degreeLT.basis ℂ n).prod (degreeLT.basis ℂ n)).reindex finSumFinEquiv
  let w := degreeLT.basis ℂ (n+n)
  have he : sylvester Q (-T) n n *ᵥ coordinates n v = w.equivFun (f v) := by
    rw [← toMatrix_sylvesterMap' Q (-T) hQ hT']
    exact LinearMap.toMatrix_mulVec_repr u w f v
  rw [he]
  change (w.equivFun.symm (w.equivFun (f v))).val = _
  rw [LinearEquiv.symm_apply_apply]
  change Q * v.2.val + -T * v.1.val = _
  rw [neg_mul,sub_eq_add_neg]

structure Reduced (n : ℕ) (R p b : ℂ[X]) : Prop where
  rn : R ≠ 0
  pn : p ≠ 0
  bp : b.natDegree ≤ p.natDegree
  size : p.natDegree + R.natDegree = n
  cop : IsCoprime p b

namespace Reduced

theorem left (h : Reduced n R p b) : (R*p).natDegree ≤ n := by
  rw [natDegree_mul h.rn h.pn,add_comm,h.size]

theorem right (h : Reduced n R p b) : (R*b).natDegree ≤ n :=
  natDegree_mul_le.trans (by rw [add_comm,←h.size]; exact Nat.add_le_add_right h.bp _)

def pair (h : Reduced n R p b) : Space R.natDegree →ₗ[ℂ] Space n × Space n where
  toFun t :=
    (⟨p*t.val,mem_degreeLT.mpr (h.size ▸ small_mul le_rfl (mem_degreeLT.mp t.property))⟩,
     ⟨b*t.val,mem_degreeLT.mpr (h.size ▸ small_mul h.bp (mem_degreeLT.mp t.property))⟩)
  map_add' := by
    intro u v
    apply Prod.ext <;> apply Subtype.ext <;> simp [mul_add]
  map_smul' := by
    intro c u
    apply Prod.ext <;> apply Subtype.ext <;> simp [mul_smul_comm]

theorem pair_injective (h : Reduced n R p b) : Function.Injective h.pair := by
  intro u v e
  exact Subtype.ext (mul_left_cancel₀ h.pn (congrArg (fun t => t.1.val) e))

theorem kernel (h : Reduced n R p b) (v : Space n × Space n) :
    sylvester (R*p) (-(R*b)) n n *ᵥ coordinates n v = 0 ↔
    ∃ t, h.pair t = v := by
  have e := output_eq h.left h.right v
  rw [mul_assoc,mul_assoc R b,←mul_sub] at e
  constructor
  · intro hz
    rw [hz,map_zero,Submodule.coe_zero] at e
    have he := sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left h.rn)
    obtain ⟨t,ht⟩ := h.cop.dvd_of_dvd_mul_left (show p ∣ b*v.1.val from ⟨_,he.symm⟩)
    have hv : v.2.val = b*t := by
      apply mul_left_cancel₀ h.pn
      rw [he,ht,mul_left_comm]
    have hd : t.degree < R.natDegree := by
      by_cases hn : t = 0
      · rw [hn,degree_zero]; exact WithBot.bot_lt_coe _
      have ha := mem_degreeLT.mp v.1.property
      rw [ht,←natDegree_lt_iff_degree_lt (mul_ne_zero h.pn hn),natDegree_mul h.pn hn,
        ←h.size] at ha
      exact (natDegree_lt_iff_degree_lt hn).mp (Nat.lt_of_add_lt_add_left ha)
    exact ⟨⟨t,mem_degreeLT.mpr hd⟩,Prod.ext (Subtype.ext ht.symm) (Subtype.ext hv.symm)⟩
  rintro ⟨t,rfl⟩
  apply (outputPoly n).injective
  apply Subtype.ext
  rw [e,map_zero,Submodule.coe_zero]
  change R*(p*(b*t.val)-b*(p*t.val)) = 0
  ring

theorem dimension (h : Reduced n R p b) :
    finrank ℂ (LinearMap.ker (sylvester (R*p) (-(R*b)) n n).toLin') = R.natDegree := by
  letI : FiniteDimensional ℂ (Space R.natDegree) := (degreeLTEquiv ℂ _).symm.finiteDimensional
  let F := (coordinates n).toLinearMap.comp h.pair
  have hi : Function.Injective F := (coordinates n).injective.comp h.pair_injective
  have e : LinearMap.ker (sylvester (R*p) (-(R*b)) n n).toLin' = LinearMap.range F := by
    ext u
    obtain ⟨v,rfl⟩ := (coordinates n).surjective u
    rw [LinearMap.mem_ker,toLin'_apply,h.kernel,LinearMap.mem_range]
    exact exists_congr fun t => (coordinates n).injective.eq_iff.symm
  rw [e,LinearMap.finrank_range_of_inj hi,space_dim]

theorem normal (h : Reduced n R p b) (hU : U.natDegree ≤ n) (hV : V.natDegree ≤ n)
    (hc : IsCoprime R (p*V-b*U)) (u v : Fin (n+n) → ℂ)
    (hu : sylvester (R*p) (-(R*b)) n n *ᵥ u = 0)
    (he : sylvester U (-V) n n *ᵥ u = sylvester (R*p) (-(R*b)) n n *ᵥ v) :
    u = 0 := by
  obtain ⟨x,rfl⟩ := (coordinates n).surjective u
  obtain ⟨y,rfl⟩ := (coordinates n).surjective v
  obtain ⟨t,rfl⟩ := (h.kernel x).mp hu
  have e := congrArg (fun z => (outputPoly n z).val) he
  rw [output_eq hU hV,output_eq h.left h.right] at e
  change U*(b*t.val)-V*(p*t.val) = _ at e
  have ht : R ∣ t.val := by
    apply hc.dvd_of_dvd_mul_left
    refine ⟨-(p*y.2.val-b*y.1.val),?_⟩
    linear_combination -e
  have hz : t = 0 := by
    apply Subtype.ext
    by_contra hn
    have hd := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp t.property)
    exact (not_le.mpr hd) (natDegree_le_of_dvd ht hn)
  rw [hz,map_zero,map_zero]

end Reduced
end XXZ.Step65.Det

