import XXZ.PhaseFourSiteTaylor
import XXZ.FcReadCurve

/-! Extend FcCyclic.frame to an analytic parameter η. At each
stage the only coefficient used is the leading Taylor coefficient
of a defect already divisible by the required power of t. -/
noncomputable section
open Complex Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {α ζ : ℂ} {U G : ℂ × ℂ → R} {d : ℕ}

theorem slices (h : AnalyticAt ℂ U (α,0)) :
    ∀ᶠ z in 𝓝 α, AnalyticAt ℂ (fun t => U (z,t)) 0 := by
  have ht : Tendsto (fun z => (z,(0:ℂ))) (𝓝 α) (𝓝 (α,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually h.eventually_analyticAt] with z hz
  exact hz.comp (f:=fun t => (z,t)) (analyticAt_const.prod analyticAt_id)

def defect (ζ : ℂ) (U G : ℂ × ℂ → R) (p : ℂ × ℂ) :=
  G (p.1,ζ*p.2) - U p * G p

omit [CompleteSpace R] in
theorem defect_analytic (hu : AnalyticAt ℂ U (α,0)) (hg : AnalyticAt ℂ G (α,0)) (ζ : ℂ) :
    AnalyticAt ℂ (defect ζ U G) (α,0) :=
  (hg.comp_of_eq (f:=fun p : ℂ × ℂ => (p.1,ζ*p.2))
    (analyticAt_fst.prod (analyticAt_const.mul analyticAt_snd)) (by simp)).sub (hu.mul hg)

theorem moving_frame (hζ : IsPrimitiveRoot ζ d) (ha : AnalyticAt ℂ U (α,0))
    (hu : ∀ᶠ z in 𝓝 α, U (z,0) = 1) (k : ℕ) (hk : 0 < k) (hd : k ≤ d) :
    ∃ G : ℂ × ℂ → R, AnalyticAt ℂ G (α,0) ∧ ∀ᶠ z in 𝓝 α,
      G (z,0) = 1 ∧ ∃ H : ℂ → R, AnalyticAt ℂ H 0 ∧
        ∀ t : ℂ, defect ζ U G (z,t) = t^k • H t := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      refine ⟨fun _ => 1,analyticAt_const,?_⟩
      filter_upwards [hu,slices ha] with z hz hu'
      obtain ⟨B,hB,hb⟩ := split_one ((analyticAt_const (v:=(1:R))).sub hu')
        (by simp [hz])
      exact ⟨rfl,B,hB,fun t => by simpa [defect] using hb t⟩
    obtain ⟨G,hG,hg⟩ := ih (Nat.pos_of_ne_zero h) (by omega)
    have hz : 1 - ζ^k ≠ 0 := sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt h hd).symm
    let C := fun z => (1 - ζ^k)⁻¹ • term k (defect ζ U G) z
    have hd' := defect_analytic ha hG ζ
    have hc : AnalyticAt ℂ C α := (analyticAt_const (v:=(1-ζ^k)⁻¹)).smul (term_analytic hd' k)
    have hc' : AnalyticAt ℂ (fun y : ℂ × ℂ => C y.1) (α,0) :=
      hc.comp (x:=(α,(0:ℂ))) (f:=Prod.fst) analyticAt_fst
    refine ⟨fun p => G p + p.2^k • C p.1,
      hG.add ((analyticAt_snd.pow k).smul hc'),?_⟩
    filter_upwards [hu,hg,slices ha,slices hd'] with z hu' hg' hA hD
    obtain ⟨hg₀,H,hH,he⟩ := hg'
    let F := fun t => H t + (ζ^k) • C z - U (z,t) * C z
    have hF : AnalyticAt ℂ F 0 := (hH.add analyticAt_const).sub (hA.mul analyticAt_const)
    have hf : F 0 = 0 := by
      have heq : C z - (ζ^k) • C z = H 0 := by
        unfold C
        rw [term_of_factor hD hH he]
        simpa only [sub_smul,one_smul] using (smul_inv_smul₀ hz (H 0))
      exact sub_eq_zero.mpr (by rw [hu',one_mul,←heq,sub_add_cancel])
    obtain ⟨B,hB,hb⟩ := split_one hF hf
    refine ⟨by simp [hg₀,zero_pow h],B,hB,fun t => ?_⟩
    simp only [defect] at he ⊢
    rw [mul_pow,mul_comm (ζ^k),mul_smul,mul_add,mul_smul_comm,pow_succ,mul_smul,←hb]
    dsimp only [F]
    rw [smul_sub,smul_add,←he]
    abel

end XXZ.Step61.Site

end

/-! First pass to a curve of ordered shifts. Both products in
A(t)G(t)−G(t)A(0) have the same clearing exponent in η. -/
noncomputable section
open Complex Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step37 Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary Fixed.Comparison

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {α : ℂ} {A G : ℂ × ℂ → R}

def difference (A G : ℂ × ℂ → R) (p : ℂ × ℂ) := A p * G p - G p * A (p.1,0)

omit [CompleteSpace R] in
theorem difference_analytic (ha : AnalyticAt ℂ A (α,0)) (hg : AnalyticAt ℂ G (α,0)) :
    AnalyticAt ℂ (difference A G) (α,0) :=
  (ha.mul hg).sub (hg.mul (ha.comp (f:=fun p : ℂ × ℂ => (p.1,0))
    (analyticAt_fst.prod analyticAt_const)))

theorem Cleared.slices (h : Cleared α A) :
    ∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ (fun t => A (z,t)) 0 := by
  obtain ⟨k,F,hF,he,_⟩ := h
  rw [nhds_prod_eq] at he
  obtain ⟨U,hU,W,hW,huw⟩ := mem_prod_iff.mp he
  filter_upwards [(Site.slices hF).filter_mono nhdsWithin_le_nhds,mem_nhdsWithin_of_mem_nhds hU,
    self_mem_nhdsWithin] with z hz hu hn
  apply (analyticAt_const (v:=((z-α)^k)⁻¹) |>.smul hz).congr
  filter_upwards [hW] with t ht
  have h' : F (z,t) = (z-α)^k • A (z,t) := huw (show (z,t) ∈ U ×ˢ W from ⟨hu,ht⟩) hn
  change ((z-α)^k)⁻¹ • F (z,t) = _
  rw [h',inv_smul_smul₀ (pow_ne_zero _ (sub_ne_zero.mpr (show z ≠ α from hn)))]

theorem Cleared.difference (h : Cleared α A) (hG : AnalyticAt ℂ G (α,0)) :
    Cleared α (Site.difference A G) := by
  obtain ⟨k,F,hF,he,ho⟩ := h
  have hh := difference_analytic hF hG
  refine ⟨k,Site.difference F G,hh,?_,?_⟩
  · have ht : Tendsto (fun p : ℂ × ℂ => (p.1,(0:ℂ))) (𝓝 (α,0)) (𝓝 (α,0)) :=
      continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
    filter_upwards [he,ht.eventually he] with p hp hp' hn
    rw [Site.difference,Site.difference,hp hn,hp' hn,smul_mul_assoc,mul_smul_comm,smul_sub]
  have ht : Tendsto (fun t => (α,t)) (𝓝 (0:ℂ)) (𝓝 (α,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h0 : AnalyticAt ℂ (fun z => F (z,0)) α :=
    hF.comp (f:=fun z => (z,(0:ℂ))) (analyticAt_id.prod analyticAt_const)
  obtain ⟨B,hB,heB⟩ := (natCast_le_analyticOrderAt h0).mp ho.self_of_nhds
  filter_upwards [ho,ht.eventually hG.eventually_analyticAt,
    ht.eventually hF.eventually_analyticAt] with t ho' hg hf
  have ha : AnalyticAt ℂ (fun z => Site.difference F G (z,t)) α := by
    have hf' : AnalyticAt ℂ (fun z => F (z,t)) α :=
      hf.comp (f:=fun z => (z,t)) (analyticAt_id.prod analyticAt_const)
    have hg' : AnalyticAt ℂ (fun z => G (z,t)) α :=
      hg.comp (f:=fun z => (z,t)) (analyticAt_id.prod analyticAt_const)
    exact (hf'.mul hg').sub (hg'.mul h0)
  have hf' : AnalyticAt ℂ (fun z => F (z,t)) α :=
    hf.comp (f:=fun z => (z,t)) (analyticAt_id.prod analyticAt_const)
  have hg' : AnalyticAt ℂ (fun z => G (z,t)) α :=
    hg.comp (f:=fun z => (z,t)) (analyticAt_id.prod analyticAt_const)
  obtain ⟨C,hC,heC⟩ := (natCast_le_analyticOrderAt hf').mp ho'
  refine (natCast_le_analyticOrderAt ha).mpr ⟨fun z => C z * G (z,t) - G (z,t) * B z,
    (hC.mul hg').sub (hg'.mul hB),?_⟩
  filter_upwards [heB,heC] with z hz hz'
  rw [Site.difference,hz,hz',smul_mul_assoc,mul_smul_comm,smul_sub]

variable {n m d : ℕ} {M : ShiftOps n} {p : Shifts (2*n) → ℂ}

def ShiftPoles (α : ℂ) (M : ShiftOps n) :=
  ∀ j, ∃ (k : ℕ) (F : ℂ × Shifts (2*n) → Sq n ℂ), AnalyticAt ℂ F (α,0) ∧
    ∀ᶠ x in 𝓝 (α,(0 : Shifts (2*n))), x.1 ≠ α → F x = (x.1-α)^k • M x j

theorem ShiftPoles.curve (hm : 2 ≤ m) (hd : d.Coprime m)
    (hf : ShiftPoles (angle d m) M) (hp : AnalyticAt ℂ p 0)
    (hn : ∃ᶠ θ in 𝓝 0, p θ ≠ 0)
    (hs : ∀ᶠ θ in 𝓝 0, Imaginary θ → p θ ≠ 0 → Nonempty (Test m d θ M))
    {θ : ℂ → Shifts (2*n)} (ha : AnalyticAt ℂ θ 0) (hz : θ 0 = 0) (j : Var n 0) :
    Cleared (angle d m) (fun q => M (q.1,θ q.2) j) := by
  let a := angle d m
  obtain ⟨k,F,hF,he⟩ := hf j
  let T := fun q : ℂ × ℂ => (q.1,θ q.2)
  have ht : AnalyticAt ℂ T (a,0) := analyticAt_fst.prod (ha.comp (f:=Prod.snd) analyticAt_snd)
  have ht' : T (a,0) = (a,0) := by simp [T,hz]
  refine ⟨k,fun q => F (T q),hF.comp_of_eq ht ht',?_,?_⟩
  · exact (show Tendsto T (𝓝 (a,0)) (𝓝 (a,0)) by simpa only [ht'] using ht.continuousAt.tendsto).eventually he
  have ho : ∀ᶠ y in 𝓝 0, (k : ℕ∞) ≤ analyticOrderAt (fun z => F (z,y)) a := by
    apply shifts_order hF hp hn
    rw [nhds_prod_eq] at he
    obtain ⟨U,hU,W,hW,huw⟩ := mem_prod_iff.mp he
    have ht₀ : Tendsto (fun y => (a,y)) (𝓝 (0:Shifts (2*n))) (𝓝 (a,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [physical_subseq M hm hd,hs,hW,ht₀.eventually hF.eventually_analyticAt]
      with y hy h₁ h₂ h₃ hi hp'
    obtain ⟨z,hz',w,hw⟩ := hy hi (h₁ hi hp') j
    have hA : AnalyticAt ℂ (fun z => F (z,y)) a :=
      h₃.comp (f:=fun z => (z,y)) (analyticAt_id.prod analyticAt_const)
    apply order_subsequence hA hz' hw
    filter_upwards [hz'.mono_right nhdsWithin_le_nhds hU,hz'.eventually self_mem_nhdsWithin]
      with i hi hi'
    exact huw (show (z i,y) ∈ U ×ˢ W from ⟨hi,h₂⟩) hi'
  have hθ : Tendsto θ (𝓝 0) (𝓝 0) := by simpa only [hz] using ha.continuousAt.tendsto
  exact hθ.eventually ho

end XXZ.Step61.Site

end

/-! FcJetDirection with an explicit derivative vector. Retaining the
matrix coefficient B(0) allows us to vary η in the same frame. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step37
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [DecidableEq κ]
theorem fixed_direction (P : κ → FcExpr κ) (A : ℂ → κ → Matrix ι ι ℂ)
    (i : κ) (d : ℕ) (G : ℂ → Matrix ι ι ℂ)
    (hd : 0 < d) (hG : AnalyticAt ℂ G 0) (hg : G 0 = 1)
    (hA : ∀ j, AnalyticAt ℂ (fun t => A t j) 0)
    (B : κ → ℂ → Matrix ι ι ℂ)
    (hB : ∀ j, AnalyticAt ℂ (B j) 0 ∧ ∀ t, A t j * G t - G t * A 0 j = t^d • B j t)
    (he : ∀ᶠ t : ℂ in 𝓝 0, ∀ j, (P j).matrix (A t) = (Pi.single i (-(t^d)) : κ → ℂ) j • (1:Matrix ι ι ℂ))
    (b : κ → ℂ) (l r : ι → ℂ) (hlr : l ⬝ᵥ r = 1)
    (hl : ∀ j, l ᵥ* A 0 j = b j • l) (hr : ∀ j, A 0 j *ᵥ r = b j • r) :
    fderiv ℂ (fcValues P) b (fun j => l ⬝ᵥ ((B j 0) *ᵥ r)) = Pi.single i (-1) := by
  choose D X hD hX heX hcX using fun j => (P j).coefficient hA
    (fun k => hB k) hl hr
  have hF : HasStrictFDerivAt (fcValues P) (ContinuousLinearMap.pi D) b :=
    hasStrictFDerivAt_pi.mpr hD
  rw [hF.hasFDerivAt.fderiv]
  funext j
  rw [ContinuousLinearMap.pi_apply,← hcX]
  have hz : (P j).matrix (A 0) = 0 := by
    rw [he.self_of_nhds j]
    simp [zero_pow hd.ne']
  have hX0 : X j 0 = ((Pi.single i (-1:ℂ) : κ → ℂ) j) • G 0 := by
    have hy : ContinuousAt (fun t => (Pi.single i (-1:ℂ) : κ → ℂ) j • G t) 0 :=
      hG.continuousAt.const_smul ((Pi.single i (-1:ℂ) : κ → ℂ) j)
    apply tendsto_nhds_unique_of_eventuallyEq
      ((hX j).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (hy.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
    change t ≠ (0:ℂ) at ht'
    apply smul_right_injective _ (pow_ne_zero d ht')
    change t^d • X j t = t^d • ((Pi.single i (-1:ℂ) : κ → ℂ) j • G t)
    rw [← heX, hz, mul_zero, sub_zero, ht j, smul_mul_assoc, one_mul, ← mul_smul]
    by_cases hj : j = i <;> simp [hj]
  rw [hX0,hg,smul_mulVec,one_mulVec,dotProduct_smul,hlr,smul_eq_mul,mul_one]

end XXZ.Step61.Site

end

noncomputable section
open Polynomial Complex Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Fixed.Comparison

variable {n : ℕ} {z c : ℂ}

theorem jet_direction {W : Sq n ℂ} (hu : IsUnit W.det) (hs : sinh z ≠ 0)
    (M : ℂ × ℂ → Var n 0 → Sq n ℂ) (x : Word n → Values n 0)
    (he : ∀ j, M (z,0) j * W = W * diagonal (fun i => x i j))
    (b : Var n 0) {k : ℕ} {ζ : ℂ} (hk : 0 < k) (hζ : IsPrimitiveRoot ζ k)
    {G U : ℂ × ℂ → Sq n ℂ} {H : ℂ → Sq n ℂ}
    (ha : AnalyticAt ℂ (fun t => U (z,t)) 0) (hU : U (z,0) = 1)
    (hg : AnalyticAt ℂ (fun t => G (z,t)) 0) (hG : G (z,0) = 1)
    (hh : AnalyticAt ℂ H 0) (hf : ∀ t, defect ζ U G (z,t) = t^k • H t)
    (hM : ∀ j, AnalyticAt ℂ (fun t => M (z,t) j) 0)
    (hc : ∀ᶠ t in 𝓝 0, ∀ j, M (z,ζ*t) j * U (z,t) = U (z,t) * M (z,t) j)
    (P : Var n 0 → FcExpr (Var n 0)) (hP : mapCoeff n (cosh z) = fcValues P)
    (hid : ∀ᶠ t in 𝓝 0, ∀ j,
      (P j).matrix (scaleMatrix n c (M (z,t))) =
        (Pi.single b (-(t^k)) : Values n 0) j • (1 : Sq n ℂ))
    (i : Word n) :
    Jac.partialMap (fun p : ℂ × Values n 0 => original n p.1 p.2)
      (z,unscaled n c (x i))
      (unscaled n c (fun j => frameEntry W (term k (difference (fun p => M p j) G) z) i)) =
        Pi.single b (-1) := by
  let l := fun j => W⁻¹ i j
  let r := fun j => W j i
  let D := fun t : ℂ => scaleMatrix n c (M (z,t))
  let a : Var n 0 → ℂ := Sum.elim (fun _ => 1) (fun _ => c)
  have hlr : l ⬝ᵥ r = 1 := by
    change (W⁻¹ * W) i i = 1
    rw [nonsing_inv_mul _ hu,one_apply_eq]
  have hl (j : Var n 0) : l ᵥ* D 0 j = unscaled n c (x i) j • l := by
    have h' : W⁻¹ * M (z,0) j = diagonal (fun k => x k j) * W⁻¹ := by
      calc
        _ = W⁻¹ * (M (z,0) j * W) * W⁻¹ := by
          rw [Matrix.mul_assoc,Matrix.mul_assoc,mul_nonsing_inv _ hu,mul_one]
        _ = _ := by rw [he,← Matrix.mul_assoc,nonsing_inv_mul _ hu,one_mul]
    funext k
    rw [unscaled_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
    change (W⁻¹ * (a j • M (z,0) j)) i k = a j * _
    rw [Matrix.mul_smul,h',Matrix.smul_apply,diagonal_mul];rfl
  have hr (j : Var n 0) : D 0 j *ᵥ r = unscaled n c (x i) j • r := by
    funext k
    rw [unscaled_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
    change ((a j • M (z,0) j) * W) k i = a j * _
    rw [Matrix.smul_mul,he,Matrix.smul_apply,mul_diagonal,mul_comm (W k i)];rfl

  choose B hB hB' using fun j => Cyclic.descend hk hζ ha hU hg hG hh
    (show ∀ t, G (z,ζ*t) - U (z,t) * G (z,t) = t^k • H t from hf)
    (hM j) (hc.mono fun _ h => h j)
  have ht (j) : term k (difference (fun p => M p j) G) z = B j 0 :=
    term_of_factor (F:=difference (fun p => M p j) G)
      (((hM j).mul hg).sub (hg.mul (analyticAt_const (v:=M (z,0) j)))) (hB j) (hB' j)
  have hm' (j : Var n 0) : AnalyticAt ℂ (fun t => D t j) 0 :=
    (analyticAt_const (v:=a j)).smul (hM j)
  have h' (j : Var n 0) : AnalyticAt ℂ (fun t => a j • B j t) 0 ∧
      ∀ t, D t j * G (z,t) - G (z,t) * D 0 j = t^k • (a j • B j t) := by
    refine ⟨(analyticAt_const (v:=a j)).smul (hB j),fun t => ?_⟩
    change (a j • M (z,t) j) * _ - _ * (a j • M (z,0) j) = _
    rw [smul_mul_assoc,mul_smul_comm,←smul_sub,hB',smul_comm]
  have hd := fixed_direction P D b k (fun t => G (z,t))
    hk hg hG hm' (fun j t => a j • B j t) h' hid (unscaled n c (x i)) l r hlr hl hr
  have hpartial := (Jac.partial_has (analytic_original n z (unscaled n c (x i)))).fderiv
  change fderiv ℂ (original n z) _ = _ at hpartial
  have hmap : original n z = fcValues P := (original_eq _ hs).trans hP
  rw [hmap] at hpartial
  rw [←hpartial]
  refine Eq.trans ?_ hd
  congr 1
  funext j
  rw [unscaled_apply,ht,smul_mulVec,dotProduct_smul];rfl

end XXZ.Step61.Site

end

/-! Joint version of Bethe.inhomogeneousSectorTransfer_cycle
and the covariance calculation in FcReadCurve.fcRead_cycle. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Bethe Step60.Free.Reflection Auxiliary Fixed.Comparison

variable {L n : ℕ} {α : ℂ} {M : ShiftOps n}

theorem cycle (m : ℕ) (p : Fin L) (hs : sinh α ≠ 0)
    (θ : ℂ → Shifts L) (ha : AnalyticAt ℂ θ 0) (h₀ : θ 0 = 0) :
    ∃ U : ℂ × ℂ → Matrix (Sector L m) (Sector L m) ℂ, AnalyticAt ℂ U (α,0) ∧
      ∀ z, sinh z ≠ 0 → U (z,0) = 1 ∧ ∀ t u,
        inhomogeneousSectorTransfer L m z (fcShiftCycle p (θ t)) u * U (z,t) =
        U (z,t) * inhomogeneousSectorTransfer L m z (θ t) u := by
  suffices h : ∀ r (p : Fin L), L ≤ p.val+r → ∀ θ : ℂ → Shifts L,
      AnalyticAt ℂ θ 0 → θ 0 = 0 →
        ∃ U : ℂ × ℂ → Matrix (Sector L m) (Sector L m) ℂ, AnalyticAt ℂ U (α,0) ∧
          ∀ z, sinh z ≠ 0 → U (z,0) = 1 ∧ ∀ t u,
            inhomogeneousSectorTransfer L m z (fcShiftCycle p (θ t)) u * U (z,t) =
            U (z,t) * inhomogeneousSectorTransfer L m z (θ t) u from h L p (by omega) θ ha h₀
  intro r
  induction r with
  | zero => intro p hp;omega
  | succ r ih =>
    intro p hp d hd hz
    by_cases h : p.val + 1 < L
    · let q : Fin L := ⟨p.val+1,h⟩
      have hpq : p.val+1 = q.val := rfl
      obtain ⟨V,hV,hT⟩ := ih q (by omega) (fun t => d t ∘ Equiv.swap p q)
        (analyticAt_pi_iff.mpr fun _ => analyticAt_pi_iff.mp hd _) (by simp [hz])
      let R := fun x : ℂ × ℂ => checkedR m p q x.1 (d x.2 q - d x.2 p)
      have hr : AnalyticAt ℂ R (α,0) := by
        have id' : AnalyticAt ℂ (id : Shifts L → Shifts L) 0 := analyticAt_id
        have hc := Moving.checked m p q hs (v:=fun y => y q - y p)
          ((analyticAt_pi_iff.mp id' q).sub (analyticAt_pi_iff.mp id' p)) (by simp)
        exact hc.comp_of_eq (f:=fun x : ℂ × ℂ => (x.1,d x.2))
          (analyticAt_fst.prod (hd.comp (f:=Prod.snd) analyticAt_snd)) (by simp [hz])
      refine ⟨fun x => V x * R x,hV.mul hr,fun z hz' => ⟨?_,?_⟩⟩
      · simp [R,hz,checkedR_zero _ _ _ hz',(hT z hz').1]
      intro t u
      rw [fcShiftCycle_step hpq,←mul_assoc,(hT z hz').2,mul_assoc,
        show inhomogeneousSectorTransfer L m z (d t ∘ Equiv.swap p q) u * R (z,t) =
          R (z,t) * inhomogeneousSectorTransfer L m z (d t) u from
          inhomogeneousSectorTransfer_adjacent m hpq hz' (d t) u,mul_assoc]
    have he : p.val + 1 = L := by omega
    refine ⟨fun _ => 1,analyticAt_const,fun z _ => ⟨rfl,fun t u => ?_⟩⟩
    rw [fcShiftCycle_last p he,inhomogeneousSectorTransfer_last_sign m p he,mul_one,one_mul]

def inputs (n : ℕ) (z : ℂ) (θ : Shifts (2*n)) : Var n 0 ⊕ ℂ → Sq n ℂ :=
  Sum.elim (fun j => fcSiteCoordinates n θ j • 1)
    (inhomogeneousSectorTransfer (2*n) n z θ)

def Reads (M : ShiftOps n) (α : ℂ) :=
  ∀ᶠ z in 𝓝[≠] α, ∃ P : Var n 0 → FcExpr (Var n 0 ⊕ ℂ),
    ∀ᶠ θ in 𝓝 0, ∀ j, M (z,θ) j = (P j).matrix (inputs n z θ)

theorem Reads.curve (h : Reads M α) (hs : sinh α ≠ 0) (i : Var n 0) :
    ∃ (k : ℕ) (ζ : ℂ) (θ : ℂ → Shifts (2*n)) (U : ℂ × ℂ → Sq n ℂ),
      0 < k ∧ IsPrimitiveRoot ζ k ∧ AnalyticAt ℂ θ 0 ∧ θ 0 = 0 ∧
      (∀ t, fcSiteCoordinates n (θ t) = Pi.single i (-(t^k))) ∧
      AnalyticAt ℂ U (α,0) ∧ (∀ᶠ z in 𝓝 α, U (z,0) = 1) ∧
      ∀ᶠ z in 𝓝[≠] α, ∀ᶠ t in 𝓝 0, ∀ j,
        M (z,θ (ζ*t)) j * U (z,t) = U (z,t) * M (z,θ t) j := by
  obtain ⟨hk,ζ,hζ,θ,hθ,h₀,hc,hcy⟩ := fcDirections (n:=n) i
  obtain ⟨U,ha,hu⟩ := cycle (L:=2*n) n (fcDirectionStart (n:=n) i) hs θ hθ h₀
  have hn : ∀ᶠ z in 𝓝 α, sinh z ≠ 0 := continuous_sinh.continuousAt.eventually_ne hs
  refine ⟨_,ζ,θ,U,hk,hζ,hθ,h₀,hc,ha,hn.mono (fun z hz => (hu z hz).1),?_⟩
  have ht : Tendsto θ (𝓝 0) (𝓝 0) := by simpa only [h₀] using hθ.continuousAt.tendsto
  have ht' : Tendsto (fun t : ℂ => ζ*t) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Continuous (fun t : ℂ => ζ*t) by fun_prop).tendsto 0
  filter_upwards [h,hn.filter_mono nhdsWithin_le_nhds] with z h' hz
  obtain ⟨P,hP⟩ := h'
  filter_upwards [hcy,ht.eventually hP,(ht.comp ht').eventually hP] with t ht₀ h₁ h₂
  intro j
  simp only [Function.comp_apply] at h₂
  rw [h₁,h₂]
  apply (P j).intertwine
  rintro (k|u)
  · simp only [inputs,Sum.elim_inl,hc,mul_pow,hζ.pow_eq_one,one_mul,smul_mul_assoc,
      mul_smul_comm,mul_one]
  simp only [inputs,Sum.elim_inr,ht₀]
  exact (hu z hz).2 _ _

end XXZ.Step61.Site

end



