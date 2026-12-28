import XXZ.PhaseFourSiteXXXRadius
import XXZ.PhaseFourSiteXXXLimit
import XXZ.PhaseFourSiteXXXKnown
import Mathlib.Topology.Baire.CompleteMetrizable

/-! Step 60, isotropic §3. Fix a sequence of positive anisotropies
tending to zero. The exceptional locus from each paired-site
calculation and the exceptional locus of (5) can simultaneously be
excluded on a dense subset of ordered rational sites. -/
noncomputable section
open Complex Filter Polynomial
open scoped Topology
namespace XXZ.Step61.Site.XXX
open Step37 FcWronskian Step65.Det.Isotropic.Rational

variable {n L : ℕ} {z : ℂ} {θ : Fin (2*n) → ℂ}

theorem sites_monic (θ : Fin L → ℂ) : (sites θ).IsMonicOfDegree L := by
  refine ⟨?_,monic_prod_X_sub_C _ _⟩
  rw [sites,natDegree_prod_of_monic]
  · simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one]
  exact fun _ _ => monic_X_sub_C _

theorem sites_scaled (θ : Fin (2*n) → ℂ) (z : ℂ) :
    (sites θ).scaleRoots (z^2) = ∏ i, (X - C (sinh (shifts θ z i)^2)) := by
  unfold sites
  generalize (Finset.univ : Finset (Fin (2*n))) = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,mul_scaleRoots_of_noZeroDivisors,ih,
      X_sub_C_scaleRoots,shifts,fcDirectionShift_sinh,mul_pow,mul_comm (θ i ^ 2)]

theorem analytic_coeff (z : ℂ) (θ : Fin L → ℂ) (k : ℕ) :
    AnalyticAt ℂ (fun δ : Fin L → ℂ => (sites (fun i => z*δ i)).coeff k) θ := by
  let r (δ : Fin L → ℂ) (j : Fin L) := (z*δ j)^2
  have hδ (j : Fin L) : AnalyticAt ℂ (fun δ : Fin L → ℂ => δ j) θ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin L => ℂ) j).analyticAt θ
  have hr (j : Fin L) : AnalyticAt ℂ (fun δ => r δ j) θ :=
    (analyticAt_const.mul (hδ j)).pow 2
  let P : (MvPolynomial (Fin L) ℂ)[X] := ∏ j : Fin L, (X - C (MvPolynomial.X j))
  have h := AnalyticAt.aeval_mvPolynomial (f:=r) hr (P.coeff k)
  simpa only [MvPolynomial.aeval_eq_eval,P,←coeff_map,Polynomial.map_prod,
    Polynomial.map_sub,map_C,map_X,MvPolynomial.eval_X] using! h

theorem scaled_coordinates (n : ℕ) (hz : z ≠ 0) :
    AnalyticOnNhd ℂ (fun θ => fcSiteCoordinates n (shifts θ z)) Set.univ ∧
      Function.Surjective (fun θ => fcSiteCoordinates n (shifts θ z)) := by
  constructor
  · intro θ _
    apply AnalyticAt.pi (f:=fun i δ => fcSiteCoordinates n (shifts δ z) i)
    intro i
    simpa only [fcSiteCoordinates,shifts,fcDirectionShift_sinh,sites] using
      analytic_coeff z θ (finSumFinEquiv i).val
  intro y
  obtain ⟨δ,rfl⟩ := fcSiteCoordinates_surjective n y
  refine ⟨fun i => sinh (δ i) / z,?_⟩
  funext i
  simp only [fcSiteCoordinates,shifts,fcDirectionShift_sinh,mul_div_cancel₀ _ hz]

theorem coordinates (n : ℕ) :
    AnalyticOnNhd ℂ (fun θ : Fin (2*n) → ℂ =>
      fun i : Fin (2*n) => (sites θ).coeff i.val) Set.univ ∧
    Function.Surjective (fun θ : Fin (2*n) → ℂ =>
      fun i : Fin (2*n) => (sites θ).coeff i.val) := by
  constructor
  · intro θ _
    apply AnalyticAt.pi (f:=fun i : Fin (2*n) => fun δ => (sites δ).coeff i.val)
    intro i
    simpa only [one_mul] using analytic_coeff 1 θ i.val
  intro y
  obtain ⟨δ,hδ⟩ := fcSiteCoordinates_surjective n (fun i => y (fcDirectionStart i))
  refine ⟨fun j => sinh (δ j),?_⟩
  funext i
  let j := finSumFinEquiv.symm (show Fin (n+n) from ⟨i.val,by rw [←two_mul]; exact i.isLt⟩)
  have he : fcDirectionStart j = i := by ext; simp [fcDirectionStart,j]
  have hh := congrFun hδ j
  rw [he] at hh
  simpa only [sites,fcSiteCoordinates,j,Equiv.apply_symm_apply] using hh

theorem avoid {ι : Type} [Fintype ι] {f : (Fin L → ℂ) → ι → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hs : Function.Surjective f)
    {p : MvPolynomial ι ℂ} (hp : p ≠ 0) :
    IsOpen {θ | MvPolynomial.eval (f θ) p ≠ 0} ∧ Dense {θ | MvPolynomial.eval (f θ) p ≠ 0} := by
  let g := fun θ => MvPolynomial.eval (f θ) p
  have hg : AnalyticOnNhd ℂ g Set.univ := fun θ _ =>
    (AnalyticOnNhd.eval_mvPolynomial p _ (Set.mem_univ _)).comp (hf θ trivial)
  constructor
  · exact isOpen_ne_fun (continuous_iff_continuousAt.mpr fun θ =>
      (hg θ trivial).continuousAt) continuous_const
  intro θ
  apply mem_closure_iff_frequently.mpr
  intro h
  have he : g =ᶠ[𝓝 θ] (fun _ => 0) := h.mono fun _ hx => not_not.mp hx
  have hz := hg.eq_of_eventuallyEq analyticOnNhd_const he
  apply hp
  apply MvPolynomial.funext
  intro y
  obtain ⟨δ,rfl⟩ := hs y
  exact (congrFun hz δ).trans (map_zero _).symm

theorem generic_sequence {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    {b : ℕ → MvPolynomial (Index n) ℂ} (hb : ∀ i, b i ≠ 0) :
    Dense {θ : Fin (2*n) → ℂ | (∀ m, m ≤ n → Good n m (sites θ)) ∧
      ∀ i, MvPolynomial.eval (fcSiteCoordinates n (shifts θ (a i))) (b i) ≠ 0} := by
  obtain ⟨B,hB,hg⟩ := generic_good n
  have h0 := avoid (coordinates n).1 (coordinates n).2 hB
  have hi (i : ℕ) := scaled_coordinates n (ofReal_ne_zero.mpr (ha i).ne')
  have hd (i : ℕ) := avoid (hi i).1 (hi i).2 (hb i)
  have ht := dense_iInter_of_isOpen (fun i => (hd i).1) (fun i => (hd i).2)
  apply (h0.2.inter_of_isOpen_left ht h0.1).mono
  rintro θ ⟨hθ,hθ'⟩
  exact ⟨hg _ (sites_monic θ) hθ,fun i => Set.mem_iInter.mp hθ' i⟩

end XXZ.Step61.Site.XXX

end

/-! A version of FcComplete.paired_physical that retains the
explicit condition on the exchange radius. The exceptional
polynomial is chosen once for a fixed positive η. -/
noncomputable section
open Complex Matrix Filter Polynomial
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step33 Step37 FcWronskian Bethe FcPairing Step65.Det.Isotropic.Rational

variable {n : ℕ}

def Physical (n : ℕ) (z : ℂ) (θ : Fin (2*n) → ℂ) (y : Index n → ℂ) : Prop :=
  ∃ (τ : ℂ → ℂ) (v : Word n → ℂ), v ≠ 0 ∧ ScalarEquation n z θ y τ ∧
    ∀ u, inhomogeneousSectorTransfer (2*n) n z θ u *ᵥ v = τ u • v

theorem paired (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ b : MvPolynomial (Index n) ℂ, b ≠ 0 ∧
      ∀ θ, MvPolynomial.eval (fcSiteCoordinates n θ) b ≠ 0 →
      (∃ r, SwapRadius (2*n) n η r ∧ SmallSites r θ) →
      ∀ y, mapCoeff n (cosh η) y = fcSiteCoordinates n θ → Physical n η θ y := by
  classical
  have he : sinh (η:ℂ) ≠ 0 := by
    rw [← ofReal_sinh,ofReal_ne_zero]
    exact (Real.sinh_pos_iff.mpr hη).ne'
  have hd : 1 < ‖cosh (η:ℂ)‖ := by
    rw [← ofReal_cosh,norm_real,Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)]
    exact Real.one_lt_cosh.mpr hη.ne'
  obtain ⟨b,hb,hc⟩ := generic_separation n hη
  obtain ⟨a,ha,hw⟩ := regular_solutions n hη hb
  refine ⟨a,ha,?_⟩
  rintro θ hθ ⟨r,hs,ht⟩ x hx
  obtain ⟨v,h,sep⟩ := hc x ((hw _ hθ).2 x hx) θ hx
  let A := halfShift η v
  have h0 := (paired_geometry_of_separated η A hd sep).2.2.2
  obtain ⟨p,_,hp⟩ := h.paired_candidate
  obtain ⟨T,hT,ht'⟩ := TransferPolynomial.sectorTransfer_polynomial (2*n) n he θ
  have heq (u : ℂ) : T.map (evalRingHom (crossingVariable η u)) =
      inhomogeneousSectorTransfer (2*n) n η θ u := Matrix.ext (ht' u)
  have com : ∀ y ∈ crossingVariable η '' {u | TransferSpectralParameterRegular η A u},
      ∀ z ∈ crossingVariable η '' {u | TransferSpectralParameterRegular η A u},
      Commute (T.map (evalRingHom y)) (T.map (evalRingHom z)) := by
    rintro _ ⟨u,_,rfl⟩ _ ⟨w,_,rfl⟩
    rw [heq,heq]
    exact inhomogeneousSectorTransfer_commute _ _ _ he _ _ _
  have spec : ∀ z ∈ crossingVariable η '' {u | TransferSpectralParameterRegular η A u},
      p.eval z ∈ spectrum ℂ (T.map (evalRingHom z)) := by
    rintro _ ⟨u,hu,rfl⟩
    rw [heq,crossingVariable,hp u hu]
    exact h.paired_spectrum hd sep hs ht u hu
  obtain ⟨ψ,hψ,hψ'⟩ := common_vector_of_polynomial_spectrum (2*n) T p hT
    (paired_infinite hη h0) com spec
  let e (u : FcParameter) := p.eval (crossingVariable η u.val)
  have hτ (u : FcParameter) :
      inhomogeneousSectorTransfer (2*n) n η θ u.val *ᵥ ψ = e u • ψ := by
    rw [←heq]
    exact hψ' _
  obtain ⟨τ,hb,hu⟩ := physical_equation hη hψ hx
    (t:=e) (fun u => h.candidate_identity hη h0 hp u.val u.property) hτ
  exact ⟨τ,ψ,hψ,hb,hu⟩

def Typical (n : ℕ) (θ : Fin (2*n) → ℂ) : Prop :=
  (∀ m, m ≤ n → Good n m (sites θ)) ∧
  ∃ᶠ z in 𝓝[≠] (0:ℂ), ∀ y, site n (cosh z) y = (sites θ).scaleRoots (z^2) →
    Physical n z (shifts θ z) y

theorem typical (n : ℕ) : closure {θ | Typical n θ} ∈ 𝓝 0 := by
  obtain ⟨a,ha,h⟩ := exists_seq_forall_of_frequently
    (show ∃ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0 from self_mem_nhdsWithin).frequently)
  choose b hb he using fun i => paired n (h i)
  have hd := generic_sequence h hb
  have hh : Tendsto (fun i => (a i:ℂ)) atTop (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa [Function.comp_def] using (continuous_ofReal.tendsto _).comp (ha.mono_right nhdsWithin_le_nhds)
    exact Eventually.of_forall fun i => ofReal_ne_zero.mpr (h i).ne'
  obtain ⟨U,hU,hu⟩ := eventually_iff_exists_mem.mp (small_shifts n (2*n))
  filter_upwards [interior_mem_nhds.mpr hU] with θ hθ
  apply mem_closure_iff.mpr
  intro W hW hw
  obtain ⟨φ,⟨hφ,hφ'⟩,hf⟩ := hd.inter_open_nonempty (W ∩ interior U)
    (hW.inter isOpen_interior) ⟨_,hw,hθ⟩
  refine ⟨φ,hφ,hf.1,hh.frequently (Eventually.frequently ?_)⟩
  filter_upwards [hh.eventually (hu φ (interior_subset hφ'))] with i hi y hy
  apply he i _ (hf.2 i) hi y
  exact (fcSiteCoordinates_iff n _ _ _).mpr (hy.trans (sites_scaled φ _))

end XXZ.Step61.Site.XXX

end

/-! Isotropic §3, equation (6) on the rational transfer matrix.
Compactness gives a common limiting vector for all spectral
parameters. One nonzero component of that vector supplies the
spectral polynomial itself, without any regularity assumption
on eigenvectors as functions of η. -/
noncomputable section
open Complex Matrix Filter Polynomial Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step33 Step37 FcWronskian Bethe Step65.Det.Isotropic.Rational Auxiliary
  Step60.Free.Compression

variable {n m : ℕ} {θ : Fin (2*n) → ℂ} {x : Point n m} {w : ℂ → Index n → ℂ}

def Joint (n : ℕ) (θ : Fin (2*n) → ℂ) (τ : ℂ[X]) : Prop :=
  ∃ v : Word n → ℂ, v ≠ 0 ∧ ∀ b, transfer n θ (b-1/2) *ᵥ v = τ.eval b • v

theorem vectors (h : ∃ᶠ z in 𝓝[≠] (0:ℂ), Physical n z (shifts θ z) (w z)) :
    ∃ (z : ℕ → ℂ) (f : ℕ → ℂ → ℂ) (v : ℕ → Word n → ℂ) (u : Word n → ℂ),
      Tendsto z atTop (𝓝[≠] 0) ∧ Tendsto v atTop (𝓝 u) ∧ u ≠ 0 ∧
      (∀ i, ScalarEquation n (z i) (shifts θ (z i)) (w (z i)) (f i)) ∧
      ∀ i b, inhomogeneousSectorTransfer (2*n) n (z i) (shifts θ (z i)) b *ᵥ v i =
        f i b • v i := by
  obtain ⟨z,hz,hs⟩ := exists_seq_forall_of_frequently h
  choose f v hv he ht using hs
  let r (i : ℕ) := (‖v i‖:ℂ)⁻¹ • v i
  have hr (i) : r i ∈ Metric.sphere (0 : Word n → ℂ) 1 := by
    unfold r
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_real,
      Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv i))]
  obtain ⟨u,hu,φ,hφ,ht'⟩ := (isCompact_sphere _ _).tendsto_subseq hr
  have hn : u ≠ 0 := fun h => by simp [h] at hu
  refine ⟨z ∘ φ,f ∘ φ,r ∘ φ,u,hz.comp hφ.tendsto_atTop,ht',hn,
    fun i => he (φ i),fun i b => ?_⟩
  simp only [Function.comp_apply,r,mulVec_smul,ht]
  rw [smul_comm]

theorem transfer_column (θ : Fin (2*n) → ℂ) (u : Word n → ℂ)
    (j : Word n) : Poly (4*n) (fun b => (transfer n θ (b-1/2) *ᵥ u) j / u j) := by
  have h (k : Word n) := (spectral (θ:=θ) j k).mul (Poly.const 0 (u k))
  have he := Poly.sum univ (fun k _ => h k)
  simp only [Matrix.mulVec,dotProduct,div_eq_mul_inv]
  exact (he.mul (Poly.const 0 (u j)⁻¹)).mono (by omega)

theorem transfer_value {z : ℕ → ℂ} {f : ℕ → ℂ → ℂ}
    {v : ℕ → Word n → ℂ} {u : Word n → ℂ}
    (hz : Tendsto z atTop (𝓝[≠] 0)) (hv : Tendsto v atTop (𝓝 u)) (hu : u ≠ 0)
    (ht : ∀ i b, inhomogeneousSectorTransfer (2*n) n (z i) (shifts θ (z i)) b *ᵥ v i =
        f i b • v i) :
    ∃ τ : ℂ[X], τ.natDegree ≤ 4*n ∧ Joint n θ τ ∧
      ∀ b, Tendsto (fun i => f i (z i*(b-1/2))) atTop (𝓝 (τ.eval b)) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  change u j ≠ 0 at hj
  obtain ⟨τ,hτ,he⟩ := transfer_column θ u j
  have hvec (b : ℂ) := tendsto_vec ((scaled_limit n θ (b-1/2)).comp hz) hv
  have hf (b) : Tendsto (fun i => f i (z i*(b-1/2))) atTop (𝓝 (τ.eval b)) := by
    rw [he]
    apply ((tendsto_pi_nhds.mp (hvec b) j).div (tendsto_pi_nhds.mp hv j) hj).congr'
    filter_upwards [(tendsto_pi_nhds.mp hv j).eventually_ne hj] with i hi
    simp only [Function.comp_apply,ht,Pi.smul_apply,Pi.div_apply,smul_eq_mul,mul_div_cancel_right₀ _ hi]
  refine ⟨τ,hτ,⟨u,hu,fun b => ?_⟩,hf⟩
  exact tendsto_nhds_unique_of_eventuallyEq (hvec b) ((hf b).smul hv)
    (Eventually.of_forall fun i => ht i _)

theorem equation (h : Factor x w)
    (he : ∃ᶠ z in 𝓝[≠] (0:ℂ), Physical n z (shifts θ z) (w z)) :
    ∃ τ : ℂ[X], Baxter n (sites θ) (first x) τ ∧ Joint n θ τ := by
  obtain ⟨z,f,v,u,hz,hv,hu,hs,ht⟩ := vectors he
  obtain ⟨τ,hτ,hj,hf⟩ := transfer_value hz hv hu ht
  obtain ⟨a,ha,hq⟩ := q_limit h
  refine ⟨τ,⟨hτ,fun b => ?_⟩,hj⟩
  have hL := ((hf b).mul ((den_limit n b).comp hz)).mul ((hq b).comp hz)
  have hR := (((num_limit θ (b+1/2) (b-1/2)).comp hz).mul ((hq (b-1)).comp hz)).add
    (((num_limit θ (b-1/2) (b+1/2)).comp hz).mul ((hq (b+1)).comp hz))
  have hh := tendsto_nhds_unique_of_eventuallyEq hL hR (by
    filter_upwards [hz.eventually self_mem_nhdsWithin] with i hi
    exact scaled_equation hi (hs i) m b)
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero ha)
  linear_combination hh

theorem Typical.realize (h : Typical n θ) (hl : Step65.Det.Isotropic.Rational.Lift x (sites θ)) :
    ∃ τ : ℂ[X], Baxter n (sites θ) (first x) τ ∧ Joint n θ τ := by
  obtain ⟨w,u,p,V,R,hu,_,hV,_,he,hv,hw⟩ := hl
  have hf : Factor x w := ⟨u,V,hu,hV,he,hv.constant,hw.mono fun _ hy =>
    ⟨hy.1,hy.2.2.2.2.1⟩⟩
  apply equation hf
  refine (h.2.and_eventually (hw.filter_mono nhdsWithin_le_nhds)).mono ?_
  exact fun _ hz => hz.1 _ hz.2.2.2.2.2.2.2

end XXZ.Step61.Site.XXX

end

