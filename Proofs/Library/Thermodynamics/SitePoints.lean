import XXZ.PhaseFourSiteIdentity
import XXZ.PhaseThreeAxisSingleton
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! A transfer value with simple spectrum at one nearby
homogeneous parameter. The parameter may lie off the imaginary
axis. Use it only to obtain a nonvanishing analytic test. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe

variable {n m d : ℕ} {θ : Shifts (2*n)} {P : Formula n}
    {U : Mat n} {H : ℂ → Sq n ℂ} {A B : Word n → ℂ → ℂ[X]}
    {t : Word n → ℂ → ℂ → ℂ}

theorem test_continuous (n : ℕ) :
    Continuous (Arithmetic.Axis.test (n:=n)) := by
  let d := Fintype.card (Word n)
  let r (i : Fin (d+1)) := (i.val:ℂ)
  have hinj : Function.Injective r := by
    intro i j e
    apply Fin.ext
    unfold r at e
    exact_mod_cast e
  let w (M : Sq n ℂ) i := M.charpoly.eval (r i)
  have hw (i) : Continuous (fun M => w M i) := by
    simp only [w,Matrix.eval_charpoly]
    exact (continuous_const.sub continuous_id).matrix_det
  have eq (M : Sq n ℂ) : M.charpoly = Lagrange.interpolate Finset.univ r (w M) := by
    apply Lagrange.eq_interpolate hinj.injOn
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    rw [Finset.card_univ,Fintype.card_fin,Nat.cast_lt,Matrix.charpoly_natDegree_eq_dim]
    exact Nat.lt_succ_self _
  unfold Arithmetic.Axis.test
  apply Continuous.matrix_det
  simp only [eq,Lagrange.interpolate_apply,map_sum,derivative_C_mul,map_mul,aeval_C,
    Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,one_mul]
  exact continuous_finsetSum _ fun i _ => (hw i).smul
    (Lagrange.basis Finset.univ r i).derivative.continuous_aeval

theorem common_parameter {f : Word n → ℂ → ℂ}
    (ha : ∀ i, AnalyticOnNhd ℂ (f i) Set.univ) (hi : Function.Injective f) :
    ∃ u, Function.Injective (fun i => f i u) := by
  have h (i j : Word n) : ∀ᶠ u in 𝓝[≠] (0:ℂ), f i u = f j u → i = j := by
    by_contra! he
    obtain ⟨u,_,hne⟩ := he.exists
    exact hne (hi ((ha i).eq_of_frequently_eq (ha j) (he.mono (fun _ hu => hu.1))))
  obtain ⟨u,hu⟩ := (eventually_all.mpr fun i => eventually_all.mpr (h i)).exists
  exact ⟨u,fun {i j} => hu i j⟩

theorem simple_diagonal {M W : Sq n ℂ} {b : Word n → ℂ} (hu : IsUnit W.det)
    (he : M * W = W * diagonal b) (hb : Function.Injective b) :
    Arithmetic.Axis.test M ≠ 0 := by
  have hc : M.charpoly = (diagonal b).charpoly := by
    conv_lhs => rw [←Matrix.one_mul M,←Matrix.mul_nonsing_inv W hu,
      Matrix.mul_assoc,charpoly_mul_comm,Matrix.mul_assoc,he,←Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu,Matrix.one_mul]
  apply Arithmetic.Axis.test_ne
  rw [hc,charpoly_diagonal,Polynomial.separable_prod_X_sub_C_iff]
  exact hb

theorem Homogeneous.anchor (h : Homogeneous n m d U H A B t) (hr : UnscaledRead P)
    (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ᶠ z in 𝓝[≠] angle d m, ∃ u, Arithmetic.Axis.test (Step60.Fusion.T n z u) ≠ 0 := by
  have he (i) : ∀ᶠ z in 𝓝[≠] angle d m,
      AnalyticOnNhd ℂ (t i z) Set.univ ∧ A i z = Q n (scalarOutput P z 0 (t i z)) := by
    obtain ⟨w,hw,he⟩ := h.coordinates hm hd i
    filter_upwards [he,hw.site_eq (h.frame.line i),h.eigen.filter_mono nhdsWithin_le_nhds,
      (h.branch i).baxter.filter_mono nhdsWithin_le_nhds,
      (h.frame.line i).nonzero.filter_mono nhdsWithin_le_nhds,Jac.delta_event hm hd,
      eventually_all.mpr (fun j : Fin n => pivot_event j (angle d m))]
      with z hx hs hz hb hv hc hp
    have hq : ScalarEquation n z 0 (w z) (t i z) := by
      refine ⟨(fcSiteCoordinates_iff n 0 _ _).mpr (by simpa using hs),?_⟩
      rw [hx.1] at hb
      exact hb
    have ht : ∀ u, inhomogeneousSectorTransfer (2*n) n z 0 u *ᵥ column H i z =
        t i z u • column H i z := hz i
    refine ⟨analytic_spectrum hc.1 hv ht,?_⟩
    rw [hr _ hc.1 (fun j => (hp j).2) _ _ _ ⟨_,hv,ht⟩ hq,hx.1]
  refine ((h.frequently_injective hm hd).and_eventually
    ((eventually_all.mpr he).and ((h.eigen.and h.frame.unit).filter_mono nhdsWithin_le_nhds))).mono ?_
  rintro z ⟨hi,hh,ht,hu⟩
  have hinj : Function.Injective (fun i => t i z) := by
    intro i j e
    apply hi
    change t i z = t j z at e
    change A i z = A j z
    rw [(hh i).2,(hh j).2,e]
  obtain ⟨u,hb⟩ := common_parameter (fun i => (hh i).1) hinj
  refine ⟨u,simple_diagonal hu ?_ hb⟩
  apply Matrix.ext
  intro k i
  rw [mul_diagonal]
  exact (congrFun (ht i u) k).trans (mul_comm _ _)

theorem Homogeneous.test_near (h : Homogeneous n m d U H A B t)
    (hr : UnscaledRead P) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ u, ∀ᶠ θ : Shifts (2*n) in 𝓝 0, ∀ᶠ z in 𝓝[≠] angle d m,
      Arithmetic.Axis.test (inhomogeneousSectorTransfer (2*n) n z θ u) ≠ 0 := by
  let α := angle d m
  have hs : sinh α ≠ 0 := by
    simpa only [α,one_mul,Nat.cast_one] using
      angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  obtain ⟨r,hr',hn⟩ := Metric.mem_nhds_iff.mp (continuous_sinh.continuousAt.eventually_ne hs)
  obtain ⟨a,⟨u,hu⟩,ha⟩ := ((h.anchor hr hm hd).and_eventually
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds α hr'))).exists
  have hh : Continuous (fun θ =>
      Arithmetic.Axis.test (inhomogeneousSectorTransfer (2*n) n a θ u)) :=
    (test_continuous n).comp (fcTransfer_continuous n a u)
  refine ⟨u,?_⟩
  filter_upwards [hh.continuousAt.eventually_ne hu] with θ hθ
  have hol : AnalyticOnNhd ℂ (fun z =>
      Arithmetic.Axis.test (inhomogeneousSectorTransfer (2*n) n z θ u)) (Metric.ball α r) := by
    intro z hz
    apply Arithmetic.Axis.analytic_test
    exact Step60.Free.Physical.entry n (z:=z) (η:=id) analyticAt_id (hn hz)
      (δ:=fun _ => θ) analyticAt_const (u:=fun _ => u) analyticAt_const
  by_contra! hz
  exact hθ (hol.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball α r).isPreconnected (Metric.mem_ball_self hr') hz ha)

end XXZ.Step61.Site

end

/-! The generic physical sample follows from the test for a
single transfer value and the continued scalar equations. -/
noncomputable section
open Polynomial Complex Matrix Filter Module
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe

variable {n m d : ℕ} {z u : ℂ} {θ : Shifts (2*n)} {P : Formula n}
    {U : Mat n} {H : ℂ → Sq n ℂ} {A B : Word n → ℂ → ℂ[X]}
    {t : Word n → ℂ → ℂ → ℂ}

theorem root_count {M : Sq n ℂ} (ht : Arithmetic.Axis.test M ≠ 0) (e : ℂ) :
    M.charpoly.rootMultiplicity e ≤ 1 := by
  by_contra! h
  obtain ⟨hz,hd⟩ := (one_lt_rootMultiplicity_iff_isRoot M.charpoly_monic.ne_zero).mp h
  have hs : e ∈ spectrum ℂ M := by rw [Matrix.mem_spectrum_iff_isRoot_charpoly];exact hz
  obtain ⟨v,hv,he⟩ := (WallExchange.spectrum_mulVec_iff M e).mp hs
  let D := aeval M M.charpoly.derivative
  have inv : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht)
  apply hv
  calc
    v = (D⁻¹ * D) *ᵥ v := by rw [inv,one_mulVec]
    _ = 0 := by
      rw [←mulVec_mulVec]
      have h0 : D *ᵥ v = 0 := by
        unfold D
        rw [Arithmetic.Axis.action_poly he,show M.charpoly.derivative.eval e = 0 from hd,zero_smul]
      rw [h0,mulVec_zero]

theorem distinct_roots {M : Sq n ℂ} (ht : Arithmetic.Axis.test M ≠ 0) :
    ∃ b : Word n → ℂ, Function.Injective b ∧ ∀ i, b i ∈ spectrum ℂ M := by
  have hd : M.charpoly.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro e
    rw [Polynomial.count_roots]
    exact root_count ht e
  let S := M.charpoly.roots.toFinset
  have he : Fintype.card (Word n) = Fintype.card (↥S) := by
    rw [Fintype.card_coe,show S.card = _ from Multiset.toFinset_card_of_nodup hd,
      ←(IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots,Matrix.charpoly_natDegree_eq_dim]
  let b := Fintype.equivOfCardEq he
  refine ⟨fun i => (b i).val,Subtype.val_injective.comp b.injective,?_⟩
  intro i
  exact (Bethe.spectral_root_iff M _).mp (Multiset.mem_toFinset.mp (b i).property)

theorem same_line {M N : Sq n ℂ} {v : Word n → ℂ} {e : ℂ}
    (ht : Arithmetic.Axis.test M ≠ 0)
    (hv : v ≠ 0) (he : M *ᵥ v = e • v) (hc : Commute M N) :
    ∃ y : ℂ, N *ᵥ v = y • v := by
  let V := Module.End.eigenspace M.toLin' e
  have hm : v ∈ V := Module.End.mem_eigenspace_iff.mpr he
  have hn : N *ᵥ v ∈ V := by
    apply Module.End.mem_eigenspace_iff.mpr
    change M *ᵥ (N *ᵥ v) = _
    rw [mulVec_mulVec,hc.eq,←mulVec_mulVec,he,mulVec_smul]
  have hl : finrank ℂ V ≤ 1 := by
    have hx := LinearMap.finrank_eigenspace_le M.toLin' e
    rw [Matrix.charpoly_toLin'] at hx
    exact hx.trans (root_count ht e)
  have hp : 0 < finrank ℂ V :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v,hm⟩,fun h => hv (congrArg Subtype.val h)⟩
  obtain ⟨c,hh⟩ := exists_smul_eq_of_finrank_eq_one (show finrank ℂ V = 1 by omega)
    (x:=⟨v,hm⟩) (fun h => hv (congrArg Subtype.val h)) ⟨_,hn⟩
  exact ⟨c,(congrArg Subtype.val hh).symm⟩

theorem physical_point (hr : UnscaledRead P) (he : Eligible P z θ)
    (ht : Arithmetic.Axis.test (inhomogeneousSectorTransfer (2*n) n z θ u) ≠ 0) :
    Nonempty (PhysicalPoint n z θ) := by
  let M := inhomogeneousSectorTransfer (2*n) n z θ
  obtain ⟨b,hi,hb⟩ := distinct_roots ht
  choose v hv hM using fun i => (WallExchange.spectrum_mulVec_iff (M u) (b i)).mp (hb i)
  choose τ hτ using fun i y => same_line ht (hv i) (hM i)
    (inhomogeneousSectorTransfer_commute (2*n) n z he.1 θ u y)
  have h0 (i) : τ i u = b i := by
    have hz : (τ i u-b i) • v i = 0 := by
      rw [sub_smul,←hτ,←hM,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (hv i))
  refine ⟨⟨fun i => scalarOutput P z θ (τ i),v,τ,hv,?_,
    fun i => hr.solution he ⟨_,hv i,hτ i⟩,hτ⟩⟩
  intro i j h
  exact hi ((h0 i).symm.trans ((congrFun h u).trans (h0 j)))

theorem frequent_imaginary (m d : ℕ) : ∃ᶠ z in 𝓝[≠] angle d m, conj z = -z := by
  let f := fun y : ℝ => angle d m + y * I
  have h : Tendsto f (𝓝[≠] 0) (𝓝[≠] angle d m) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous f := by unfold f;fun_prop
      simpa [f] using (hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with y hy
    change f y ≠ angle d m
    simp [f,show y ≠ 0 from hy]
  exact h.frequently (Eventually.frequently (Eventually.of_forall fun y => by
    have he : conj (angle d m) = -angle d m := by
      apply Complex.ext <;> simp [angle_re]
    simp [f,he,add_comm]))

theorem Homogeneous.physical_points (h : Homogeneous n m d U H A B t)
    (hm : 2 ≤ m) (hd : d.Coprime m) : PhysicalPoints n m d := by
  obtain ⟨P,hr⟩ := unscaled_read n
  obtain ⟨u,hu⟩ := h.test_near hr hm hd
  refine ⟨fun _ => 1,analyticAt_const,(Eventually.of_forall fun _ => one_ne_zero).frequently,?_⟩
  filter_upwards [hu] with θ ht _ _
  refine ((frequent_imaginary m d).and_eventually
    ((eligible_event P θ (angle d m)).and ht)).mono ?_
  exact fun _ hz => ⟨hz.1,physical_point hr hz.2.1 hz.2.2⟩

theorem Homogeneous.variations (h : Homogeneous n m d U H A B t)
    (hm : 2 ≤ m) (hd : d.Coprime m) : ∀ i, SiteVariation n m d (A i) (B i) :=
  h.variation_of_points hm hd (h.physical_points hm hd)

end XXZ.Step61.Site

end

