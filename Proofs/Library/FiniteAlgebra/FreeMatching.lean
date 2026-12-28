import XXZ.PhaseThreeFreeEstimates
import XXZ.PhaseThreePrimitiveInterpolate
import Mathlib.Topology.Algebra.MvPolynomial
section
-- PhaseThreeFreeSections

/-! Step 60, free point §4. Extract all the local inverse branches
simultaneously. This uses the same homogeneous specialization as
RealizedAt.locally_injective (FcHomogeneous, FcSpecialize). For this
direction the existence of a full number of regular characters on
a dense family suffices: the matrix identity supplies the inverse
differential for each limiting value. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37.WeightedMap

variable {κ : Type} [Fintype κ] {m : ℕ} {f : κ → MvPolynomial κ ℂ}

theorem RealizedAt.sections {C : κ → ℂ} (h : RealizedAt f m C)
    {y : ℕ → κ → ℂ} (hy : Tendsto y atTop (𝓝 C)) :
    ∃ z : Fin m → κ → ℂ, Function.Injective z ∧
      ∀ i, evaluate f (z i) = C ∧ ∃ u : ℕ → κ → ℂ,
        Tendsto u atTop (𝓝 (z i)) ∧ ∀ᶠ k in atTop, evaluate f (u k) = y k := by
  obtain ⟨B,hB,hA,hreg⟩ := h
  choose P hp using fun i => expression_exists (f i)
  have hF (x : κ → ℂ) (j : κ) : evaluate f x j = (P j).eval x := hp j x
  have hd := hB.self_of_nhds
  have hid : ∀ᶠ y in 𝓝 C, ∀ j, (P j).matrix (B y) = y j • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    filter_upwards [hreg,hB] with y hy hy'
    exact fc_identity_closure _ P hF B hy (fun j => (hy' j).continuousAt)
  have hinj : ∀ (r : Fin m → ℂ) (z : κ → ℂ), r ≠ 0 →
      (∀ j, B C j *ᵥ r = z j • r) → ∃ U ∈ 𝓝 z, Set.InjOn (evaluate f) U := by
    intro r z hr he'
    obtain ⟨l,hu,hl⟩ := common_left_of_normal (B C) hA r z hr he'
    exact fc_local_inj _ B P C z l r hF hd hid hu hl he'
  obtain ⟨c,hc,ht⟩ := mem_closure_iff_seq_limit.mp (mem_of_mem_nhds hreg)
  choose v w hv hw hf he' using (show ∀ k,
      ∃ (v : Fin m → Fin m → ℂ) (w : Fin m → κ → ℂ), (∀ i, v i ≠ 0) ∧
        Function.Injective w ∧ (∀ i, evaluate f (w i) = c k) ∧
        ∀ i j, B (c k) j *ᵥ v i = w i j • v i from hc)
  let v' := fun k i => ‖v k i‖⁻¹ • v k i
  have hv' (k i) : ‖v' k i‖ = 1 := by
    unfold v'
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv k i))]
  have he'' (k i j) : B (c k) j *ᵥ v' k i = w k i j • v' k i := by
    unfold v'
    rw [mulVec_smul, he', smul_comm]
  obtain ⟨r,z,hr,hz,hjoint⟩ := fc_specialize _ B C c v' w (fun j => (hd j).continuousAt)
    ht hv' he'' hw hf hinj
  refine ⟨z,hz,fun i => ?_⟩
  obtain ⟨l,hu,hl⟩ := common_left_of_normal (B C) hA (r i) (z i) (hr i) (hjoint i)
  have hC := fc_value_eq _ _ P C (z i) l (r i) hF hid.self_of_nhds hu hl (hjoint i)
  refine ⟨hC,?_⟩
  obtain ⟨hs,hi,ho⟩ := fc_differential_bijective _ B P C (z i) l (r i)
    hF hd hid hu hl (hjoint i)
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ (evaluate f) (z i))
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr ho)
  have he : HasStrictFDerivAt (evaluate f) (e : (κ → ℂ) →L[ℂ] (κ → ℂ)) (z i) := by
    unfold e
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hs
  have hy' : Tendsto y atTop (𝓝 (evaluate f (z i))) := by rw [hC]; exact hy
  exact ⟨_, he.localInverse_tendsto.comp hy', hy'.eventually he.eventually_right_inverse⟩

end XXZ.Step37.WeightedMap
end
end
section
-- PhaseThreeFreeLifting

/-! Step 60, free point §§2–4. Translate the local inverse branches
back to monic polynomial pairs. The centre coordinates from Step 61
are exactly the low coefficients of (4) when both degrees are b. -/
noncomputable section
open Polynomial Filter Lagrange
open scoped Topology
namespace XXZ.Step60.Free.ODE
open Step37.WeightedMap Step61.Auxiliary

variable {b : ℕ} {ι : Type} {B : Finset ι} {x : ι → ℂ} {y : ℕ → ι → ℂ}

theorem coord_eq (z : Idx b b → ℂ) :
    coord b (first z) (second ordinary z) = z := by
  funext i
  cases i with
  | inl j =>
    change (first z).coeff j.val = z (.inl j)
    rw [first_coeff]
    simp [Step61.Auxiliary.P,j.isLt]
  | inr j =>
    change (second ordinary z).coeff j.val = z (.inr j)
    rw [second_coeff]
    simp [Step61.Auxiliary.S,j.isLt,j.isLt.ne]

theorem first_degree (z : Idx b b → ℂ) :
    (first z).Monic ∧ (first z).natDegree = b := by
  have hb : (first z).coeff b = 1 := by rw [first_coeff]; simp [Step61.Auxiliary.P]
  have hd : (first z).natDegree ≤ b := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [first_coeff]
    simp [Step61.Auxiliary.P,hi.ne',show ¬i<b by omega]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hd hb,
    natDegree_eq_of_le_of_coeff_ne_zero hd (hb.trans_ne one_ne_zero)⟩

theorem second_degree (z : Idx b b → ℂ) : (second ordinary z).degree < ↑b := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [second_coeff]
  by_cases he : i = b
  · simp [Step61.Auxiliary.S,he]
  simp [Step61.Auxiliary.S,he,show ¬i<b by omega]

private theorem monic_output {P R : ℂ[X]} (hm : P.Monic) (hl : R.degree < P.degree) :
    (P^2-X*wronskian P R).Monic := by
  apply (hm.pow 2).sub_of_left
  by_cases hw : wronskian P R = 0
  · rw [hw,mul_zero,degree_zero]
    exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (hm.pow 2).ne_zero)
  have hr : R ≠ 0 := by
    intro hr
    exact hw (by rw [hr,wronskian_zero_right])
  have hlt : R.natDegree < P.natDegree := (natDegree_lt_natDegree_iff hr).mpr hl
  have hw' := natDegree_wronskian_lt_add hw
  rw [sq,mul_comm X,degree_mul_X,degree_mul (p := P) (q := P),degree_eq_natDegree hw,
    degree_eq_natDegree hm.ne_zero]
  exact_mod_cast (show (wronskian P R).natDegree + 1 < P.natDegree + P.natDegree by omega)

theorem of_center (hB : B.card = 2*b) {z : Idx b b → ℂ}
    (hz : evaluate (@center b b) z = low b (nodal B x)) :
    Pair (nodal B x) (first z) (second ordinary z) := by
  obtain ⟨hm,hd⟩ := first_degree z
  have hl : (second ordinary z).degree < (first z).degree := by
    rw [degree_eq_natDegree hm.ne_zero,hd]
    exact second_degree z
  have hp : Pair (centerPolynomial z) (first z) (second ordinary z) := by
    refine ⟨hm,hl,?_⟩
    simp [centerPolynomial,scalar,Step61.Auxiliary.A]
  have he : (centerPolynomial z).natDegree = 2*b := by
    have hh := hp.degree
    rw [degree_eq_natDegree (p := centerPolynomial z)
      (by rw [hp.wr]; exact (monic_output hm hl).ne_zero),degree_eq_natDegree hm.ne_zero,hd] at hh
    rw [two_mul]
    exact_mod_cast hh
  have hn : (nodal B x).natDegree = 2*b := by rw [natDegree_nodal,hB]
  have eq : centerPolynomial z = nodal B x := by
    ext k
    rcases lt_trichotomy k (2*b) with hk|hk|hk
    · let i : Idx b b := finSumFinEquiv.symm ⟨k,by omega⟩
      have hi : eqIndex i = k := by simp [eqIndex,i]
      rw [←hi,centerPolynomial_low]
      exact congrFun hz i
    · subst k
      have cm : (centerPolynomial z).Monic := hp.wr.symm ▸ monic_output hm hl
      exact (show (centerPolynomial z).coeff (2*b) = 1 by rw [←he,coeff_natDegree,cm.leadingCoeff]).trans
        (show (nodal B x).coeff (2*b) = 1 by rw [←hn,coeff_natDegree,nodal_monic.leadingCoeff]).symm
    rw [coeff_eq_zero_of_natDegree_lt (he.trans_lt hk),coeff_eq_zero_of_natDegree_lt (hn.trans_lt hk)]
  exact eq ▸ hp

theorem MatrixFamily.lifts (h : MatrixFamily b (nodal B x)) (hB : B.card = 2*b)
    (hy : ∀ j, Tendsto (fun k => y k j) atTop (𝓝 (x j))) :
    ∃ z : Fin ((2*b).choose b) → Idx b b → ℂ, Function.Injective z ∧
      ∀ i, Pair (nodal B x) (first (z i)) (second ordinary (z i)) ∧
        ∃ p r : ℕ → ℂ[X], CoeffLimit p (first (z i)) ∧ CoeffLimit r (second ordinary (z i)) ∧
          ∀ᶠ k in atTop, Pair (nodal B (y k)) (p k) (r k) := by
  have ht : Tendsto (fun k => low b (nodal B (y k))) atTop (𝓝 (low b (nodal B x))) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    exact Step61.Fixed.Comparison.Fused.interp_limit (Set.infinite_univ (α := ℂ))
      (d := B.card) (P := fun k => nodal B (y k)) (Q := nodal B x)
      (Eventually.of_forall fun _ => natDegree_nodal.le)
      (fun t _ => eval_limit_nodal B hy tendsto_const_nhds) (eqIndex i)
  obtain ⟨z,hz,hz'⟩ := RealizedAt.sections h ht
  refine ⟨z,hz,fun i => ?_⟩
  obtain ⟨he,u,hu,hv⟩ := hz' i
  refine ⟨of_center hB he, fun k => first (u k),fun k => second ordinary (u k),?_,?_,
    hv.mono fun k hk => of_center hB hk⟩
  · intro j
    simp only [first_coeff]
    exact (MvPolynomial.continuous_eval _).continuousAt.tendsto.comp hu
  intro j
  simp only [second_coeff]
  exact (MvPolynomial.continuous_eval _).continuousAt.tendsto.comp hu

end XXZ.Step60.Free.ODE
end
end
section
-- PhaseThreeFreeCompressionActual

/-! Step 60, free point §4. Work on the actual homogeneous
eigenspace, indexed by the columns with one fixed signed pattern.
The simultaneous compression was proved coefficientwise at real
spectral parameters. Reassemble the complex polynomial matrix at
any complex spectral point. -/
noncomputable section
open Matrix Polynomial Finset
namespace XXZ.Step60.Free
open Step33 Step34 Step37 Step61.Fixed Direct
variable {n : ℕ} {p : Pairing n}

theorem diff_actual_coeff (n j : ℕ) :
    diff ((transferOver n ℂ).map fun q => q.coeff j) = toComplex (opSlope n 0 j) := by
  rw [actual_coeff]
  have he := ev_complexPoly ((transferCoeff n j).map derivative)
  refine Eq.trans ?_ he
  apply congrArg ev
  apply Matrix.ext
  intro i k
  exact derivative_map _ _

private theorem diff_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ[X][X]) (z : ℂ) :
    ∃ m : ℕ, diff (T.map (eval (C z))) =
      ∑ j ∈ range m, (z^j) • diff (T.map fun q => q.coeff j) := by
  let g := fun i : ι × ι => (T i.1 i.2).natDegree
  let m := univ.sup g + 1
  refine ⟨m,?_⟩
  apply Matrix.ext
  intro i k
  have he : (T i k).natDegree < m :=
    Nat.lt_succ_of_le (Finset.le_sup (f := g) (mem_univ (i,k)))
  change (derivative ((T i k).eval (C z))).eval 0 = _
  rw [eval_eq_sum_range' he,derivative_sum,eval_finsetSum,Matrix.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  change (derivative ((T i k).coeff j * (C z)^j)).eval 0 =
    z^j * (derivative ((T i k).coeff j)).eval 0
  rw [mul_comm ((T i k).coeff j),←map_pow,derivative_C_mul,eval_mul,eval_C]

namespace FreeFrame

variable (F : FreeFrame p)

def compression (i : Word n) (z : ℂ) :
    Matrix ↥(F.columns i) ↥(F.columns i) ℂ :=
  ((toComplex F.U).transpose * diff (actual n z) * toComplex F.U).submatrix
    Subtype.val Subtype.val

theorem compression_diagonal (i : Word n) (z : ℂ) :
    F.compression i z = diagonal (fun j : ↥(F.columns i) => F.linear j z) := by
  apply Matrix.ext
  intro a b
  by_cases hab : a = b
  · subst b
    rw [diagonal_apply_eq]
    rfl
  have hs : F.singleSet a = F.singleSet b :=
    (mem_filter.mp a.property).2.trans (mem_filter.mp b.property).2.symm
  obtain ⟨m,he⟩ := diff_sum (transferOver n ℂ) z
  simp_rw [diff_actual_coeff] at he
  rw [diagonal_apply_ne _ hab,compression,actual,submatrix_apply,he,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  have hc := F.compressed j a b (fun h => hab (Subtype.ext h)) hs
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,toComplex,toComplex,
    ←Matrix.transpose_map,←Matrix.map_mul,←Matrix.map_mul,Matrix.map_apply,hc,map_zero,smul_zero]

end FreeFrame
end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreeJointLimit

/-! Step 60, free point §4. A convergent joint eigenvalue tuple
on a family tending to diagonal matrices is realized on a single
column. Compactness of the unit sphere is applied to one joint
eigenvector (cf. FcSpecialize), with no simplicity assumption. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free

theorem joint_limit {ι κ : Type} [Fintype ι] [DecidableEq ι] (s : Finset κ)
    {M : ℕ → κ → Matrix ι ι ℂ} {L : ℕ → κ → ℂ} {v : ℕ → ι → ℂ}
    {d : κ → ι → ℂ} {l : κ → ℂ}
    (hm : ∀ j ∈ s, Tendsto (fun k => M k j) atTop (𝓝 (diagonal (d j))))
    (hl : ∀ j ∈ s, Tendsto (fun k => L k j) atTop (𝓝 (l j)))
    (hv : ∀ᶠ k in atTop, v k ≠ 0)
    (he : ∀ᶠ k in atTop, ∀ j ∈ s, M k j *ᵥ v k = L k j • v k) :
    ∃ i, ∀ j ∈ s, d j i = l j := by
  classical
  obtain ⟨a,ha⟩ := hv.exists
  let w (k : ℕ) := if v k ≠ 0 then v k else v a
  let u (k : ℕ) := ‖w k‖⁻¹ • w k
  have hu (k) : u k ∈ Metric.sphere (0 : ι → ℂ) 1 := by
    have hn : w k ≠ 0 := by unfold w; split <;> assumption
    rw [Metric.mem_sphere,dist_zero_right]
    unfold u
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have he' : ∀ᶠ k in atTop, ∀ j ∈ s, M k j *ᵥ u k = L k j • u k := by
    filter_upwards [hv,he] with k hk hk'
    intro j hj
    unfold u w
    rw [ite_eq_left hk,mulVec_smul,hk' j hj,smul_comm]
  obtain ⟨r,hr,φ,hφ,ht⟩ := (isCompact_sphere _ _).tendsto_subseq hu
  have hr₀ : r ≠ 0 := fun h => by simp [h] at hr
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hr₀
  change r i ≠ 0 at hi
  refine ⟨i,fun j hj => ?_⟩
  have left : Tendsto (fun k => (M (φ k) j *ᵥ u (φ k)) i) atTop (𝓝 ((diagonal (d j) *ᵥ r) i)) := by
    simp only [Matrix.mulVec,dotProduct]
    refine tendsto_finsetSum _ fun b _ => ?_
    have hc : Continuous (fun A : Matrix ι ι ℂ => A i b) := by fun_prop
    exact ((hc.tendsto _).comp ((hm j hj).comp hφ.tendsto_atTop)).mul (tendsto_pi_nhds.mp ht b)
  have right := ((hl j hj).comp hφ.tendsto_atTop).mul (tendsto_pi_nhds.mp ht i)
  have eq := tendsto_nhds_unique left (right.congr' ((hφ.tendsto_atTop.eventually he').mono
    fun k hk => congrFun (hk j hj).symm i))
  rw [mulVec_diagonal] at eq
  exact mul_right_cancel₀ hi eq

end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreeGeneralSites

/-! Step 60, free point §§3–4. For a fixed signed group use a
matrix limit, rather than any prior matching of generic eigenvalue
branches to homogeneous columns. At each generic site the eigenvalue
derivatives for a solution of (4) act on one common nonzero vector.
After specialization the limit is one actual compressed diagonal
entry, with the same column at every node. -/
noncomputable section
open Polynomial Filter Lagrange Finset Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.FreeFrame
open XXZ.Step60.Free.ODE
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n} (F : FreeFrame p)

def affine (i : Word n) (P R : ℂ[X]) (j : Fin n) :=
  F.prefactor i j * (F.shift i j + slopeCoeff (sample p j) *
    slopeValue (F.nodePoly i) P R (squared p j))

structure Compatible (i : Word n) (P R : ℂ[X]) : Prop where
  pair : ODE.Pair (F.nodePoly i) P R
  eq : ∀ j ∈ F.freeSet i, F.linear i (sample p j) = F.affine i P R j

/-- Data confined to the generic-site calculation and the limit
of the compressed derivative matrices. The set of free labels and
the pattern of singly occupied modes are fixed by i. -/
structure GeneralSites (i : Word n) where
  y : ℕ → Fin (2*n) → ℂ
  t : ℕ → Fin n → ℂ
  a : ℕ → Fin n → ℂ
  s : ℕ → Fin n → ℂ
  A : ℕ → Fin n → Matrix ↥(F.columns i) ↥(F.columns i) ℂ
  ylim : ∀ j, Tendsto (fun k => y k j) atTop (𝓝 (signedNode p j))
  tlim : ∀ j ∈ F.freeSet i, Tendsto (fun k => t k j) atTop (𝓝 (fixedT (sample p j)))
  alim : ∀ j ∈ F.freeSet i, Tendsto (fun k => a k j) atTop (𝓝 (fixedA (sample p j)))
  slim : ∀ j ∈ F.freeSet i, Tendsto (fun k => s k j) atTop (𝓝 (fixedVac n (sample p j)))
  Alim : ∀ j ∈ F.freeSet i,
    Tendsto (fun k => A k j) atTop (𝓝 (F.compression i (sample p j)))
  generic : ∀ᶠ k in atTop, ∀ P R,
    ODE.Pair (nodal (F.freeSet i) (movedSq p y k)) P R →
      ∃ (L : Fin n → ℂ) (v : ↥(F.columns i) → ℂ), v ≠ 0 ∧
        ∀ j ∈ F.freeSet i, A k j *ᵥ v = L j • v ∧ P.eval (movedSq p y k j) ≠ 0 ∧
          Nonempty (Baxter.Branch (nodal (F.singleSet i) (y k)) P
            (movedRoot p y k j) (t k j) (a k j) (s k j) (L j))

variable {F} {i : Word n} {P R : ℂ[X]} {q r : ℕ → ℂ[X]}

namespace GeneralSites
variable (G : F.GeneralSites i)

theorem root_lim (j : Fin n) :
    Tendsto (fun k => movedRoot p G.y k j) atTop (𝓝 (root p j)) := G.ylim _

theorem sq_lim (j : Fin n) :
    Tendsto (fun k => movedSq p G.y k j) atTop (𝓝 (squared p j)) := (G.root_lim j).pow 2

theorem rate_limit (hp : CoeffLimit q P) (hr : CoeffLimit r R)
    (heq : ∀ᶠ k in atTop, ODE.Pair (nodal (F.freeSet i) (movedSq p G.y k)) (q k) (r k))
    (j : Fin n) (hj : j ∈ F.freeSet i) {L : ℕ → ℂ}
    (hb : ∀ᶠ k in atTop, (q k).eval (movedSq p G.y k j) ≠ 0 ∧
      Nonempty (Baxter.Branch (nodal (F.singleSet i) (G.y k)) (q k)
        (movedRoot p G.y k j) (G.t k j) (G.a k j) (G.s k j) (L k))) :
    Tendsto L atTop (𝓝 (F.affine i P R j)) := by
  obtain ⟨hd,hd'⟩ := F.single_ne i j hj
  have hw := G.root_lim j
  have hs := G.sq_lim j
  have hs' := der_limit_nodal (F.freeSet i) G.sq_lim hs
  have hplus := eval_limit_nodal (F.singleSet i) G.ylim hw
  have hminus := eval_limit_nodal (F.singleSet i) G.ylim hw.neg
  have h₁ := der_limit_nodal (F.singleSet i) G.ylim hw.neg
  have he := hp.slope hr G.sq_lim (card_freePairs p (F.σ i)) heq
    j hj (squared_injective p) (squared_ne p j)
  have hl := (hminus.div hplus hd).mul ((G.slim j hj).add
    ((((G.tlim j hj).const_mul 2).mul (G.alim j hj)).mul
      ((h₁.div hminus hd').sub ((hw.const_mul 2).mul he))))
  rw [affine,←F.specialize i j hj]
  apply hl.congr'
  filter_upwards [hb,heq,hs.eventually_ne (squared_ne p j),
    hs'.eventually_ne (ODE.simple (squared_injective p) hj),
    hplus.eventually_ne hd,hminus.eventually_ne hd'] with k hk he' hsq hder hpos hneg
  exact (regular_formula hk.2.some he' hsq (eval_nodal_at_node hj) hder hk.1 hpos hneg).symm

theorem column (hc : ODE.Pair (F.nodePoly i) P R) (hp : CoeffLimit q P) (hr : CoeffLimit r R)
    (heq : ∀ᶠ k in atTop, ODE.Pair (nodal (F.freeSet i) (movedSq p G.y k)) (q k) (r k)) :
    ∃ c : ↥(F.columns i), F.Compatible c P R := by
  classical
  let E (k : ℕ) := ODE.Pair (nodal (F.freeSet i) (movedSq p G.y k)) (q k) (r k) ∧
    ∃ (L : Fin n → ℂ) (v : ↥(F.columns i) → ℂ), v ≠ 0 ∧
      ∀ j ∈ F.freeSet i, G.A k j *ᵥ v = L j • v ∧ (q k).eval (movedSq p G.y k j) ≠ 0 ∧
        Nonempty (Baxter.Branch (nodal (F.singleSet i) (G.y k)) (q k)
          (movedRoot p G.y k j) (G.t k j) (G.a k j) (G.s k j) (L j))
  have hE : ∀ᶠ k in atTop, E k :=
    (heq.and G.generic).mono fun _ hk => ⟨hk.1,hk.2 _ _ hk.1⟩
  let L (k : ℕ) := if e : E k then e.2.choose else 0
  let v (k : ℕ) := if e : E k then e.2.choose_spec.choose else 0
  have hsol : ∀ᶠ k in atTop, v k ≠ 0 ∧
      ∀ j ∈ F.freeSet i, G.A k j *ᵥ v k = L k j • v k ∧ (q k).eval (movedSq p G.y k j) ≠ 0 ∧
        Nonempty (Baxter.Branch (nodal (F.singleSet i) (G.y k)) (q k)
          (movedRoot p G.y k j) (G.t k j) (G.a k j) (G.s k j) (L k j)) := by
    filter_upwards [hE] with k hk
    simp only [L,v,dite_eq_left hk]
    exact hk.2.choose_spec.choose_spec
  obtain ⟨c,he⟩ := joint_limit (F.freeSet i) (M := G.A) (v := v) (L := L)
    (d := fun j c => F.linear c (sample p j)) (l := F.affine i P R)
    (fun j hj => (F.compression_diagonal i (sample p j)) ▸ G.Alim j hj)
    (fun j hj => G.rate_limit hp hr heq j hj (hsol.mono fun _ hk => (hk.2 j hj).2))
    (hsol.mono fun _ hk => hk.1) (hsol.mono fun _ hk j hj => (hk.2 j hj).1)
  have hs : F.singleSet c = F.singleSet i := (mem_filter.mp c.property).2
  have hf : F.freeSet c = F.freeSet i := (group_data p (w := F.σ c) (w' := F.σ i) hs).1
  refine ⟨c,⟨by rw [F.nodePoly_eq hs];exact hc,?_⟩⟩
  intro j hj
  rw [he j (hf ▸ hj)]
  simp only [affine,prefactor,shift,hs,F.nodePoly_eq hs]

end GeneralSites
end XXZ.Step60.Free.FreeFrame
end
end
section
-- PhaseThreeFreeMatching

/-! Step 60, free point §4. The finite number of columns is fixed
by the free Slater decomposition. Local inverse branches give this
many distinct solutions; the uniqueness part of (6) ensures that the
columns obtained by taking limits are all different. Hence they
cover the signed group. There is no labelling assumption on the
general sites and no input about convergence of a particular
eigenvalue to a particular column of the homogeneous transfer. -/
noncomputable section
open Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step60.Free
open XXZ.Step60.Free.ODE
open Step33 Step34 Step37 Step61.Auxiliary
variable {n : ℕ} {p : Pairing n}

namespace FreeFrame
variable {F : FreeFrame p} {i : Word n} {P R Q S : ℂ[X]}

namespace Compatible

theorem recovered (h : F.Compatible i P R) (j : Fin n) (hj : j ∈ F.freeSet i) :
    F.recovered i j = slopeValue (F.nodePoly i) P R (squared p j) := by
  apply mul_left_cancel₀ (show slopeCoeff (sample p j) ≠ 0 from
    (point_spec p (mode p j)).slopeCoeff_ne)
  apply add_left_cancel (a := F.shift i j)
  apply mul_left_cancel₀ (F.prefactor_ne i j hj)
  exact (F.recover i j hj).symm.trans (h.eq j hj)

theorem unique (h : F.Compatible i P R) (k : F.Compatible i Q S) : P = Q ∧ R = S :=
  h.pair.ext_of_slope k.pair (squared_injective p) (squared_ne p)
    (fun j hj => (h.recovered j hj).symm.trans (k.recovered j hj))

end Compatible

theorem GeneralSites.covers (G : F.GeneralSites i)
    (hm : ODE.MatrixFamily (doubles p (F.σ i)).card (F.nodePoly i)) :
    ∃ U V : ↥(F.columns i) → ℂ[X],
      (∀ a : ↥(F.columns i), F.Compatible a (U a) (V a)) ∧
        ∀ a b, U a = U b → V a = V b → a = b := by
  obtain ⟨z,hz,hz'⟩ := hm.lifts (card_freePairs p (F.σ i)) G.sq_lim
  have ha (a) : ∃ c : ↥(F.columns i), F.Compatible c (first (z a)) (second ordinary (z a)) := by
    obtain ⟨h₀,q,r,hq,hr,he⟩ := hz' a
    exact G.column h₀ hq hr he
  choose u hu using ha
  have he {a b} (h : first (z a) = first (z b))
      (k : second ordinary (z a) = second ordinary (z b)) : a = b := by
    apply hz
    exact (coord_eq (z a)).symm.trans ((congrArg₂ (coord _) h k).trans (coord_eq (z b)))
  have hi : Function.Injective u := by
    intro a b h
    have hh := hu a
    rw [h] at hh
    have hd := hh.unique (hu b)
    exact he hd.1 hd.2
  have hb := (Fintype.bijective_iff_injective_and_card u).mpr
    ⟨hi,by rw [Fintype.card_fin,F.columns_card]⟩
  let e := Equiv.ofBijective u hb
  refine ⟨fun a => first (z (e.symm a)),fun a => second ordinary (z (e.symm a)),?_,
    fun a b h k => e.symm.injective (he h k)⟩
  intro a
  have hh := hu (e.symm a)
  have h : u (e.symm a) = a := e.apply_symm_apply a
  rw [h] at hh
  exact hh

theorem resolved_of_sites (hm : F.matrixFamilies)
    (hg : ∀ i, Nonempty (F.GeneralSites i)) : Nonempty F.Resolved := by
  choose U V h hsep using fun i => (hg i).some.covers (hm i)
  let self (i : Word n) : ↥(F.columns i) := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine ⟨⟨fun i => U i (self i),fun i => V i (self i),fun i => (h i (self i)).pair,
    ?_,fun i => (h i (self i)).eq⟩⟩
  intro i j hs hu hv
  let v : ↥(F.columns i) := ⟨j,mem_filter.mpr ⟨mem_univ _,hs.symm⟩⟩
  have he := (h j (self j)).unique (h i v)
  exact congrArg Subtype.val (hsep i (self i) v (hu.trans he.1) (hv.trans he.2))

end FreeFrame

def GroupsAt (n : ℕ) :=
  ∃ (p : Pairing n) (F : FreeFrame p), F.matrixFamilies ∧ ∀ i, Nonempty (F.GeneralSites i)

theorem GroupsAt.resolved (h : GroupsAt n) : ResolvedAt n := by
  obtain ⟨p,F,hm,hg⟩ := h
  exact ⟨p,F,FreeFrame.resolved_of_sites hm hg⟩

theorem GroupsAt.tests (h : GroupsAt n) : TestsAt n := by
  obtain ⟨p,F,⟨H⟩⟩ := h.resolved
  exact F.tests H.regular

theorem groups_testProducts (h : ∀ᶠ n in atTop, GroupsAt n) : TestProducts :=
  testProducts_of_eventually (h.mono fun _ hn => hn.tests)

open Arithmetic Step22 in
theorem groups_log (h : ∀ᶠ n in atTop, GroupsAt n) :
    ∀ᶠ n in atTop, 0 ≤ Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ∧
      Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤
        52 * dimR n * lengthR n * Real.log (2 * lengthR n) := by
  filter_upwards [h,eventually_ge_atTop 1] with n hn hpos
  exact hn.tests.log_bound hpos

open Arithmetic Step22 in
theorem groups_limits (h : ∀ᶠ n in atTop, GroupsAt n) (hl : LeadingBound) :
    (∃ c : ℝ, ∀ᶠ n in atTop, |angleValue (xxzPoly n) 2| ≤
      c * (Real.log (2 * lengthR n) / lengthR n)) ∧
    Tendsto (fun n => angleValue (xxzPoly n) 2) atTop (𝓝 0) ∧
    Tendsto geometricMean atTop (𝓝 (1/2)) := by
  have ht := groups_testProducts h
  exact ⟨abs_angle_two_le ht.productBound hl,ht.angle_two hl,ht.geometricMean_tendsto hl⟩

end XXZ.Step60.Free
end
end
