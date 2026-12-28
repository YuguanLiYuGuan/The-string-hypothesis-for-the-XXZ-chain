import XXZ.PhaseThreeFreeExpressions
import XXZ.FcRealization
import XXZ.FcSitesDense
section
-- PhaseThreeFreeObservations

/-! Step 60, free point §4. Build the matrices of the coefficients
of f and Xg from the normalized slope matrices. Recover the low
coefficients of P,R by the fixed ordered expressions from §3.
At the centre it suffices that the starting observations are
diagonal. No division by P at the centre is involved. -/
noncomputable section
open Polynomial Matrix Finset Lagrange Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Recovery
open Step37 Step61.Auxiliary
open XXZ.Step60.Free.ODE

abbrev Observations := ℕ ⊕ ℕ

def data (f P R : ℂ[X]) : Observations → ℂ :=
  Sum.elim f.coeff (X*numerator P R).coeff

variable {ι : Type} {B : Finset ι} {b : ℕ}

/-- One choice of expressions for all nodes and all pairs. -/
theorem uniform (hb : B.card = 2*b) :
    ∃ E : Idx b b → FcExpr Observations, ∀ (x : ι → ℂ) (P R : ℂ[X]),
      ODE.Pair (nodal B x) P R →
      ∀ i, (E i).eval (data (nodal B x) P R) = coord b P R i := by
  let α := {t : (ι → ℂ) × ℂ[X] × ℂ[X] // ODE.Pair (nodal B t.1) t.2.1 t.2.2}
  let Y : α → Observations → ℂ := fun a => data (nodal B a.val.1) a.val.2.1 a.val.2.2
  obtain ⟨E,hE⟩ := expressions (x := fun a : α => a.val.1) (P := fun a => a.val.2.1)
    (R := fun a => a.val.2.2) hb (fun a => a.property)
    (fun j => Known.coord Y (.inl j)) (fun j => Known.coord Y (.inr j))
  exact ⟨E,fun x P R h => hE ⟨(x,P,R),h⟩⟩

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def basisCoeff (B : Finset ι) [DecidableEq ι] (x : ι → ℂ) (j : ι) (l : ℕ) :=
  (X * (C (x j) * nodal (B.erase j) x)).coeff l

theorem basisCoeff_zero [DecidableEq ι] (x : ι → ℂ) (j : ι) :
    basisCoeff B x j 0 = 0 := by simp [basisCoeff]

theorem basisCoeff_succ [DecidableEq ι] (x : ι → ℂ) (j : ι) (l : ℕ) :
    basisCoeff B x j (l+1) = x j * (nodal (B.erase j) x).coeff l := by
  rw [basisCoeff,coeff_X_mul,coeff_C_mul]

theorem sum_basisCoeff [DecidableEq ι] (x e : ι → ℂ) (l : ℕ) :
    (∑ j ∈ B, basisCoeff B x j l * e j) = (X*interp B x e).coeff l := by
  rw [interp,mul_sum,finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [basisCoeff,←coeff_mul_C]
  congr 1
  rw [map_mul]
  ac_rfl

def observations (B : Finset ι) [DecidableEq ι] (x : ι → ℂ)
    (A : ι → Matrix κ κ ℂ) : Observations → Matrix κ κ ℂ :=
  Sum.elim (fun l => (nodal B x).coeff l • 1)
    (fun l => ∑ j ∈ B, basisCoeff B x j l • A j)

theorem observation_values [DecidableEq ι] (x : ι → ℂ) {P R : ℂ[X]}
    (hp : ODE.Pair (nodal B x) P R) (hi : Function.Injective x) (hn : ∀ j, x j ≠ 0)
    (A : ι → Matrix κ κ ℂ) (v : κ → ℂ)
    (he : ∀ j ∈ B, A j *ᵥ v = slopeValue (nodal B x) P R (x j) • v) :
    ∀ r, observations B x A r *ᵥ v = data (nodal B x) P R r • v := by
  intro r
  cases r with
  | inl l => simp [observations,data,smul_mulVec]
  | inr l =>
    change (∑ j ∈ B, basisCoeff B x j l • A j) *ᵥ v = (X*numerator P R).coeff l • v
    rw [hp.interp_eq hi hn,←sum_basisCoeff,Finset.sum_smul,sum_mulVec]
    exact sum_congr rfl fun j hj => by rw [smul_mulVec,he j hj,smul_smul]

/-- Ordered expressions preserve a common eigenvector and its
evaluated eigenvalue, even away from normality. -/
theorem expression_values {α : Type} (E : FcExpr α)
    {A : α → Matrix κ κ ℂ} {d : α → ℂ} {v : κ → ℂ}
    (he : ∀ j, A j *ᵥ v = d j • v) :
    E.matrix A *ᵥ v = E.eval d • v :=
  (E.eigen (l := 0) (by intro; simp) he).2

theorem normal_of_diagonal {A : Matrix κ κ ℂ}
    (ha : ∀ i j, i ≠ j → A i j = 0) : IsStarNormal A := by
  have hd : A = diagonal A.diag := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j; rw [diagonal_apply_eq,diag_apply]
    rw [diagonal_apply_ne _ h,ha i j h]
  rw [hd]
  refine ⟨?_⟩
  change Commute (diagonal A.diag)ᴴ (diagonal A.diag)
  rw [diagonal_conjTranspose]
  exact commute_diagonal _ _

theorem expression_normal {α : Type} (E : FcExpr α)
    {A : α → Matrix κ κ ℂ} (ha : ∀ k i j, i ≠ j → A k i j = 0) :
    IsStarNormal (E.matrix A) := by
  apply normal_of_diagonal
  intro i j hij
  have he (k : α) : A k *ᵥ Pi.single j (1:ℂ) = A k j j • Pi.single j (1:ℂ) := by
    ext l
    by_cases hl : l = j
    · subst l; simp [mulVec_single]
    simp [mulVec_single,ha k l j hl,hl]
  have ht := congrFun (expression_values E he) i
  simpa [mulVec_single,hij] using ht

omit [Fintype κ] in
theorem observations_diagonal [DecidableEq ι] (x : ι → ℂ)
    {A : ι → Matrix κ κ ℂ} (ha : ∀ k ∈ B, ∀ i j, i ≠ j → A k i j = 0) :
    ∀ k i j, i ≠ j → observations B x A k i j = 0 := by
  rintro (k|k) i j h
  · simp [observations,h]
  change (∑ l ∈ B, basisCoeff B x l k • A l) i j = 0
  rw [Matrix.sum_apply]
  exact sum_eq_zero fun l hl => by rw [Matrix.smul_apply,ha l hl i j h,smul_zero]

end XXZ.Step60.Free.Recovery
end
end
section
-- PhaseThreeFreeObservationsDiff

/-! Step 60, free point §4. The interpolation coefficients used for
(6) are polynomial in the labelled simple roots. -/
noncomputable section
open Polynomial Matrix Finset Lagrange
open scoped Matrix.Norms.Operator
namespace XXZ.Step60.Free.Recovery
variable {α ι κ : Type} [Fintype α] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {x : (α → ℂ) → ι → ℂ} {u : (α → ℂ) → ℂ} {c : α → ℂ}

theorem eval_diff (B : Finset ι) (hd : ∀ j, DifferentiableAt ℂ (fun a => x a j) c)
    (hu : DifferentiableAt ℂ u c) :
    DifferentiableAt ℂ (fun a => (nodal B (x a)).eval (u a)) c := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [nodal_insert_eq_nodal hi,eval_mul,eval_sub,eval_X,eval_C]
    exact (hu.sub (hd i)).mul ih

theorem der_eval_diff (B : Finset ι) (hd : ∀ j, DifferentiableAt ℂ (fun a => x a j) c)
    (hu : DifferentiableAt ℂ u c) :
    DifferentiableAt ℂ (fun a => (derivative (nodal B (x a))).eval (u a)) c := by
  simp only [derivative_nodal,eval_finsetSum]
  exact DifferentiableAt.fun_sum fun _ _ => eval_diff _ hd hu

theorem nodal_diff (B : Finset ι) (hd : ∀ j, DifferentiableAt ℂ (fun a => x a j) c)
    (k : ℕ) : DifferentiableAt ℂ (fun a => (nodal B (x a)).coeff k) c := by
  induction B using Finset.induction_on generalizing k with
  | empty => simp
  | @insert i s hi ih =>
    simp only [nodal_insert_eq_nodal hi,sub_mul,coeff_sub,coeff_C_mul]
    refine DifferentiableAt.sub ?_ ((hd i).mul (ih k))
    cases k with
    | zero => simp
    | succ k => simpa only [coeff_X_mul] using ih k

theorem observations_diff (B : Finset ι)
    (hd : ∀ j, DifferentiableAt ℂ (fun a => x a j) c)
    {A : (α → ℂ) → ι → Matrix κ κ ℂ}
    (ha : ∀ j ∈ B, DifferentiableAt ℂ (fun a => A a j) c) (l : Observations) :
    DifferentiableAt ℂ (fun a => observations B (x a) (A a) l) c := by
  cases l with
  | inl i => exact (nodal_diff B hd i).smul_const _
  | inr i =>
    simp only [observations,Sum.elim_inr]
    refine DifferentiableAt.fun_sum fun j hj => DifferentiableAt.fun_smul ?_ (ha j hj)
    cases i with
    | zero => simp [basisCoeff_zero]
    | succ i =>
      simp only [basisCoeff_succ]
      exact (hd j).mul (nodal_diff _ hd i)

end XXZ.Step60.Free.Recovery
end
end
section
-- PhaseThreeFreeNormalize

/-! Step 60, free point §4. Solve the scalar affine relation (5)
for the slope at a nonzero free node w. Write p=D₀(w), q=D₀(-w),
r=D₀'(-w). The denominator of the matrix expression is 4*t*a*w*q.
It is nonzero already at the homogeneous point. In particular no
factor involving P or its values occurs in the reconstruction. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.Operator
namespace XXZ.Step60.Free.Recovery
variable {κ : Type} [Fintype κ] [DecidableEq κ]

def normalSlope (w t a s p q r : ℂ) (A : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (4*t*a*w*q)⁻¹ • ((q*s+2*t*a*r) • 1 - p • A)

theorem normalSlope_value {w t a s p q r L e : ℂ}
    {v : κ → ℂ} {A : Matrix κ κ ℂ} (hw : w ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hL : L = q / p * (s+2*t*a*(r/q-2*w*e))) (he : A *ᵥ v = L • v) :
    normalSlope w t a s p q r A *ᵥ v = e • v := by
  rw [normalSlope,smul_mulVec,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,he,
    smul_smul,←sub_smul,smul_smul]
  congr 1
  rw [hL]
  field_simp
  ring_nf

theorem normalSlope_diff {α : Type} [Fintype α] {c : α → ℂ}
    {w t a s p q r : (α → ℂ) → ℂ} {A : (α → ℂ) → Matrix κ κ ℂ}
    (hw : DifferentiableAt ℂ w c) (ht : DifferentiableAt ℂ t c) (ha : DifferentiableAt ℂ a c)
    (hs : DifferentiableAt ℂ s c) (hp : DifferentiableAt ℂ p c) (hq : DifferentiableAt ℂ q c)
    (hr : DifferentiableAt ℂ r c) (hA : DifferentiableAt ℂ A c)
    (nw : w c ≠ 0) (nt : t c ≠ 0) (na : a c ≠ 0) (nq : q c ≠ 0) :
    DifferentiableAt ℂ (fun y => normalSlope (w y) (t y) (a y) (s y) (p y) (q y) (r y) (A y)) c := by
  have h₁ := (((ht.const_mul 4).mul ha).mul hw).mul hq
  have h₂ := (hq.mul hs).add (((ht.const_mul 2).mul ha).mul hr)
  have hn : 4*t c*a c*w c*q c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nt) na) nw) nq
  exact (h₁.inv hn).smul ((h₂.smul_const _).sub (hp.smul hA))

omit [Fintype κ] in
theorem normalSlope_diagonal {w t a s p q r : ℂ} {A : Matrix κ κ ℂ}
    {i j : κ} (h : i ≠ j) (hA : A i j = 0) : normalSlope w t a s p q r A i j = 0 := by
  simp [normalSlope,h,hA]

end XXZ.Step60.Free.Recovery
end
end
section
-- PhaseThreeFreeRecoverMatrices

/-! Step 60, free point §4. From differentiable matrices for the
normalized slopes, recover differentiable matrices for P,R. We use
the known cardinality of the general fibre of (4), intersecting the
given dense family with the open set of that theorem. The operators
at the centre are diagonal because their inputs are. -/
noncomputable section
open Matrix Polynomial Filter Lagrange
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Recovery
open Step37 Step37.WeightedMap Step61.Auxiliary
open XXZ.Step60.Free.ODE

variable {ι α : Type} [DecidableEq ι] [Fintype α] {b : ℕ} {B : Finset ι}

theorem closure_inter {S : Set (α → ℂ)} {c : α → ℂ} (hs : closure S ∈ 𝓝 c)
    {p : MvPolynomial α ℂ} (hp : p ≠ 0) :
    closure (S ∩ {u | MvPolynomial.eval u p ≠ 0}) ∈ 𝓝 c := by
  let D := {u | MvPolynomial.eval u p ≠ 0}
  have ho : IsOpen D := isOpen_ne_fun (MvPolynomial.continuous_eval p) continuous_const
  have hd : D ∩ closure S ⊆ closure (S ∩ D) := by
    intro u hu
    apply mem_closure_iff_frequently.mpr
    intro h
    exact mem_closure_iff_frequently.mp hu.2
      ((h.and (ho.mem_nhds hu.1)).mono fun _ hx he => hx.1 ⟨he,hx.2⟩)
  obtain ⟨U,hU,hu,hc⟩ := mem_nhds_iff.mp hs
  refine mem_of_superset (hu.mem_nhds hc) ?_
  have he : U ∩ D ⊆ D ∩ closure S := fun _ hx => ⟨hx.2,hU hx.1⟩
  exact ((fc_dense_nonzero hp).open_subset_closure_inter hu).trans
    (closure_minimal (he.trans hd) isClosed_closure)

abbrev Domain (b : ℕ) := Idx b b → ℂ
abbrev Size (b : ℕ) := Fin ((2*b).choose b)
abbrev Matrices (b : ℕ) := Matrix (Size b) (Size b) ℂ

def Acts (B : Finset ι) (x : ι → ℂ) (M : ι → Matrices b) : Prop :=
  Function.Injective x ∧ (∀ j, x j ≠ 0) ∧
    ∀ P R, ODE.Pair (nodal B x) P R →
      ∃ v : Size b → ℂ, v ≠ 0 ∧ ∀ j ∈ B, M j *ᵥ v = slopeValue (nodal B x) P R (x j) • v

theorem realization (hb : B.card = 2*b) (C : Domain b)
    (x : Domain b → ι → ℂ) (M : Domain b → ι → Matrices b)
    (hd : ∀ᶠ u in 𝓝 C, (∀ j, DifferentiableAt ℂ (fun c => x c j) u) ∧
      ∀ j ∈ B, DifferentiableAt ℂ (fun c => M c j) u)
    (hc : ∀ j ∈ B, ∀ i k, i ≠ k → M C j i k = 0)
    (hs : closure {u | low b (nodal B (x u)) = u ∧ Acts B (x u) (M u)} ∈ 𝓝 C) :
    RealizedAt (@center b b) ((2*b).choose b) C := by
  obtain ⟨E,hE⟩ := uniform hb
  let T (u : Domain b) := observations B (x u) (M u)
  let A (u : Domain b) (j : Idx b b) := (E j).matrix (T u)
  refine ⟨A,?_,?_,?_⟩
  · filter_upwards [hd] with u hu j
    exact (E j).matrix_diff T u (observations_diff B hu.1 hu.2)
  · exact fun j => expression_normal (E j) (observations_diagonal (x C) hc)
  have hm : General (@center b b) ((2*b).choose b) := by
    rw [two_mul]
    exact (center_general (p := b) le_rfl).2
  obtain ⟨p,hp,hp'⟩ := hm
  refine mem_of_superset (closure_inter hs hp) (closure_mono ?_)
  rintro u ⟨⟨hx,hi,hn,hsol⟩,hu⟩
  obtain ⟨e⟩ := (hp' u hu).1
  let z (i : Size b) := (e i).val
  have hz (i) : evaluate (@center b b) (z i) = u := funext (e i).property
  have hf (i) := of_center hb ((hz i).trans hx.symm)
  choose v hv he using fun i => hsol _ _ (hf i)
  refine ⟨v,z,hv,fun _ _ h => e.injective (Subtype.ext h),hz,?_⟩
  intro i j
  have h := expression_values (E j) (observation_values _ (hf i) hi hn (M u) _ (he i))
  rw [hE _ _ _ (hf i),coord_eq] at h
  exact h

end XXZ.Step60.Free.Recovery
end
end
