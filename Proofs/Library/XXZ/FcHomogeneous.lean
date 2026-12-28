import XXZ.FcNormal
import XXZ.FcSpecialize

/-! Homogeneous specialization in §6.2 of the finite-chain review.
The generic-site realization and analytic descent are inputs. The
operator identities, rank at the homogeneous site and generic rank
are conclusions. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37
open Step33

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- The point y denotes the low coefficients of the monic site polynomial.
The tuple w i records the low coefficients of Q and T for the i-th solution. -/
def fcRegular (F : (κ → ℂ) → κ → ℂ)
    (B : (κ → ℂ) → κ → Matrix ι ι ℂ) : Set (κ → ℂ) :=
  {y | ∃ (v : ι → ι → ℂ) (w : ι → κ → ℂ), (∀ i, v i ≠ 0) ∧ Function.Injective w ∧
    (∀ i, F (w i) = y) ∧ ∀ i j, B y j *ᵥ v i = w i j • v i}

omit [Fintype κ] in
theorem fc_joint_basis (A : κ → Matrix ι ι ℂ)
    (v : ι → ι → ℂ) (b : ι → κ → ℂ)
    (hv : ∀ i, v i ≠ 0) (hb : Function.Injective b)
    (he : ∀ i j, A j *ᵥ v i = b i j • v i) :
    Submodule.span ℂ (Set.range v) = ⊤ := by
  have hi : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    obtain ⟨p,hp⟩ := fc_interpolate ⊤ A (fun _ => trivial) v b hb he i
    have h := congrArg (fun a => p.val *ᵥ a) hc
    simp only [mulVec_sum, mulVec_smul, mulVec_zero, hp] at h
    simpa [smul_ite, smul_eq_zero, hv i] using h
  exact hi.span_eq_top_of_card_eq_finrank' (by simp)

omit [Fintype κ] in
theorem fc_identity_regular
    (F : (κ → ℂ) → κ → ℂ) (P : κ → FcExpr κ)
    (hF : ∀ b j, F b j = (P j).eval b)
    (B : (κ → ℂ) → κ → Matrix ι ι ℂ)
    {y : κ → ℂ} (hy : y ∈ fcRegular F B) (j : κ) :
    (P j).matrix (B y) = y j • (1 : Matrix ι ι ℂ) := by
  obtain ⟨v,w,hv,hw,hc,he⟩ := hy
  have hall (r : ι → ℂ) : (P j).matrix (B y) *ᵥ r = y j • r := by
    have hr : r ∈ Submodule.span ℂ (Set.range v) := by
      rw [fc_joint_basis (B y) v w hv hw he]; trivial
    induction hr using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨i,rfl⟩ := hm
      have h := ((P j).eigen (l := 0) (by intro; simp) (he i)).2
      rwa [← hF, hc] at h
    | zero => simp
    | add _ _ _ _ h k => rw [mulVec_add,h,k,smul_add]
    | smul _ _ _ h => rw [mulVec_smul, h, smul_comm]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [hall, smul_mulVec, one_mulVec]

omit [Fintype κ] in
theorem FcExpr.continuous_at (p : FcExpr κ)
    {B : (κ → ℂ) → κ → Matrix ι ι ℂ} {y : κ → ℂ}
    (hB : ∀ j, ContinuousAt (fun a => B a j) y) :
    ContinuousAt (fun a => p.matrix (B a)) y := by
  induction p with
  | const _ => exact continuousAt_const
  | var j => exact hB j
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

/-- Extend from a dense family before differentiation. No hypothesis of
simplicity or of a basis of eigenvectors is made at the limiting point. -/
theorem fc_identity_closure
    (F : (κ → ℂ) → κ → ℂ) (P : κ → FcExpr κ)
    (hF : ∀ b j, F b j = (P j).eval b)
    (B : (κ → ℂ) → κ → Matrix ι ι ℂ)
    {y : κ → ℂ} (hy : y ∈ closure (fcRegular F B))
    (hB : ∀ j, ContinuousAt (fun a => B a j) y) (j : κ) :
    (P j).matrix (B y) = y j • (1 : Matrix ι ι ℂ) := by
  obtain ⟨c,hc,ht⟩ := mem_closure_iff_seq_limit.mp hy
  have he : Tendsto (fun m => c m j • (1 : Matrix ι ι ℂ)) atTop
      (𝓝 (y j • (1 : Matrix ι ι ℂ))) :=
    (tendsto_pi_nhds.mp ht j).smul tendsto_const_nhds
  exact tendsto_nhds_unique (((P j).continuous_at hB).tendsto.comp ht)
    (he.congr' (Eventually.of_forall fun m => (fc_identity_regular F P hF B (hc m) j).symm))

/-- A locally differentiable realization on the site-coefficient space.
Each independent coefficient can vary. The homogeneous point C is not
required to be a regular fibre of the polynomial map. -/
theorem fullRank_of_dense_realization
    (n : ℕ) (x : ℝ) (F : (κ → ℂ) → κ → ℂ) (P : κ → FcExpr κ)
    (hF : ∀ b j, F b j = (P j).eval b)
    (B : (κ → ℂ) → κ → Matrix (Word n) (Word n) ℂ) (C : κ → ℂ)
    (hB : ∀ᶠ y in 𝓝 C, ∀ j, DifferentiableAt ℂ (fun a => B a j) y)
    (hA : ∀ j, B C j ∈ fcAlgebra n x)
    (hreg : closure (fcRegular F B) ∈ 𝓝 C) : FullRank n := by
  have hd := hB.self_of_nhds
  have hid : ∀ᶠ y in 𝓝 C, ∀ j, (P j).matrix (B y) = y j • (1 : Matrix (Word n) (Word n) ℂ) := by
    filter_upwards [hreg,hB] with y hy hy'
    exact fc_identity_closure F P hF B hy (fun j => (hy' j).continuousAt)
  have hinj : ∀ (r : Word n → ℂ) (b : κ → ℂ), r ≠ 0 →
      (∀ j, B C j *ᵥ r = b j • r) → ∃ U ∈ 𝓝 b, Set.InjOn F U := by
    intro r b hr he
    obtain ⟨l,hu,hl⟩ := fc_common_left n x (B C) hA r b hr he
    exact fc_local_inj F B P C b l r hF hd hid hu hl he
  obtain ⟨c,hc,ht⟩ := mem_closure_iff_seq_limit.mp (mem_of_mem_nhds hreg)
  choose v w hv hw hf he using (show ∀ m, ∃ (v : Word n → Word n → ℂ) (w : Word n → κ → ℂ),
      (∀ i, v i ≠ 0) ∧ Function.Injective w ∧ (∀ i, F (w i) = c m) ∧
      ∀ i j, B (c m) j *ᵥ v i = w i j • v i from hc)
  let v' := fun m i => ‖v m i‖⁻¹ • v m i
  have hv' (m i) : ‖v' m i‖ = 1 := by
    unfold v'
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv m i))]
  have he' (m i j) : B (c m) j *ᵥ v' m i = w m i j • v' m i := by
    unfold v'
    rw [mulVec_smul, he, smul_comm]
  obtain ⟨r,b,hr,hb,hjoint⟩ := fc_specialize F B C c v' w (fun j => (hd j).continuousAt)
    ht hv' he' hw hf hinj
  exact fullRank_of_joint_values n x (B C) hA r b hr hb hjoint

end XXZ.Step37
