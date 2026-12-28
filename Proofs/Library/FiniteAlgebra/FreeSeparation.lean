import XXZ.PhaseThreeFreeSpecializes
import XXZ.FcHomogeneous
section
-- PhaseThreeFreeRealized

/-! Step 60, free point §4. Adapt FcNormal.fc_common_left and
FcHomogeneous.fullRank_of_dense_realization to the low coefficients
of (4). Normality is only needed at the centre. The dense family
gives a local matrix identity via fc_identity_closure, which can be
differentiated in all output coefficient directions. Then
fc_specialize supplies as many distinct joint values as the degree.
By free_exhausts all solutions at the centre are among these values,
so each one is a point of local injectivity. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37.WeightedMap

variable {κ ι : Type} [Fintype ι] [DecidableEq ι]

theorem expression_exists (P : MvPolynomial κ ℂ) :
    ∃ q : FcExpr κ, ∀ x, MvPolynomial.eval x P = q.eval x := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨.const a,fun _ => MvPolynomial.eval_C a⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨.add u v,fun x => by rw [map_add,hu,hv,FcExpr.eval]⟩
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    exact ⟨.mul u (.var i),fun x => by rw [map_mul,hu,MvPolynomial.eval_X,FcExpr.eval,FcExpr.eval]⟩

open scoped ComplexOrder in
theorem common_left_of_normal (B : κ → Matrix ι ι ℂ) (hB : ∀ j, IsStarNormal (B j))
    (r : ι → ℂ) (b : κ → ℂ) (hr : r ≠ 0) (he : ∀ j, B j *ᵥ r = b j • r) :
    ∃ l : ι → ℂ, l ⬝ᵥ r = 1 ∧ ∀ j, l ᵥ* B j = b j • l := by
  have hnorm : star r ⬝ᵥ r ≠ 0 := mt dotProduct_star_self_eq_zero.mp hr
  refine ⟨(star r ⬝ᵥ r)⁻¹ • star r, ?_, fun j => ?_⟩
  · rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hnorm]
  let A := B j - b j • (1 : Matrix ι ι ℂ)
  have hnormal : IsStarNormal (B j) := hB j
  have ha : IsStarNormal A := by
    apply Commute.isStarNormal_sub
    rw [star_smul,star_one]
    exact (Commute.one_right _).smul_right _
  have ha0 : A *ᵥ r = 0 := by
    unfold A
    rw [sub_mulVec, smul_mulVec, one_mulVec, he, sub_self]
  have hz : Aᴴ *ᵥ r = 0 := by
    rw [← Matrix.self_mul_conjTranspose_mulVec_eq_zero,
      (show A * Aᴴ = Aᴴ * A from ha.star_comm_self.eq.symm),
      ← Matrix.mulVec_mulVec, ha0, Matrix.mulVec_zero]
  have hz' := congrArg star hz
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, star_zero] at hz'
  unfold A at hz'
  rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, sub_eq_zero] at hz'
  rw [Matrix.smul_vecMul, hz', smul_comm]

variable [Fintype κ] {m : ℕ} {f : κ → MvPolynomial κ ℂ}

def evaluate (f : κ → MvPolynomial κ ℂ) (b : κ → ℂ) (i : κ) := MvPolynomial.eval b (f i)

/-- Matrix realization over independent output coordinates. The
spectral requirement is imposed on a dense subset of a neighbourhood;
the matrices need not be normal off the centre. -/
def RealizedAt (f : κ → MvPolynomial κ ℂ) (m : ℕ) (C : κ → ℂ) : Prop :=
  ∃ B : (κ → ℂ) → κ → Matrix (Fin m) (Fin m) ℂ,
    (∀ᶠ y in 𝓝 C, ∀ j, DifferentiableAt ℂ (fun a => B a j) y) ∧
    (∀ j, IsStarNormal (B C j)) ∧ closure (fcRegular (evaluate f) B) ∈ 𝓝 C

theorem RealizedAt.locally_injective [Module.Finite (ring f) (MvPolynomial κ ℂ)]
    [Module.Free (ring f) (MvPolynomial κ ℂ)] {C : κ → ℂ}
    (h : RealizedAt f m C) (hm : General f m) {b : κ → ℂ} (he : evaluate f b = C) :
    ∃ U ∈ 𝓝 b, Set.InjOn (evaluate f) U := by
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
  have hez (i) : evaluate f (z i) = C := by
    obtain ⟨l,hu,hl⟩ := common_left_of_normal (B C) hA (r i) (z i) (hr i) (hjoint i)
    exact fc_value_eq _ _ P C (z i) l (r i) hF hid.self_of_nhds hu hl (hjoint i)
  obtain ⟨i,hi⟩ := free_exhausts f hm C z hz (fun i => congrFun (hez i)) b (congrFun he)
  rw [← hi]
  exact hinj (r i) (z i) (hr i) (hjoint i)

end XXZ.Step37.WeightedMap
end
end
section
-- PhaseThreeFreeSeparation

/-! Step 60, free point §4. Distinct branches over general sites
remain distinct at the homogeneous centre. The right inverse is
obtained by differentiating with respect to the independent low
coefficients of f; these are the coordinates of the matrix family
in RealizedAt. No simplicity or injectivity hypothesis is imposed
on a homogeneous fibre. -/
noncomputable section
open Filter Polynomial
open scoped Topology
namespace XXZ.Step60.Free
open Step33 Step34 Step37 Step37.WeightedMap Step61.Auxiliary

namespace ODE

def low (b : ℕ) (f : ℂ[X]) (i : Idx b b) := f.coeff (eqIndex i)

def MatrixFamily (b : ℕ) (f : ℂ[X]) :=
  RealizedAt (@center b b) ((2*b).choose b) (low b f)

theorem MatrixFamily.local_inj {b : ℕ} {f P R : ℂ[X]} (h : MatrixFamily b f)
    (hd : f.degree = ↑(2*b)) (hp : Pair f P R) :
    ∃ U ∈ 𝓝 (coord b P R), Set.InjOn (evaluate (@center b b)) U := by
  obtain ⟨hfin,hfree⟩ := center_free (p := b) le_rfl
  have hm : General (@center b b) ((2*b).choose b) := by
    rw [two_mul]
    exact (center_general (p := b) le_rfl).2
  exact RealizedAt.locally_injective h hm (funext (hp.eval_coord hd))

theorem coord_limit {p r : ℕ → ℂ[X]} {P R : ℂ[X]} (b : ℕ) (hp : CoeffLimit p P)
    (hr : CoeffLimit r R) :
    Tendsto (fun k => coord b (p k) (r k)) atTop (𝓝 (coord b P R)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  cases j with
  | inl i => exact hp i.val
  | inr i => exact hr i.val

theorem MatrixFamily.eventually_same {b : ℕ} {f P R : ℂ[X]}
    {g p r q s : ℕ → ℂ[X]} (h : MatrixFamily b f)
    (hd : f.degree = ↑(2*b)) (hp : Pair f P R)
    (hg : ∀ᶠ k in atTop, (g k).degree = ↑(2*b))
    (h₁ : ∀ᶠ k in atTop, Pair (g k) (p k) (r k))
    (h₂ : ∀ᶠ k in atTop, Pair (g k) (q k) (s k))
    (p₁ : CoeffLimit p P) (r₁ : CoeffLimit r R)
    (q₂ : CoeffLimit q P) (s₂ : CoeffLimit s R) :
    ∀ᶠ k in atTop, p k = q k ∧ r k = s k := by
  obtain ⟨U,hU,hi⟩ := h.local_inj hd hp
  filter_upwards [hg,h₁,h₂,(coord_limit b p₁ r₁).eventually (eventually_mem_set.mpr hU),
    (coord_limit b q₂ s₂).eventually (eventually_mem_set.mpr hU)] with k hk h₁' h₂' hp' hq'
  refine h₁'.coord_inj h₂' hk (hi hp' hq' (funext fun j => ?_))
  exact (h₁'.eval_coord hk j).trans (h₂'.eval_coord hk j).symm

end ODE

variable {n : ℕ} {p : Pairing n}

namespace FreeFrame

variable (F : FreeFrame p)

def matrixFamilies : Prop :=
  ∀ i, ODE.MatrixFamily (doubles p (F.σ i)).card (F.nodePoly i)

namespace Specializes
variable {F} (H : F.Specializes)

def generalDistinct : Prop := ∀ i k, F.singleSet i = F.singleSet k →
  ∀ᶠ m in atTop, H.q i m = H.q k m → H.r i m = H.r k m → i = k

theorem distinct (hm : F.matrixFamilies) (hd : H.generalDistinct) (i k : Word n)
    (hs : F.singleSet i = F.singleSet k) (hu : H.U i = H.U k) (hv : H.V i = H.V k) : i = k := by
  have hf : F.freeSet i = F.freeSet k := (group_data p (w := F.σ i) (w' := F.σ k) hs).1
  have hg : ∀ᶠ m in atTop, (Lagrange.nodal (F.freeSet i) (movedSq p H.y m)).degree =
      ↑(2*(doubles p (F.σ i)).card) :=
    Eventually.of_forall fun m => by rw [Lagrange.degree_nodal,freeSet,card_freePairs]
  have hk := H.pair k
  rw [←hf] at hk
  have qk := H.qlim k
  have rk := H.rlim k
  rw [←hu] at qk
  rw [←hv] at rk
  have he := (hm i).eventually_same (F.nodePoly_degree i) (H.homogeneous i)
    hg (H.pair i) hk (H.qlim i) (H.rlim i) qk rk
  obtain ⟨m,hm',hq,hr⟩ := ((hd i k hs).and he).exists
  exact hm' hq hr

theorem tests (hm : F.matrixFamilies) (hd : H.generalDistinct) : TestsAt n :=
  F.tests (H.resolved (H.distinct hm hd)).regular

end Specializes
end FreeFrame

def SpecializationAt (n : ℕ) := ∃ (p : Pairing n) (F : FreeFrame p) (H : F.Specializes),
  F.matrixFamilies ∧ H.generalDistinct

theorem specialization_testProducts (h : ∀ᶠ n in atTop, SpecializationAt n) : TestProducts := by
  apply testProducts_of_eventually
  filter_upwards [h] with n hn
  obtain ⟨p,F,H,hm,hd⟩ := hn
  exact H.tests hm hd

end XXZ.Step60.Free
end
end
