import StringsIX.CoreLimit
import StringsIX.AxisAction

/-! From the fused recurrence in the joint basis to the actual diagonal
of N. Evaluating the left factor on all columns lets us avoid differentiating
the joint frame. There is no division by either fused eigenvalue. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Filter Matrix Finset Product Selection Bond
open scoped Topology
set_option maxHeartbeats 1600000
variable (c : Model)

variable {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}

theorem fixed_fused (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (v : ℂ) (i : c.Site) (j n : ℕ) :
    c.fused (0,v) j n *ᵥ (V i).ofLp = c.spec c.t (f i) v j n • (V i).ofLp := by
  have h (k) : c.T (c.atW c.t v) k *ᵥ (V i).ofLp =
      (f i ∘ (c.ends c.t).u (c.x v)) k • (V i).ofLp := by
    rw [c.T_at]; exact (hf i).1 _
  have he := c.action h j n
  rw [c.spec_value] at he
  simpa only [atW,arc_zero] using he

theorem left_factor {A : c.Mat} {y : c.Site → ℂ}
    (h : ∀ i, A *ᵥ (V i).ofLp = y i • (V i).ofLp)
    (i : c.Site) (T : c.Mat) :
    c.element V i (A*T) = y i * c.element V i T := by
  have he (v : c.Site → ℂ) (hv : v ∈ Submodule.span ℂ (Set.range (fun j => (V j).ofLp))) :
      star (V i).ofLp ⬝ᵥ (A *ᵥ v) = y i * (star (V i).ofLp ⬝ᵥ v) := by
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j,rfl⟩ := hw
      have ho := (orthonormal_iff_ite.mp V.orthonormal) i j
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at ho
      rw [h,dotProduct_smul,smul_eq_mul,ho]
      by_cases hij : i=j <;> simp [hij]
    | zero => simp
    | add x y _ _ hx hy => rw [mulVec_add,dotProduct_add,hx,hy,dotProduct_add,mul_add]
    | smul a x _ hx =>
      rw [mulVec_smul,dotProduct_smul,dotProduct_smul,hx,smul_eq_mul,smul_eq_mul,mul_left_comm]
  change star (V i).ofLp ⬝ᵥ ((A*T) *ᵥ (V i).ofLp) = _
  rw [←mulVec_mulVec]
  exact he _ (by rw [c.basis_span]; exact Submodule.mem_top)

theorem right_factor {A : c.Mat} {y : ℂ} (i : c.Site)
    (h : A *ᵥ (V i).ofLp = y • (V i).ofLp) (T : c.Mat) :
    c.element V i (T*A) = y * c.element V i T := by
  change star (V i).ofLp ⬝ᵥ ((T*A) *ᵥ (V i).ofLp) = _
  rw [←mulVec_mulVec,h,mulVec_smul,dotProduct_smul]
  rfl

theorem fixed_diff (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site)
    (j n : ℕ) : c.element V i (derivM (fun z => c.fused (0,z) j n)) =
      deriv (fun z => c.spec c.t (f i) z j n) 0 := by
  have h (p q) : DifferentiableAt ℂ (fun z => c.fused (0,z) j n p q) 0 :=
    (c.a_fused j n p q).differentiableAt.comp (0:ℂ)
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have he : (fun z => c.spec c.t (f i) z j n) =
      (fun z => star (V i).ofLp ⬝ᵥ (c.fused (0,z) j n *ᵥ (V i).ofLp)) :=
    funext (fun z => (c.element_eigen V i (c.fixed_fused hf z i j n)).symm)
  have hd := HasDerivAt.fun_sum (u:=univ) fun p _ =>
    (HasDerivAt.fun_sum (u:=univ) fun q _ =>
      (h p q).hasDerivAt.mul_const ((V i).ofLp q)).const_mul ((star (V i).ofLp) p)
  rw [he]
  exact hd.deriv.symm

#print axioms fixed_fused
#print axioms left_factor
#print axioms right_factor
#print axioms fixed_diff
end XXZ.StringsIX.Resonance.Model
end
