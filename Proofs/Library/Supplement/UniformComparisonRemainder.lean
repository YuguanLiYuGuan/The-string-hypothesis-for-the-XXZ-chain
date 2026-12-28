import AFRUFamily
/-! Use the scalar recursion of FuseVIIScalar at every spectral point.
This is the determinant identity in StringsIX.OpRatBasis, here for any
nonvanishing lower coefficients, applied to both trigonometric regimes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 450000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Finset
open Q.Generic.ABA
open Step61.Site.Fusion

variable {T : Type} [TopologicalSpace T] {a g : T → ℝ} {V : T → ℂ}


theorem det_step {d a h τ : ℕ → ℂ} (hn : ∀ j, d j ≠ 0)
    (hb : ∀ j, d j * h (j+1) = a j * h j) (n : ℕ) :
    value h τ a d 0 (n+1) * value h τ a d 1 (n+1) -
      value h τ a d 0 (n+2) * value h τ a d 1 n = h 0 * h (n+1) := by
  induction n with
  | zero => simp [value_one,value_zero]
  | succ n ih =>
    apply mul_left_cancel₀ (hn (n+1))
    rw [value_step (i:=1) n,value_step (i:=0) (n+1),Nat.one_add,zero_add,
      mul_sub,mul_left_comm _ _ (_ / _),mul_div_cancel₀ _ (hn _),
      ← mul_assoc _ (_ / _) _,mul_div_cancel₀ _ (hn _)]
    linear_combination a (n+1) * ih - h 0 * hb (n+1)

theorem plane_remainder {L M : ℕ} {v : ℂ} {x : State L} {τ : ℂ → ℂ}
    (e : Ends) (hv : v.re ≠ 0) (hx : e.Eigen L x τ) :
    op ((e.data M (M+2) (M+2) v).normalizedProduct L) x =
      (e.P L (M+2) τ v - 1) • x := by
  have hn := mul_ne_zero (e.edge_ne hv L 0) (e.edge_ne hv L (M+2))
  have he : e.spec L τ v 0 (M+2) * e.spec L τ v 1 (M+2) -
      e.edge L v 0 * e.edge L v (M+2) = e.spec L τ v 1 (M+1) * e.spec L τ v 0 (M+3) := by
    unfold Ends.spec
    linear_combination det_step (τ:=τ ∘ e.u v) (e.lower_ne hv L) (e.balance hv L) (M+1)
  have h₁ := e.fused_eigen hv hx 1 M (e.initial hv L 1) (fun j _ => e.full_step hv L 1 j)
  have h₀ := e.fused_eigen hv hx 0 (M+2) (e.initial hv L 0) (fun j _ => e.full_step hv L 0 j)
  rw [Ends.fused,e.u_succ,e.u_zero] at h₁
  rw [Ends.fused,e.u_zero] at h₀
  rw [Ends.P,div_sub_one hn,he]
  exact Data.eigen (e.product M (M+2) (M+1) L v) h₁ h₀


theorem sine_remainder {L M : ℕ} {v : ℂ} {x : State L} {τ : ℂ → ℂ}
    (e : SineEnds) (hv : Real.sin (2*v.im) ≠ 0) (hx : e.Eigen L x τ) :
    op ((e.data M (M+2) (M+2) v).normalizedProduct L) x =
      (e.P L (M+2) τ v - 1) • x := by
  have hn := mul_ne_zero (e.edge_ne hv L 0) (e.edge_ne hv L (M+2))
  have he : e.spec L τ v 0 (M+2) * e.spec L τ v 1 (M+2) -
      e.edge L v 0 * e.edge L v (M+2) = e.spec L τ v 1 (M+1) * e.spec L τ v 0 (M+3) := by
    unfold SineEnds.spec
    linear_combination det_step (τ:=τ ∘ e.u v) (e.lower_ne hv L) (e.balance hv L) (M+1)
  have h₁ := e.fused_eigen hv hx 1 M (e.initial hv L 1) (fun j _ => e.full_step hv L 1 j)
  have h₀ := e.fused_eigen hv hx 0 (M+2) (e.initial hv L 0) (fun j _ => e.full_step hv L 0 j)
  rw [SineEnds.fused,e.u_succ,e.u_zero] at h₁
  rw [SineEnds.fused,e.u_zero] at h₀
  rw [SineEnds.P,div_sub_one hn,he]
  exact Data.eigen (e.product M (M+2) (M+1) L v) h₁ h₀


theorem decomp_data {I : Type} {M L : ℕ} {d : Data M (M+2)} {Δ R ε W A B γ : ℝ}
    {x : I → State L} {f : I → ℂ}
    (he : op (d.normalizedProduct L) =
      ∑ t, (d.weight t • op (d.left L t)) * op (d.right L t))
    (hg : d.g = Spin.scalar (M+1) d.η d.v)
    (hw : ∀ t, ‖d.weight t‖ ≤ W)
    (hl : ∀ i j, ‖Product.entry M d.η d.v (Fin.revPerm (n:=L)) i j‖ ≤ A)
    (hr : ∀ i j t, Product.freeNorm (boxRoot Δ R ε t)
        (Product.entry M d.η d.v (1 : Equiv.Perm (Fin L)) i j) ≤ B * Real.exp (-γ*L))
    (hf : ∀ i, op (d.normalizedProduct L) (x i) = f i • x i) :
    Decomp (Terms M (M+2)) Δ R ε W A B γ x f := by
  refine ⟨d.weight,fun s => op (d.left L s),d.right L,hw,?_,?_,?_⟩
  · rintro ⟨i,j,k,l,q,p⟩
    simp only [norm_op,Inversion.Reorder.Data.left]
    rw [Data.pair_quotient hg]
    exact hl _ _
  · rintro ⟨i,j,k,l,q,p⟩ t
    simp only [Inversion.Reorder.Data.right]
    rw [Data.pair_quotient hg]
    exact hr _ _ t
  rw [← he]
  exact hf

#print axioms det_step
#print axioms plane_remainder
#print axioms sine_remainder
#print axioms decomp_data
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
