import Bridge.AxisSplitSmall
import StringsIX.OppIXGeneralElement
import StringsIX.OppIXGeneralSplit
import StringsIX.SplitIXDerLaw
import StringsIX.SplitIXDerLocalMean
import StringsIX.LocalUniform
import StringsIX.OppTiny

/-!
The estimate before (3.14), 04_inversion.tex:320-330, from the representation of the displaced product of two eigenvalues by a
double row.

Let A₀, A₁ be the eigenvalues of two commuting operators, D a scalar function and p = A₀A₁/D.  If the operator with the
eigenvalues A₁(ζ+y)A₀(ζ-y)/D(ζ) is the double row `ringR` with the displacement 2cy, then (A₀A₁' - A₀'A₁)/(2sD), s = L for
periodic and s = 2L for open chains, is c times the diagonal element of the derivative of the double row per s
(`difference_action`).

* `split_of_ring`: hence E|(A₀A₁' - A₀'A₁)/(2sD) - p d| → 0 uniformly on compact sets of ζ, with the holomorphic function
  d = c · `centreR`, for the canonical Gibbs law of every orthonormal eigenbasis of the Hamiltonian, if p → 1 in mean and the
  passes, the derivative of one local matrix and the coefficients of the double row are bounded locally uniformly in ζ.

The statement holds for any local matrices with the properties `Bulk`.  Convergence at one point follows from `ring_tiny`; the
bounds and the Schwarz lemma give local uniformity in ζ, and boundedness gives convergence in mean.
-/

set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Gibbs Gibbs.Centered Gibbs.Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp.General (mult scale scale_cast rn_ne element element_eigen)

/-! ### One vector -/

theorem derivM_action {n : ℕ} {S : ℂ → Physical n} {ψ : Bits n → ℂ} {g : ℂ → ℂ} {k : ℂ}
    (hS : ∀ x y, DifferentiableAt ℂ (fun s => S s x y) 0) (hg : DifferentiableAt ℂ g 0)
    (h : ∀ᶠ y in 𝓝 (0:ℂ), S (k*y) *ᵥ ψ = g y • ψ) : k • (derivM S *ᵥ ψ) = deriv g 0 • ψ := by
  funext x
  have h1 : (fun y => (S (k*y) *ᵥ ψ) x) =ᶠ[𝓝 0] fun y => g y * ψ x := h.mono fun y hy => congrFun hy x
  have h2 : HasDerivAt (fun y => (S (k*y) *ᵥ ψ) x) (∑ w, derivM S x w * k * ψ w) 0 := by
    refine HasDerivAt.fun_sum fun w _ => HasDerivAt.mul_const ?_ _
    have h3 : HasDerivAt (fun y : ℂ => k*y) k 0 := by simpa only [mul_one] using (hasDerivAt_id' (0:ℂ)).const_mul k
    have h4 : HasDerivAt (fun s => S s x w) (derivM S x w) (k*0) := by rw [mul_zero]; exact (hS x w).hasDerivAt
    exact h4.comp 0 h3
  have h5 := h2.unique ((hg.hasDerivAt.mul_const (ψ x)).congr_of_eventuallyEq h1)
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← h5]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact sum_congr rfl fun w _ => by ring

theorem product_deriv {A B : ℂ → ℂ} {ζ : ℂ} (ha : DifferentiableAt ℂ A ζ) (hb : DifferentiableAt ℂ B ζ) (D : ℂ) :
    HasDerivAt (fun y => B (ζ+y) * A (ζ-y) / D) ((A ζ * deriv B ζ - deriv A ζ * B ζ) / D) 0 := by
  have h1 : HasDerivAt (fun y : ℂ => ζ+y) 1 0 := (hasDerivAt_id' (0:ℂ)).const_add ζ
  have h2 : HasDerivAt (fun y : ℂ => ζ-y) (-1) 0 := (hasDerivAt_id' (0:ℂ)).const_sub ζ
  have hB := hb.hasDerivAt.comp_of_eq (0:ℂ) h1 (add_zero ζ).symm
  have hA := ha.hasDerivAt.comp_of_eq (0:ℂ) h2 (sub_zero ζ).symm
  have h := (hB.fun_mul hA).div_const D
  simp only [Function.comp_apply,add_zero,sub_zero,mul_one] at h
  convert h using 1
  ring

/-- **The expression of (3.14) in terms of the double row**: if S(2cy) has the eigenvalue B(ζ+y)A(ζ-y)/D on the vector ψ, then
S(0) has the eigenvalue A(ζ)B(ζ)/D and the derivative of S at 0 the eigenvalue λ with cλ = (AB' - A'B)/(2D). -/
theorem difference_action {n : ℕ} {S : ℂ → Physical n} {ψ : Bits n → ℂ} {A B D : ℂ → ℂ} {ζ c : ℂ} (hc : c ≠ 0)
    (hS : ∀ x y, DifferentiableAt ℂ (fun s => S s x y) 0) (ha : DifferentiableAt ℂ A ζ) (hb : DifferentiableAt ℂ B ζ)
    (h : ∀ᶠ y in 𝓝 (0:ℂ), S (2*c*y) *ᵥ ψ = (B (ζ+y) * A (ζ-y) / D ζ) • ψ) :
    S 0 *ᵥ ψ = (A ζ * B ζ / D ζ) • ψ ∧
      ∃ v : ℂ, derivM S *ᵥ ψ = v • ψ ∧ ∀ s : ℝ, SplitIX.difference s A B D ζ = c * v / s := by
  have h2 : (2*c:ℂ) ≠ 0 := mul_ne_zero two_ne_zero hc
  constructor
  · have h0 := h.self_of_nhds
    rwa [mul_zero,add_zero,sub_zero,mul_comm (B ζ)] at h0
  · have hd := product_deriv ha hb (D ζ)
    refine ⟨(2*c)⁻¹ * ((A ζ * deriv B ζ - deriv A ζ * B ζ) / D ζ),?_,fun s => ?_⟩
    · have h3 := derivM_action hS hd.differentiableAt h
      rw [hd.deriv] at h3
      rw [mul_smul,← h3,smul_smul,inv_mul_cancel₀ h2,one_smul]
    · unfold SplitIX.difference
      rw [mul_inv]
      field_simp

/-! ### Convergence -/

section Generic
open Q.Generic
variable {ι T : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype T]
  {H : ℂ → Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ} {a : ℂ → T → ℂ → ℂ} {b z Δ ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))] {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}
  {U : Set ℂ} {A₀ A₁ P : Sigma (fun L => Sector L (m L)) → ℂ → ℂ} {D : ℕ → ℂ → ℂ} {c : ℂ}

/-- Any model with the data of `Model.tiny`; only its projections on the sectors enter. -/
private def anyModel : StringsIX.Resonance.Model where
  per := false; L := 0; N := 0; p := 1; s := 2; t := Real.pi/2; b := 0; d := 0; w := 1
  hs := by decide
  hp := by norm_num; ring
  hn := by rw [mul_comm,Complex.sinh_mul_I,←Complex.ofReal_sin,Real.sin_pi_div_two]; simp
  hw := by simp

theorem one_le_mult (per : Bool) : 1 ≤ ‖mult per‖ := by cases per <;> norm_num [mult]

/-- **(3.14) for a double row**: the mean of |(A₀A₁' - A₀'A₁)/(2sD) - p d| tends to zero uniformly on the compact subsets of U,
s = L or 2L, where d = c · `centreR` is holomorphic in U.  The eigenbases V_L of the Hamiltonian are arbitrary. -/
theorem split_of_ring (per : Bool) (l r : T → ι × ι) (hU : IsOpen U) (hc : c ≠ 0)
    (hf : ∀ n, SplitIX.Factors U (A₀ n) (A₁ n) (D n.1) (P n))
    (hring : ∀ ζ ∈ U, ∀ L i, ∀ᶠ y in 𝓝 (0:ℂ), ringR per (H ζ) (a ζ) l r L (2*c*y) *ᵥ (liftVector (spinBasis (V L) i)).ofLp =
      (A₁ ⟨L,i⟩ (ζ+y) * A₀ ⟨L,i⟩ (ζ-y) / D L ζ) • (liftVector (spinBasis (V L) i)).ofLp)
    (hB : ∀ ζ ∈ U, ∃ B K δ : ℝ, Bulk (H ζ) e f b z Δ B K δ)
    (ha : ∀ ζ ∈ U, ∀ t, DifferentiableAt ℂ (a ζ t) 0)
    (hN : ∀ ζ₀ ∈ U, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ζ in 𝓝 ζ₀, (∀ n i j, ‖passR (H ζ) n false 0 i j‖ ≤ C) ∧
      (∑ i, ∑ j, ‖derC (H ζ) 0 1 false i j‖ ≤ C) ∧ ∀ t, ‖a ζ t 0‖ + ‖deriv (a ζ t) 0‖ ≤ C)
    (hP : SplitIX.InMean (Boundary.thermal b E) U fun n ζ => P n ζ - 1)
    (hν : 0 < ν) (hν' : ν < 1) (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i, reduced Δ gL gR (φ L) periodic L *ᵥ (liftVector (spinBasis (V L) i)).ofLp =
        (E L i:ℂ) • (liftVector (spinBasis (V L) i)).ofLp) :
    DifferentiableOn ℂ (fun ζ => c * centreR (H ζ) e f b z Δ) U ∧
    SplitIX.InMean (Boundary.thermal b E) U fun n ζ =>
      SplitIX.difference (scale per n.1) (A₀ n) (A₁ n) (D n.1) ζ - P n ζ * (c * centreR (H ζ) e f b z Δ) := by
  have key : ∀ ζ ∈ U, ∀ L i,
      ringR per (H ζ) (a ζ) l r L 0 *ᵥ (liftVector (spinBasis (V L) i)).ofLp =
        P ⟨L,i⟩ ζ • (liftVector (spinBasis (V L) i)).ofLp ∧
      ∃ v : ℂ, derivM (ringR per (H ζ) (a ζ) l r L) *ᵥ (liftVector (spinBasis (V L) i)).ofLp =
          v • (liftVector (spinBasis (V L) i)).ofLp ∧
        ∀ s : ℝ, SplitIX.difference s (A₀ ⟨L,i⟩) (A₁ ⟨L,i⟩) (D L) ζ = c * v / s := by
    intro ζ hζ L i
    obtain ⟨B,K,δ,hb⟩ := hB ζ hζ
    have h := difference_action hc (S := ringR per (H ζ) (a ζ) l r L) (A := A₀ ⟨L,i⟩) (B := A₁ ⟨L,i⟩) (D := D L)
      (fun x y => ring_diff per l r hb.laws.smooth (ha ζ hζ) L x y)
      (((hf ⟨L,i⟩).left ζ hζ).differentiableAt (hU.mem_nhds hζ)) (((hf ⟨L,i⟩).right ζ hζ).differentiableAt (hU.mem_nhds hζ))
      (hring ζ hζ L i)
    rwa [← (hf ⟨L,i⟩).eq ζ hζ] at h
  -- convergence at one point
  have point : ∀ ζ ∈ U, Tendsto (fun n : Sigma (fun L => Sector L (m L)) =>
      SplitIX.difference (scale per n.1) (A₀ n) (A₁ n) (D n.1) ζ) (Prob.large (Boundary.thermal b E))
        (𝓝 (c * centreR (H ζ) e f b z Δ)) := by
    intro ζ hζ
    obtain ⟨B,K,δ,hb⟩ := hB ζ hζ
    have h1 := ring_tiny per l r anyModel hb (ha ζ hζ) hν hν' ht hz he
    have h2 := ((negligible_scaled h1 (mult per)).left c).prob
    have h3 : Tendsto (fun n : Sigma (fun L => Sector L (m L)) => P n ζ - 1) (Prob.large (Boundary.thermal b E)) (𝓝 0) :=
      (hP.large hU).tendsto_at hζ
    have h4 := (h2.add (h3.mul_const (c * centreR (H ζ) e f b z Δ))).add_const (c * centreR (H ζ) e f b z Δ)
    rw [zero_mul,add_zero,zero_add] at h4
    refine h4.congr' ?_
    filter_upwards [(Prob.length (Boundary.thermal b E)).eventually (eventually_ge_atTop 1)] with n hn
    obtain ⟨L,i⟩ := n
    obtain ⟨k0,v,k1,k2⟩ := key ζ hζ L i
    have h5 : anyModel.diag m V (fun L => derivM (ringR per (H ζ) (a ζ) l r L) -
        (mult per * L * centreR (H ζ) e f b z Δ) • ringR per (H ζ) (a ζ) l r L 0) L i =
          v - (mult per * L * centreR (H ζ) e f b z Δ) * P ⟨L,i⟩ ζ := by
      refine element_eigen (V L) i ?_
      rw [Matrix.sub_mulVec,Matrix.smul_mulVec,k0,k1,smul_smul,sub_smul]
    have h6 := rn_ne per (show 0 < L from hn)
    dsimp only
    rw [h5,k2,scale_cast]
    generalize mult per * (L:ℂ) = R at h6
    field_simp
    ring
  -- bounds near every point
  have bound : ∀ ζ₀ ∈ U, ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ζ₀, ∀ n : Sigma (fun L => Sector L (m L)),
      ‖SplitIX.difference (scale per n.1) (A₀ n) (A₁ n) (D n.1) ζ‖ ≤ C := by
    intro ζ₀ h0
    obtain ⟨C,hC,hN'⟩ := hN ζ₀ h0
    refine ⟨‖c‖ * ringCost T C C C,?_⟩
    filter_upwards [hN',hU.mem_nhds h0] with ζ hh hζ n
    obtain ⟨hp,hd,hw⟩ := hh
    obtain ⟨L,i⟩ := n
    obtain ⟨-,v,k1,k2⟩ := key ζ hζ L i
    obtain ⟨B,K,δ,hb⟩ := hB ζ hζ
    have hcost : 0 ≤ ringCost T C C C := by unfold ringCost; positivity
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · rw [k2,scale_cast,Nat.cast_zero,mul_zero,div_zero,norm_zero]
      positivity
    · have h1 := ring_norm per l r hb.laws.smooth (ha ζ hζ) hp hC hd hw hL
      have h2 : ‖v‖ ≤ ringCost T C C C * L :=
        Inversion.eigen_bound (P:=Inversion.Reorder.op (derivM (ringR per (H ζ) (a ζ) l r L)))
          (lift_unit (spinBasis (V L)) i) (congrArg (WithLp.toLp 2) k1) ((Inversion.Reorder.norm_op _).le.trans h1)
      have hL' : (0:ℝ) < L := by exact_mod_cast hL
      have hm := one_le_mult per
      dsimp only
      rw [k2,scale_cast,norm_div,norm_mul,norm_mul,Complex.norm_natCast,div_le_iff₀ (by positivity)]
      calc ‖c‖ * ‖v‖ ≤ ‖c‖ * (ringCost T C C C * L) := by gcongr
        _ ≤ ‖c‖ * (ringCost T C C C * (‖mult per‖ * L)) := by gcongr; exact le_mul_of_one_le_left hL'.le hm
        _ = _ := by ring
  obtain ⟨hl,hd⟩ := locally_of_pointwise hU (fun n => (hf n).regular hU (scale per n.1)) bound point
  refine ⟨hd,?_⟩
  have h1 := SplitIX.InMean.of_large hU hd.continuousOn hl bound
  have h2 : TendstoLocallyUniformlyOn (fun _ : ℕ => fun ζ => c * centreR (H ζ) e f b z Δ)
      (fun ζ => c * centreR (H ζ) e f b z Δ) atTop U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    exact fun ε hε _ _ => ⟨Set.univ,univ_mem,Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε⟩
  refine (h1.sub (hP.product hU hd.continuousOn h2)).congr (Eventually.of_forall fun L i ζ _ => ?_)
  dsimp only
  ring

end Generic

#print axioms difference_action
#print axioms split_of_ring
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end
