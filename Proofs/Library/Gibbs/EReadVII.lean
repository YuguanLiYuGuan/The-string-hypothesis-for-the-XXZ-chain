import AnnalsGibbs.ESpinVII

/-! Matrices preserving the line through w form a closed linear subspace,
so the difference quotients and their limit preserve that line too.
We use HasDerivAt.tendsto_slope, Submodule.isClosed_of_finiteDimensional
and Matrix.IsHermitian.im_star_dotProduct_mulVec_self from
leanprover-community/mathlib4 v4.36.0 (Apache 2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Matrix Complex Gibbs.Bond Gibbs Product Step33.WallCount Filter
open scoped Matrix.Norms.L2Operator Topology
variable {L : ℕ}

theorem reduced_self (Δ gL gR φ : ℝ) (b : Bool) (n : ℕ) :
    IsSelfAdjoint (reduced Δ gL gR φ b n) := by
  have he := exponent_eq 1 0 gL gR (-1) 0 Δ φ b one_ne_zero n
  simp only [neg_neg, one_smul, zero_smul, add_zero, div_one] at he
  rw [reduced, ← he]
  exact exponent_self _ _ _ _ _ _ _ _

theorem read_energy {H : Product.Physical L} (hH : IsSelfAdjoint H)
    {w : EuclideanSpace ℂ (Bits L)} (hw : ‖w‖ = 1)
    {T : ℂ → Product.Physical L} {c d : ℂ} (hd : d ≠ 0)
    (hT : HasDerivAt T (c • (1 : Product.Physical L) + d • H) (0:ℂ))
    (hev : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ a : ℂ, T t *ᵥ w.ofLp = a • w.ofLp) :
    ∃ E : ℝ, H *ᵥ w.ofLp = (E:ℂ) • w.ofLp := by
  let V : Submodule ℂ (Product.Physical L) :=
    (Submodule.span ℂ {w.ofLp}).comap ((Matrix.mulVecBilin ℂ ℂ).flip w.ofLp)
  have mem (A : Product.Physical L) : A ∈ V ↔ ∃ a : ℂ, A *ᵥ w.ofLp = a • w.ofLp := by
    change A *ᵥ w.ofLp ∈ Submodule.span ℂ {w.ofLp} ↔ _
    simp only [Submodule.mem_span_singleton, eq_comm]
  have hnear : ∀ᶠ t in 𝓝[≠] (0:ℂ), T t ∈ V := hev.mono fun t ht => (mem _).mpr ht
  have hclosed := V.isClosed_of_finiteDimensional
  have hzero : T 0 ∈ V :=
    hclosed.mem_of_tendsto (hT.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hnear
  have hderiv : c • (1 : Product.Physical L) + d • H ∈ V := by
    apply hclosed.mem_of_tendsto hT.tendsto_slope
    filter_upwards [hnear] with t ht
    rw [slope_def_module]
    exact V.smul_mem _ (V.sub_mem ht hzero)
  have h1 : (1 : Product.Physical L) ∈ V := (mem _).mpr ⟨1,by simp⟩
  rw [V.add_mem_iff_right (V.smul_mem c h1), V.smul_mem_iff hd] at hderiv
  obtain ⟨a,ha⟩ := (mem H).mp hderiv
  have hu : star w.ofLp ⬝ᵥ w.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hw]
    simp
  have him := hH.isHermitian.im_star_dotProduct_mulVec_self w.ofLp
  rw [ha, dotProduct_smul, hu, smul_eq_mul, mul_one] at him
  have hr : (a.re : ℂ) = a := Complex.ext rfl him.symm
  exact ⟨a.re, by rwa [hr]⟩

#print axioms reduced_self
#print axioms read_energy
end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
