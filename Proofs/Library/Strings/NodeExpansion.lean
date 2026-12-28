import StringsIX.NodeEntry

/-! Diagonal expansion of N in an arbitrary *fixed* simultaneous frame.
This remains a genuine identity at zeros of the Q polynomial and at resonance. -/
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

def auxU (τ : ℂ → ℂ) :=
  c.spec c.t τ 0 1 c.s * deriv (fun z => c.spec c.t τ z 0 c.s) 0 / (c.h 0 0*c.h 0 c.s)

def auxC (τ : ℂ → ℂ) := c.omega * c.spec c.t τ 0 1 (c.s-1) / c.h 0 0

def auxC' (τ : ℂ → ℂ) :=
  c.omega * deriv (fun z => c.spec c.t τ z 1 (c.s-1)) 0 / c.h 0 0

theorem op_entry (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.element V i c.op =
      c.product (f i)*(c.element V i (derivM c.M) -
        ((1+c.m)*logSlope c.base/2+c.lambda) - c.auxC' (f i))
      + c.auxU (f i)*(1+c.auxC (f i)) := by
  have hA (i) := c.fixed_fused hf 0 i 0 c.s
  have hB (i) := c.fixed_fused hf 0 i 1 c.s
  have hC := c.fixed_fused hf 0 i 1 (c.s-1)
  have had : c.element V i (derivM c.A) =
      deriv (fun z => c.spec c.t (f i) z 0 c.s) 0 := c.fixed_diff hf i 0 c.s
  have hcd : c.element V i (derivM c.C) =
      deriv (fun z => c.spec c.t (f i) z 1 (c.s-1)) 0 := c.fixed_diff hf i 1 (c.s-1)
  have hr : (1 + (c.omega/c.h 0 0) • c.C 0) *ᵥ (V i).ofLp =
      (1+c.auxC (f i)) • (V i).ofLp := by
    rw [add_mulVec,one_mulVec,smul_mulVec,C,hC,smul_smul,add_smul,one_smul,auxC,
      div_mul_eq_mul_div]
  have eA (i) : c.A 0 *ᵥ (V i).ofLp = c.spec c.t (f i) 0 0 c.s • (V i).ofLp := hA i
  have eB (i) : c.Bstar *ᵥ (V i).ofLp = c.spec c.t (f i) 0 1 c.s • (V i).ofLp := hB i
  rw [op,Resonance.N,map_add,c.right_factor i hr,smul_mul_assoc,
      map_smul,smul_eq_mul]
  rw [Matrix.mul_assoc,c.left_factor eA,c.left_factor eB,map_sub,map_sub,
     map_smul,map_smul,map_smul,c.element_one,hcd,c.left_factor eB,had]
  simp only [smul_eq_mul,c.product_spec,auxC',auxU]
  ring

#print axioms op_entry
end XXZ.StringsIX.Resonance.Model
end
