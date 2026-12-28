import XXZ.PhaseThreeHomogeneousCoprime
/-! The signed change of variables in Step 65 §1 before taking the odd
coefficients. Mathlib orders the input as (−δQ,δT). -/
noncomputable section
open Polynomial
namespace XXZ.Step65.Homogeneous
open Step37.FcWronskian
variable {n : ℕ} {z : ℂ} {x : Index n → ℂ}

theorem solve (hz : z^2 ≠ 1) (H : site n z x = X^(2*n))
    (A : degreeLT ℂ (n+n)) :
    ∃! p : degreeLT ℂ n × degreeLT ℂ n,
      Q n x * (p.2:ℂ[X]) - T n x * (p.1:ℂ[X]) = (A:ℂ[X]) := by
  let f := Q n x
  let g := T n x
  have hf : f.natDegree ≤ n := (Q_leading n x).2.le
  have hg : g.natDegree ≤ n := natDegree_le_of_degree_le (T_degree_lt n x).le
  let c := resultant f g n n
  have hc : c ≠ 0 := (det_sylvester hz H).2
  let F := sylvesterMap f g hf hg
  let G := adjSylvester (m:=n) (n:=n) f g
  have hFG (p) : F (G p) = c • p :=
    DFunLike.congr_fun (sylvesterMap_comp_adjSylvester f g hf hg) p
  have hGF (p) : G (F p) = c • p :=
    DFunLike.congr_fun (adjSylvester_comp_sylvesterMap f g hf hg) p
  let t : degreeLT ℂ n × degreeLT ℂ n → degreeLT ℂ n × degreeLT ℂ n :=
    fun p => (-p.1,p.2)
  have ht (p) : t (t p) = p := by simp [t]
  have he (p : degreeLT ℂ n × degreeLT ℂ n) :
      Q n x * (p.2:ℂ[X]) - T n x * (p.1:ℂ[X]) = (A:ℂ[X]) ↔ F (t p) = A := by
    have e : (F (t p) : ℂ[X]) = Q n x * (p.2:ℂ[X]) - T n x * (p.1:ℂ[X]) := by
      change f * (p.2:ℂ[X]) + g * (↑(-p.1):ℂ[X]) = f * (p.2:ℂ[X]) - g * (p.1:ℂ[X])
      rw [Submodule.coe_neg,mul_neg,sub_eq_add_neg]
    rw [← e]
    exact Subtype.val_inj
  let p := c⁻¹ • G A
  refine ⟨t p,(he _).mpr ?_,?_⟩
  · rw [ht,show p = c⁻¹ • G A from rfl,map_smul,hFG,inv_smul_smul₀ hc]
  · intro q hq
    have er : p = t q := by
      dsimp only [p]
      rw [←(he q).mp hq,hGF,inv_smul_smul₀ hc]
    rw [er,ht]

end XXZ.Step65.Homogeneous
