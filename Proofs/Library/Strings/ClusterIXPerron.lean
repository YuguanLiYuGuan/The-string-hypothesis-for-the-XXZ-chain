import StringsIX.ClusterIXSpectral
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-! Only the square of the normalized operator must be compact.
The pointwise information on eigenvectors needed from positivity
is precisely nonvanishing of their pairing with the left Perron
functional at modulus at least one. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Transfer E}

theorem eigen_of_square {Q : E →L[ℂ] E} {z : ℂ} {x : E} (hx : x ≠ 0)
    (he : (Q^2) x = (z^2) • x) :
    ∃ y : E, y ≠ 0 ∧ (Q y = z • y ∨ Q y = (-z) • y) := by
  by_cases hh : Q x + z • x = 0
  · refine ⟨x,hx,Or.inr ?_⟩
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hh
  refine ⟨_,hh,Or.inl ?_⟩
  rw [pow_two,mul_apply_eq_comp,pow_two,mul_smul] at he
  rw [map_add,map_smul,he,smul_add,add_comm]

theorem spectrum_of_square [CompleteSpace E] {Q : E →L[ℂ] E}
    (hc : IsCompactOperator (Q^2 : E →L[ℂ] E)) (h : ∀ z : ℂ, 1 ≤ ‖z‖ → ∀ y, y ≠ 0 → Q y ≠ z • y) :
    ∀ z ∈ spectrum ℂ Q, ‖z‖ < 1 := by
  intro z hz
  by_contra! hle
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hle)
  have hv := (hc.hasEigenvalue_iff_mem_spectrum (pow_ne_zero 2 hn)).mpr (spectrum.pow_mem_pow Q 2 hz)
  obtain ⟨x,hx⟩ := hv.exists_hasEigenvector
  obtain ⟨y,hy,he|he⟩ := eigen_of_square (Q:=Q) (z:=z) hx.2 hx.apply_eq_smul
  · exact h _ hle _ hy he
  exact h (-z) (by rwa [norm_neg]) _ hy he

structure Perron (F : Transfer E) where
  v : E
  u : E →L[ℂ] ℂ
  normalized : u v = 1
  left : ∀ x, u (F.T x) = u x
  right : F.T v = v
  projection : ∀ x, F.P x = u x • v
  start : F.left v ≠ 0
  finish : u F.right ≠ 0
  compact : IsCompactOperator (F.T^2 : E →L[ℂ] E)
  pairing : ∀ z : ℂ, 1 ≤ ‖z‖ → ∀ x, x ≠ 0 → F.T x = z • x → u x ≠ 0

namespace Perron
variable (h : Perron F)

include h

theorem idempotent : F.P * F.P = F.P := by
  ext x
  simp only [mul_apply_eq_comp,h.projection,map_smul,h.normalized,smul_eq_mul,mul_one]

theorem left_fixed : F.P * F.T = F.P := by
  ext x
  rw [mul_apply_eq_comp,h.projection,h.left,h.projection]

theorem right_fixed : F.T * F.P = F.P := by
  ext x
  rw [mul_apply_eq_comp,h.projection,map_smul,h.right]

theorem amplitude_ne : amplitude F ≠ 0 := by
  rw [amplitude,h.projection,map_smul,smul_eq_mul]
  exact mul_ne_zero h.finish h.start

theorem reduced_compact : IsCompactOperator ((F.T - F.P)^2 : E →L[ℂ] E) := by
  have he : (F.T - F.P)^2 = (1-F.P) * (F.T^2) := by
    rw [pow_two,sub_mul,mul_sub,mul_sub,h.right_fixed,h.left_fixed,h.idempotent,
      sub_self,sub_zero,sub_mul,one_mul,pow_two,←mul_assoc F.P,h.left_fixed,h.left_fixed]
  rw [he]
  exact h.compact.clm_comp (1-F.P)

theorem reduced_eigen (z : ℂ) (hz : 1 ≤ ‖z‖) (x : E) (hx : x ≠ 0) :
    (F.T - F.P) x ≠ z • x := by
  intro he
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  have hu : h.u x = 0 := by
    have hh := congrArg h.u he
    rw [sub_apply,map_sub,h.left,h.projection,map_smul,h.normalized,
      smul_eq_mul,mul_one,sub_self,map_smul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hn
  rw [sub_apply,h.projection,hu,zero_smul,sub_zero] at he
  exact h.pairing z hz x hx he hu

theorem gap [CompleteSpace E] : Gap F where
  rank := ⟨h.v,h.u,h.projection⟩
  idempotent := h.idempotent
  left := h.left_fixed
  right := h.right_fixed
  nonzero := h.amplitude_ne
  spectrum_lt := spectrum_of_square h.reduced_compact h.reduced_eigen

end Perron

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.eigen_of_square
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.spectrum_of_square
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.idempotent
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.left_fixed
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.right_fixed
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.amplitude_ne
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.reduced_compact
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.reduced_eigen
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.gap
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
