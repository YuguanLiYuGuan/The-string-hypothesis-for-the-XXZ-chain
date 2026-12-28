import ReadRLLClosure

/-! The common normalized weight s(z,u) is sinh(zu)/z at nonzero z.
Taking the same scale in each local factor gives the power z⁻ᴺ for
N spins of the second space, independently of M. -/
noncomputable section
namespace XXZ.Reading.RLL
open Matrix Complex Finset
open scoped Topology Matrix.Norms.Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Exchange Step61.Site.Fusion.Spin.MetricForm
open AnnalsGibbs.Product
open AnnalsGibbs.Q.Generic.ABA.Limit (s s_ne s_analytic s_zero s_I)
set_option maxHeartbeats 1100000
variable {M N : ℕ} {η v w z : ℂ}

open AnnalsGibbs.Q.Generic.ABA.Limit (spectral_s)

theorem scale_local (M : ℕ) (hz : z ≠ 0) (η v : ℂ) :
    localL (s z) M η v = z⁻¹ • L M (z*η) (z*v) := by
  ext i j
  simp only [localL, L, s_ne hz, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, S, p]
  rw [mul_add z v, show z * (((M-depth i:ℕ):ℂ)*η) = ((M-depth i:ℕ):ℂ)*(z*η) by ring,
    show z * (depth i*η) = depth i * (z*η) by ring]
  ring

theorem scale_restricts (M N : ℕ) (hz : z ≠ 0) (hs : sinh (z*η) ≠ 0) (r : ℂ) :
    Restricts (fullProduct (s z) M N η r) (z⁻¹ ^ N • matrix M N (z*η) (z*r)) := by
  have he (j : Fin N) : z * descending η r j = descending (z*η) (z*r) j := by
    unfold descending
    ring
  intro F
  simp only [fullProduct, scale_local M hz, he]
  rw [ordered_scale, List.length_reverse, List.length_ofFn, Matrix.smul_mulVec,
    restricts M N hs (z*r) F, Matrix.smul_mulVec]
  rfl

theorem scale_intertwines (M N : ℕ) (hs : sinh (z*η) ≠ 0) (v w : ℂ) :
    Intertwines (fullProduct (s z) M N η (v-w)) (localL (s z) M η v) (localL (s z) N η w) := by
  have hz : z ≠ 0 := by intro e; simp [e] at hs
  have hr := scale_restricts M N hz hs (v-w)
  rw [Intertwines, entries_eq hr]
  refine ⟨hr, ?_⟩
  rw [scale_local M hz, scale_local N hz, mul_sub, liftA_scale, liftB_scale, liftR_scale]
  simp only [smul_mul_assoc, mul_smul_comm, hyperbolic M N (z*v) (z*w) hs]
  simp only [smul_smul]
  congr 1
  ring

theorem dense_scales (hη : η ≠ 0) : Dense {z : ℂ | sinh (z*η) ≠ 0} := by
  let f := fun k : ℤ => (k * Real.pi : ℂ) / (η*I)
  apply ((Set.countable_range f).dense_compl ℂ).mono
  intro z hz he
  have h : sin (z*η*I) = 0 := by rw [sin_mul_I, he, zero_mul]
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp h
  exact hz ⟨k, (div_eq_iff (mul_ne_zero hη I_ne_zero)).mpr
    (by rw [← mul_assoc, hk])⟩

theorem continuous_scale (M : ℕ) (η v : ℂ) :
    Continuous fun z => localL (s z) M η v := by
  have hc (u : ℂ) : Continuous (fun z => s z u) :=
    continuous_iff_continuousAt.mpr fun z => (s_analytic z u).continuousAt
  apply continuous_matrix
  intro i j
  exact ((hc _).mul continuous_const).add ((hc _).mul continuous_const)

theorem fixed_shift (M N : ℕ) (hη : η ≠ 0) (v w z : ℂ) :
    Intertwines (fullProduct (s z) M N η (v-w)) (localL (s z) M η v) (localL (s z) N η w) := by
  refine Intertwines.extend (W:=fun t => fullProduct (s t) M N η (v-w))
    ?_ (continuous_scale M η v) (continuous_scale N η w) (dense_scales hη)
    (fun t ht => scale_intertwines M N ht v w) z
  exact continuous_ordered (T:=fun t j => localL (s t) M η (descending η (v-w) j))
    (fun _ => continuous_scale M η _) _

theorem continuous_shift (M : ℕ) (z : ℂ) {u : ℂ → ℂ} (hu : Continuous u) :
    Continuous fun η => localL (s z) M η (u η) := by
  have hc : Continuous (s z) :=
    continuous_iff_continuousAt.mpr fun x => (spectral_s z x).continuousAt
  apply continuous_matrix
  intro i j
  simp only [localL, Matrix.of_apply]
  exact ((hc.comp (hu.add (continuous_const.mul continuous_id))).mul continuous_const).add
    ((hc.comp (continuous_const.mul continuous_id)).mul continuous_const)

theorem all_scales (M N : ℕ) (η v w z : ℂ) :
    Intertwines (fullProduct (s z) M N η (v-w)) (localL (s z) M η v) (localL (s z) N η w) := by
  refine Intertwines.extend (W:=fun t => fullProduct (s z) M N t (v-w))
    ?_ (continuous_shift M z (continuous_const (y:=v))) (continuous_shift N z (continuous_const (y:=w)))
    (dense_compl_singleton (0:ℂ)) (fun t ht => fixed_shift M N ht v w z) η
  exact continuous_ordered (T:=fun t j => localL (s z) M t (descending t (v-w) j))
    (fun _ => continuous_shift M z (continuous_const.sub (continuous_const.mul continuous_id))) _

#print axioms scale_local
#print axioms scale_restricts
#print axioms scale_intertwines
#print axioms dense_scales
#print axioms continuous_scale
#print axioms fixed_shift
#print axioms continuous_shift
#print axioms all_scales
end XXZ.Reading.RLL
end
