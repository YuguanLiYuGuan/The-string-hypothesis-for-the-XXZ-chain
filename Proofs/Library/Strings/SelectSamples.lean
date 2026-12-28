import StringsIX.SelectFixed

/-! Reflection of the sampled real polynomial. With centered spectral
coordinate ζ the involution sends j to D+1-j. At the rational angle
the periodic polynomial can acquire a sign. Its modulus is periodic. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Step61.Site.Fusion.Spin.MetricForm.Line
variable {per : Bool} {L M : ℕ} {t b d : ℝ} {B : Frame L M}
  {τ : Values L M} {q : Coeff L M}

def polynomial (per : Bool) (L M : ℕ) (t b d : ℝ) (τ : Values L M)
    (q : Coeff L M) (i : Sector L M) := (equation per L M t b d (τ i)).eval (q i)

theorem Fixed.conjugate (h : Fixed per L M t b d B τ q) (i : Sector L M) (w : ℂ) :
    polynomial per L M t b d τ q i (conj w) = conj (polynomial per L M t b d τ q i w) :=
  (h i).2.2.2 w

theorem Fixed.log_conj (h : Fixed per L M t b d B τ q) (i : Sector L M)
    (x y : ℝ) (scale offset : ℝ) :
    scale * Real.log ‖polynomial per L M t b d τ q i (x - I*y)‖ + offset =
    scale * Real.log ‖polynomial per L M t b d τ q i (x + I*y)‖ + offset := by
  rw [show (x:ℂ)-I*y = conj (x+I*y) by simp [sub_eq_add_neg],
    h.conjugate,Complex.norm_conj]

theorem Fixed.reflect (h : Fixed per L M t b d B τ q) (i : Sector L M)
    (ζ : ℂ) {N j k : ℕ} (he : j+k = N+3) :
    let Q := polynomial per L M t b d τ q i
    let e := Twisted.grid t
    e.sample Q (Twisted.start N t (conj ζ)) k =
      conj (e.sample Q (Twisted.start N t ζ) j) := by
  have hcast : (j:ℂ) + k = (N:ℂ) + 3 := by exact_mod_cast he
  dsimp only [Ends.sample]
  rw [← h.conjugate]
  apply congrArg (polynomial per L M t b d τ q i)
  simp [Twisted.start,Ends.u,Ends.η,Twisted.grid,anisotropy,Q.conjugate_two]
  linear_combination 2*I*(t:ℂ)*hcast

theorem sample_norm_period {s k : ℕ} (hs : (s:ℝ)*t = k*Real.pi)
    (per : Bool) (b d : ℝ) (τ : Values L M) (q : Coeff L M) (i : Sector L M) (v : ℂ) (j : ℕ) :
    let Q := polynomial per L M t b d τ q i
    let e := Twisted.grid t
    ‖e.sample Q v (j+s)‖ = ‖e.sample Q v j‖ := by
  cases per
  · exact congrArg norm ((Ends.mk t b d).sample_period (D:=s) (q:=k) hs v j L (τ i) (q i))
  · have hp := congrArg norm (Twisted.sample_period hs v j b L (τ i) (q i))
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at hp
    exact hp

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.conjugate
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.log_conj
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.reflect
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sample_norm_period
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
