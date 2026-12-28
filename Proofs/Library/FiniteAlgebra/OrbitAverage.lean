import XXZ.PhaseThreeOrbitCompactness

/-! The trace identity (10), after removing the entire orbit factor. -/
noncomputable section
open Polynomial Complex Filter Finset
open scoped Topology Real
namespace XXZ.Step61.Orbit
open Step37 FcWronskian Step60.Fusion

variable {m d r D : ℕ} {P Q T R V B : ℂ[X]} {a v : ℂ}

def rhs (d : ℕ) (a : ℂ) (B V : ℂ[X]) :=
  C a * B^2 + C ((-1:ℂ)^d) * X * wronskian B V

/-- Only generic nodes are required. In particular this statement does not
assume that B has simple roots or is coprime to V. -/
def TraceAt (m d : ℕ) (P R f : ℂ[X]) : Prop :=
  ∀ v : ℂ, 0 < v.re → (orbitZ m).eval (s v) ≠ (orbitZ m).eval (-1) →
    (∀ j : Fin m, Safe R (angle d m) (v+(j.val:ℂ)*angle d m)) →
    ((orbitZ m).eval (s v) - (orbitZ m).eval (-1)) * avg m (angle d m) v P R =
      f.eval ((orbitEll m d).eval (s v))

theorem TraceAt.unique {f g : ℂ[X]} (hm : 0 < m) (hR : R ≠ 0)
    (hf : TraceAt m d P R f) (hg : TraceAt m d P R g) : f = g :=
  safe_ext hm d hR (fun v hv hz hs => (hf v hv hz hs).symm.trans (hg v hv hz hs))

theorem shifted_ell {η : ℂ} (hp : (m:ℂ)*η=(d:ℂ)*π*I) (v : ℂ) (j : ℕ) :
    (orbitEll m d).eval (s (v+(j:ℂ)*η)) = (orbitEll m d).eval (s v) := by
  simp only [orbitEll,eval_mul,eval_C,eval_sub,orbitZ_shift hp]

theorem avg_cancel {η : ℂ} (hp : (m:ℂ)*η=(d:ℂ)*π*I)
    (hQ : Q = R * B.comp (orbitLambda m d))
    (hs : ∀ j : Fin m, Safe Q η (v+(j.val:ℂ)*η)) :
    avg m η v P Q * B.eval ((orbitEll m d).eval (s v))^2 = avg m η v P R := by
  rw [avg,sum_mul,avg]
  refine sum_congr rfl fun j _ => ?_
  have he := (hs j).2.1
  rw [hQ,eval_mul,eval_comp,(orbit_values hp _).1,shifted_ell hp] at he
  have hn := right_ne_zero_of_mul he
  dsimp only
  rw [hQ,eval_mul,eval_comp,(orbit_values hp _).1,shifted_ell hp,eval_mul,eval_comp,
    (orbit_values hp _).2,shifted_ell hp]
  generalize B.eval ((orbitEll m d).eval (s v)) = z at hn ⊢
  simp only [div_eq_mul_inv,mul_inv]
  field_simp [hn]

theorem AtAngle.trace_node (h : AtAngle D m d r a P Q T) (hm : 2 ≤ m) (hd : d.Coprime m)
    (hQ : Q = R * B.comp (orbitLambda m d))
    (hT : T = R * V.comp (orbitLambda m d))
    (hv : 0 < v.re) (hz : (orbitZ m).eval (s v) ≠ (orbitZ m).eval (-1))
    (hs : ∀ j : Fin m, Safe Q (angle d m) (v+(j.val:ℂ)*angle d m)) :
    ((orbitZ m).eval (s v) - (orbitZ m).eval (-1)) * avg m (angle d m) v P R =
      (rhs d a B V).eval ((orbitEll m d).eval (s v)) := by
  have hp := angle_eq (show 0 < m by omega) d
  have ho := angle_regular (show 0 < m by omega) hd
  have hn : sinh (angle d m) ≠ 0 := by simpa using ho 1 (by omega) hm
  have hAB : T * B.comp (orbitLambda m d) = Q * V.comp (orbitLambda m d) := by
    rw [hT,hQ];ring
  obtain ⟨_,_,_,_,_,h'⟩ := h.realizes
  have hh := h'.identity hp (by omega) hv hn (angle_re d m) ho hz hs hAB
  rw [mul_assoc,avg_cancel hp hQ hs] at hh
  rw [hh,rhs,eval_add,eval_mul,eval_C,eval_pow,eval_mul,eval_mul,eval_C,eval_X]
  rw [show (-1:ℂ)^d * (orbitEll m d).eval (s v) =
      (orbitZ m).eval (s v) - (orbitZ m).eval (-1) by
    rw [orbitEll,eval_mul,eval_C,eval_sub,eval_C,←mul_assoc,←sq,←pow_mul,mul_comm d 2,pow_mul]
    norm_num]

end XXZ.Step61.Orbit

