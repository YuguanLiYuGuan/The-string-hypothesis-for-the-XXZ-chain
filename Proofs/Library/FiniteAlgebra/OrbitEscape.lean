import XXZ.PhaseThreeOrbitIdentity
import Mathlib.Topology.Baire.CompleteMetrizable

/-! The homogeneous limit at infinity in Step 61 (7) is trivial after
fixing the additive gauge, without a simplicity assumption on Q. -/
noncomputable section
open Polynomial Complex Finset Filter
open scoped Topology Real
namespace XXZ.Step61.Orbit
open Step37 FcWronskian Step60.Fusion

variable {m d : ℕ} {q r F : ℕ → ℂ[X]} {Q R A B P Z : ℂ[X]} {a η v : ℂ} {e b : ℕ → ℂ}

theorem ell_pos (hm : 0 < m) (d : ℕ) : 0 < (orbitEll m d).natDegree := by
  rw [orbitEll,natDegree_C_mul (by simp),natDegree_sub_C,(orbitZ_monic hm).2]
  exact hm

theorem safe_dense (η : ℂ) (m : ℕ) (hQ : Q ≠ 0) :
    Dense {v : ℂ | ∀ j : Fin m, Safe Q η (v+(j.val:ℂ)*η)} := by
  have hu : (1 + X : ℂ[X]) ≠ 0 := by
    intro h
    have e := congrArg (eval 0) h
    simp at e
  let U (j : Fin m) := {v : ℂ | Safe Q η (v+(j.val:ℂ)*η)}
  have hd (j : Fin m) : IsOpen (U j) ∧ Dense (U j) := by
    let w := (j.val:ℂ)*η
    let T (c : ℂ) (P : ℂ[X]) := {v : ℂ | P.eval (sinh (v+c/2)^2) ≠ 0}
    have he : U j = T (2*w) (1+X) ∩ (T (2*w+η) Q ∩ T (2*w-η) Q) := by
      ext v
      simp only [U,T,Set.mem_ofPred_eq,Set.mem_inter_iff,Safe,s,eval_add,eval_one,eval_X]
      rw [show v+2*w/2=v+w by ring,
        show v+(2*w+η)/2=v+w+η/2 by ring,show v+(2*w-η)/2=v+w-η/2 by ring]
    rw [he]
    exact ⟨(open_eval _ _).inter ((open_eval _ _).inter (open_eval _ _)),
      (dense_eval _ _ hu).inter_of_isOpen_left
        ((dense_eval _ _ hQ).inter_of_isOpen_left (dense_eval _ _ hQ) (open_eval _ _))
        (open_eval _ _)⟩
  rw [show {v : ℂ | ∀ j : Fin m, Safe Q η (v+(j.val:ℂ)*η)} = ⋂ j, U j by ext; simp [U]]
  exact dense_iInter_of_isOpen (fun j => (hd j).1) (fun j => (hd j).2)

theorem safe_ext (hm : 0 < m) (d : ℕ) (hQ : Q ≠ 0)
    (he : ∀ v : ℂ, 0 < v.re → (orbitZ m).eval (s v) ≠ (orbitZ m).eval (-1) →
      (∀ j : Fin m, Safe Q (angle d m) (v+(j.val:ℂ)*angle d m)) →
      A.eval ((orbitEll m d).eval (s v)) = B.eval ((orbitEll m d).eval (s v))) :
    A = B := by
  by_contra hne
  let T := ((A-B).comp (orbitEll m d)) * (orbitZ m - C ((orbitZ m).eval (-1)))
  have ht : T ≠ 0 := by
    refine mul_ne_zero (comp_ne (ell_pos hm d) (sub_ne_zero.mpr hne)) (sub_ne_zero.mpr ?_)
    intro h
    have h0 := (orbitZ_monic hm).2
    rw [h,natDegree_C] at h0
    omega
  have h := (dense_eval 0 T ht).inter_of_isOpen_left
    (safe_dense (angle d m) m hQ) (open_eval _ _)
  obtain ⟨v,hv,h1,h2⟩ := dense_iff_inter_open.mp h {v : ℂ | 0 < v.re}
      (isOpen_lt continuous_const continuous_re) ⟨1, by simp⟩
  change T.eval (s (v+(0:ℂ)/2)) ≠ 0 at h1
  rw [zero_div,add_zero] at h1
  unfold T at h1
  rw [eval_mul,eval_comp,eval_sub,eval_sub,eval_C] at h1
  exact left_ne_zero_of_mul h1 (sub_eq_zero.mpr (he v hv (sub_ne_zero.mp (right_ne_zero_of_mul h1)) h2))

theorem Along.escape (h : Along m (angle d m) a 0 Q R e b F q r)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hQ : Q ≠ 0) :
    a = 0 ∧ ∃ c : ℂ, R = C c * Q := by
  have hm' : 0 < m := by omega
  have hp := angle_eq hm' d
  have hor := angle_regular hm' hd
  have hn : sinh (angle d m) ≠ 0 := by simpa using hor 1 (by omega) hm
  have he := h.equal_shifts hp hn
  obtain ⟨A,B,hB,hAB⟩ := he.ratio hQ hm' (angle_re d m) hp hor
  let c := (-1:ℂ)^d * (orbitZ m).eval (-1)
  let A' := A.comp (X+C c)
  let B' := B.comp (X+C c)
  have hb' : B' ≠ 0 := comp_ne (by simp) hB
  have hz : R * B'.comp (orbitLambda m d) = Q * A'.comp (orbitLambda m d) := by
    rw [show orbitLambda m d = orbitZ m - C c from rfl]
    unfold B' A'
    rwa [translate,translate]
  have ht : (X - C 0) * wronskian B' A' = C (-((-1:ℂ)^d*a)) * B'^2 := by
    apply safe_ext hm' d hQ
    intro v hv hv' hs
    have hw := h.identity hp hm' hv hn (angle_re d m) hor hv' hs hz
    have h0 : avg m (angle d m) v 0 Q = 0 := by simp [avg]
    rw [h0,mul_zero,zero_mul] at hw
    rw [eval_mul,eval_sub,eval_X,eval_C,sub_zero,eval_mul,eval_C,eval_pow]
    generalize (wronskian B' A').eval ((orbitEll m d).eval (s v)) = z,
      B'.eval ((orbitEll m d).eval (s v)) = w at hw ⊢
    rw [orbitEll,eval_mul,eval_C,eval_sub,eval_C]
    linear_combination -(-1:ℂ)^d * hw
  obtain ⟨ha,z,hr⟩ := simple_pole hb' ht
  refine ⟨(mul_eq_zero.mp (neg_eq_zero.mp ha)).resolve_left (by simp),z,?_⟩
  have hl : 0 < (orbitLambda m d).natDegree := by
    rw [orbitLambda,natDegree_sub_C,(orbitZ_monic hm').2];exact hm'
  apply mul_right_cancel₀ (comp_ne hl hb')
  rw [hz,hr,mul_comp,C_comp]
  ring

theorem Along.gauge (h : Along m (angle d m) a 0 Q R e b F q r)
    (hm : 2 ≤ m) (hd : d.Coprime m) {j : ℕ} (hQ : Q.coeff j ≠ 0) (hg : R.coeff j = 0) :
    a = 0 ∧ R = 0 := by
  obtain ⟨he,c,hc⟩ := h.escape hm hd (fun h => hQ (by rw [h,coeff_zero]))
  rw [hc,coeff_C_mul] at hg
  rw [hc,(mul_eq_zero.mp hg).resolve_right hQ,map_zero,zero_mul]
  exact ⟨he,rfl⟩

end XXZ.Step61.Orbit

