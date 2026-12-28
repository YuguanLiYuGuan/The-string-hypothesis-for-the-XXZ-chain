import XXZ.PhaseThreeDimensionFinal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! Step 61 (12)–(13). The linear map in the normal coordinate H.
We evaluate the numerator before dividing by the shifted arguments.
The kernel calculation therefore also handles repeated points. -/
noncomputable section
open Polynomial Module
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d n k a b : ℕ} {R P H T Z : ℂ[X]}

abbrev Space (n : ℕ) := ↥(degreeLT ℂ n)

theorem space_dim (n : ℕ) : finrank ℂ (Space n) = n := by
  rw [(degreeLTEquiv ℂ n).finrank_eq,finrank_pi,Fintype.card_fin]

theorem mul_small (hR : R ≠ 0) (hZ : 0 < Z.natDegree)
    (ht : T.degree < k) : (R*T.comp Z).degree < ↑(R.natDegree + k * Z.natDegree) := by
  by_cases h : T = 0
  · rw [h,zero_comp,mul_zero,degree_zero];exact WithBot.bot_lt_coe _
  rw [←natDegree_lt_iff_degree_lt (mul_ne_zero hR (Orbit.comp_ne hZ h)),
    natDegree_mul hR (Orbit.comp_ne hZ h),natDegree_comp]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
    ((natDegree_lt_iff_degree_lt h).mpr ht) hZ) _

def line (k : ℕ) (R Z : ℂ[X]) (hR : R ≠ 0) (hZ : 0 < Z.natDegree) :
    Space k →ₗ[ℂ] Space (R.natDegree+k*Z.natDegree) where
  toFun t := ⟨R*t.val.comp Z, mem_degreeLT.mpr (mul_small hR hZ (mem_degreeLT.mp t.property))⟩
  map_add' := by
    intro t v
    apply Subtype.ext
    change R*(t.val+v.val).comp Z = R*t.val.comp Z + R*v.val.comp Z
    rw [add_comp,mul_add]
  map_smul' := by
    intro c t
    apply Subtype.ext
    change R*(c • t.val).comp Z = c • (R*t.val.comp Z)
    simp only [smul_eq_C_mul,mul_comp,C_comp]
    ring

theorem line_inj (k : ℕ) (hR : R ≠ 0) (hZ : 0 < Z.natDegree) :
    Function.Injective (line k R Z hR hZ) := by
  intro v w h
  have he : R*v.val.comp Z = R*w.val.comp Z := congrArg Subtype.val h
  exact Subtype.ext (Orbit.comp_inj hZ (mul_left_cancel₀ hR he))

def bracket (η : ℂ) (R : ℂ[X]) (a : ℕ) : Space a →ₗ[ℂ] (ℂ → ℂ) where
  toFun H u := H.val.eval (s (u+η/2))*R.eval (s (u-η/2)) -
               H.val.eval (s (u-η/2))*R.eval (s (u+η/2))
  map_add' := by
    intro x y
    funext u
    simp only [Submodule.coe_add,eval_add,Pi.add_apply]
    ring
  map_smul' := by
    intro c x
    funext u
    simp only [Submodule.coe_smul_of_tower,smul_eq_C_mul,eval_mul,eval_C,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul]
    ring

theorem lambda_deg (m d : ℕ) : (orbitLambda m d).natDegree = m := by
  rcases m with _|m
  · rw [orbitLambda,natDegree_sub_C];simp [orbitZ]
  · rw [orbitLambda,natDegree_sub_C,(orbitZ_monic (Nat.succ_pos _)).2]

theorem lambda_pos (hm : 0 < m) (d : ℕ) : 0 < (orbitLambda m d).natDegree :=
  (lambda_deg m d).symm ▸ hm

theorem br_ker (hm : 0 < m) (hd : d.Coprime m) (hR : R ≠ 0)
    (hr : NoOrbit (orbitLambda m d) R) (k : ℕ) :
    LinearMap.ker (bracket (angle d m) R (R.natDegree+k*(orbitLambda m d).natDegree)) =
    LinearMap.range (line k R (orbitLambda m d) hR (lambda_pos hm d)) := by
  have hz := lambda_pos hm d
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hx
    have he : EqualShifts x.val R (angle d m) :=
      fun u => sub_eq_zero.mp (congrFun hx u)
    obtain ⟨A,B,hB,h⟩ := he.ratio hR hm (angle_re d m) (angle_eq hm d) (angle_regular hm hd)
    let c := (-1:ℂ)^d * (orbitZ m).eval (-1)
    rw [←translate B (orbitZ m) c,←translate A (orbitZ m) c] at h
    obtain ⟨T,ht⟩ := hr.solve hz (Orbit.comp_ne (by simp) hB) h
    have hl : T.degree < k := by
      by_cases ht' : T = 0
      · rw [ht',degree_zero];exact WithBot.bot_lt_coe _
      have hv := mem_degreeLT.mp x.property
      rw [ht,←natDegree_lt_iff_degree_lt (mul_ne_zero hR (Orbit.comp_ne hz ht')),
        natDegree_mul hR (Orbit.comp_ne hz ht'),natDegree_comp] at hv
      exact (natDegree_lt_iff_degree_lt ht').mp
        (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left hv))
    exact ⟨⟨T,mem_degreeLT.mpr hl⟩,Subtype.ext ht.symm⟩
  · rintro ⟨t,rfl⟩
    funext u
    simp only [bracket,line,LinearMap.coe_mk,AddHom.coe_mk,eval_mul,eval_comp,
      (orbit_values (angle_eq hm d) u).1,(orbit_values (angle_eq hm d) u).2,Pi.zero_apply]
    ring

theorem bracket_rank (hm : 0 < m) (hd : d.Coprime m) (hR : R ≠ 0)
    (hr : NoOrbit (orbitLambda m d) R) (k : ℕ) :
    finrank ℂ (LinearMap.range (bracket (angle d m) R (R.natDegree+k*m))) + k =
      R.natDegree+k*m := by
  have hv : ∀ a, FiniteDimensional ℂ (Space a) := fun a =>
    (degreeLTEquiv ℂ a).symm.finiteDimensional
  have e := (bracket (angle d m) R (R.natDegree+k*(orbitLambda m d).natDegree)).finrank_range_add_finrank_ker
  rw [br_ker hm hd hR hr,LinearMap.finrank_range_of_inj (line_inj _ hR _),space_dim,space_dim,
    lambda_deg] at e
  exact e

end XXZ.Step61.Chart

