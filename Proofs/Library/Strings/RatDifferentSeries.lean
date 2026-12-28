import StringsIX.RatDifferentTaylor
import StringsIX.RatDifferentRelations

/-! Passage from the finite quantum transfer matrix to the impurity
functions. In the comparison of Taylor coefficients, the endpoint
factors are common to every pairing and cancel before continuation. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}

def endFactor (W : Q.Weights) (i : ℤ) (z : ℂ) := phi W (-z-2*i*W.η)

def pairFactor (W : Q.Weights) (i j : ℤ) (z : ℂ) (n : ℕ) :=
  (endFactor W i z * endFactor W j z)^n

variable {W : Q.Weights} {t : ℝ} {i j k l : ℤ} {z : ℂ} {n : ℕ}

theorem pair_eq_g (hij : i ≤ j) (W : Q.Weights) (z : ℂ) (n : ℕ) :
    let y := z+((i+j:ℤ):ℂ)*W.η
    let d := (j-i).toNat
    pairFactor W i j z n = (phi W (-y+d*W.η) * phi W (-y-d*W.η))^n := by
  have hn : ((j-i).toNat:ℂ) = (j:ℂ)-i := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub]
  dsimp only [pairFactor,endFactor]
  rw [hn]
  push_cast
  rw [show -(z+((i:ℂ)+j)*W.η)+(j-i:ℂ)*W.η = -z-2*i*W.η by ring,
    show -(z+((i:ℂ)+j)*W.η)-(j-i:ℂ)*W.η = -z-2*j*W.η by ring]

namespace Source
open Impurity Taylor

def line (P : Source W t) (i j : ℤ) (z : ℂ) (u : ℝ) :=
  minor (P.Z u) W.η i j z

/-- Q n i j z S is the coefficient of ∏_{a∈S} βₐ for n thermal pairs,
before division by g_{j-i}^n. The finite Plücker identity is needed
only at the coefficient of the product of all n variables. -/
structure Series (P : Source W t) where
  Q : ∀ n, ℤ → ℤ → ℂ → Coeff n
  analytic : ∀ d y, Good W d y → AnalyticOnNhd ℝ (fun u => P.Z u d y) Set.univ
  expansion : ∀ n i j, i ≤ j → ∀ z, clean W i z → clean W j z →
    Q n i j z = fun S => pairFactor W i j z n * jet n (P.line i j z) S
  finite : ∀ n i j k l, i ≤ j → j ≤ k → k ≤ l → ∀ z,
    clean W i z → clean W j z → clean W k z → clean W l z →
    product (Q n i k z) (Q n j l z) =
      product (Q n i l z) (Q n j k z) + product (Q n k l z) (Q n i j z)

namespace Series
variable {P : Source W t} (H : P.Series)
include H

theorem line_analytic (hij : i ≤ j) (hi : clean W i z) (hj : clean W j z) :
    AnalyticOnNhd ℝ (P.line i j z) Set.univ :=
  H.analytic _ _ (good_pair hij hi hj)

theorem coefficient (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (hi : clean W i z) (hj : clean W j z) (hk : clean W k z) (hl : clean W l z) (n : ℕ) :
    iteratedDeriv n (P.line i k z * P.line j l z) 0 =
      iteratedDeriv n (P.line i l z * P.line j k z + P.line k l z * P.line i j z) 0 := by
  have he := H.finite n i j k l hij hjk hkl z hi hj hk hl
  have hA := H.line_analytic (hij.trans hjk) hi hk 0 (Set.mem_univ _)
  have hB := H.line_analytic (hjk.trans hkl) hj hl 0 (Set.mem_univ _)
  have hC := H.line_analytic ((hij.trans hjk).trans hkl) hi hl 0 (Set.mem_univ _)
  have hD := H.line_analytic hjk hj hk 0 (Set.mem_univ _)
  have hE := H.line_analytic hkl hk hl 0 (Set.mem_univ _)
  have hF := H.line_analytic hij hi hj 0 (Set.mem_univ _)
  rw [H.expansion _ _ _ (hij.trans hjk) z hi hk,H.expansion _ _ _ (hjk.trans hkl) z hj hl,
    H.expansion _ _ _ ((hij.trans hjk).trans hkl) z hi hl,H.expansion _ _ _ hjk z hj hk,
    H.expansion _ _ _ hkl z hk hl,H.expansion _ _ _ hij z hi hj,product_scale,product_scale,
    product_scale,product_jet n hA hB,product_jet n hC hD,product_jet n hE hF] at he
  have h₁ : pairFactor W i l z n * pairFactor W j k z n =
      pairFactor W i k z n * pairFactor W j l z n := by simp only [pairFactor,mul_pow]; ring
  have h₂ : pairFactor W k l z n * pairFactor W i j z n =
      pairFactor W i k z n * pairFactor W j l z n := by simp only [pairFactor,mul_pow]; ring
  rw [h₁,h₂,←mul_add] at he
  rw [iteratedDeriv_add (hC.mul hD).contDiffAt (hE.mul hF).contDiffAt]
  exact mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero n (mul_ne_zero hi hk)) (pow_ne_zero n (mul_ne_zero hj hl))) he

theorem plucker (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (hi : clean W i z) (hj : clean W j z) (hk : clean W k z) (hl : clean W l z) :
    P.line i k z * P.line j l z =
      P.line i l z * P.line j k z + P.line k l z * P.line i j z := by
  apply Taylor.unique _ _ (H.coefficient hij hjk hkl hi hj hk hl)
  · exact (H.line_analytic (hij.trans hjk) hi hk).mul (H.line_analytic (hjk.trans hkl) hj hl)
  exact ((H.line_analytic ((hij.trans hjk).trans hkl) hi hl).mul
    (H.line_analytic hjk hj hk)).add ((H.line_analytic hkl hk hl).mul (H.line_analytic hij hi hj))

theorem identities
    (hone : ∀ y, Good W 1 y → ∀ᶠ u in 𝓝 t,
      P.Z u 1 y = exp (u * site (phi W) W.η (W.s W.η) y)) :
    P.Identities where
  one := hone
  plucker := fun _ _ _ _ hij hjk hkl _ hi hj hk hl =>
    Eventually.of_forall fun u => congrFun (H.plucker hij hjk hkl hi hj hk hl) u

end Series
end Source

#print axioms XXZ.AnnalsGibbs.Distinct.pair_eq_g
#print axioms XXZ.AnnalsGibbs.Distinct.Source.Series.line_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.Source.Series.coefficient
#print axioms XXZ.AnnalsGibbs.Distinct.Source.Series.plucker
#print axioms XXZ.AnnalsGibbs.Distinct.Source.Series.identities
end XXZ.AnnalsGibbs.Distinct
end
