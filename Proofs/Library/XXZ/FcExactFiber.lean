import XXZ.FcGenericUpper
import XXZ.FcMapDegree

/-! Exact count of distinct points in the generic complex fibre of (F). -/
noncomputable section
open MvPolynomial
namespace XXZ.Step37.FcWronskian

theorem generic_fiber (n : ℕ) {η : ℝ} (hη : 0 < η)
    {p : MvPolynomial (Index n) ℂ} (hp : p ≠ 0) :
    ∃ b : MvPolynomial (Index n) ℂ, b ≠ 0 ∧ ∀ y : Index n → ℂ, eval y b ≠ 0 →
      (Nonempty (Fin ((2*n).choose n) ≃ {x // mapCoeff n (Complex.cosh η) x = y})) ∧
      ∀ x, mapCoeff n (Complex.cosh η) x = y → eval x p ≠ 0 := by
  classical
  have hfin := finite_coordinate_ring n hη
  obtain ⟨b,hb,h⟩ := regular_solutions n hη hp
  obtain ⟨c,hc,k⟩ := WeightedMap.generic_upper (coordinate (n := n) (Complex.cosh η))
  refine ⟨b*c,mul_ne_zero hb hc,fun y hy => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hy
  obtain ⟨⟨w,hi,hw⟩,hreg⟩ := h y hy.1
  refine ⟨?_,hreg⟩
  let e : Fin ((2*n).choose n) → {x // mapCoeff n (Complex.cosh η) x = y} :=
    fun a => ⟨w a,hw a⟩
  refine ⟨Equiv.ofBijective e ⟨fun _ _ he => hi (congrArg Subtype.val he),?_⟩⟩
  rintro ⟨x,hx⟩
  suffices x ∈ Set.range w by
    obtain ⟨a,ha⟩ := this
    exact ⟨a,Subtype.ext ha⟩
  by_contra hn
  apply Nat.not_succ_le_self ((2*n).choose n)
  rw [← generic_rank n hη] -- only the conclusion needs the degree conversion
  have he : ∀ a, mapCoeff n (Complex.cosh η) (Fin.cons (α := fun _ => Index n → ℂ) x w a) = y := by
    intro a
    cases a using Fin.cases with
    | zero => simpa using hx
    | succ i => simpa using hw i
  have hu := k y hy.2 _ (Fin.cons (α := fun _ => Index n → ℂ) x w) (Fin.cons_injective_iff.mpr ⟨hn,hi⟩)
    (fun i j => (coordinate_eval _ _ _).trans (congrFun (he i) j))
  exact (congrArg Nat.succ (generic_rank n hη)).le.trans hu

end XXZ.Step37.FcWronskian
