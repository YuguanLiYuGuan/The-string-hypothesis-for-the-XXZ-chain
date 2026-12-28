import XXZ.FcPermuteCycle
import XXZ.FcDirections
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Step 60, isotropic §3. Take the limit in the actual normalized
double row. Ordered shifts are lifted by the local inverse of sinh
from FcDirectionsCurve, so their site squares scale exactly. -/
noncomputable section
open Complex Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step37 Bethe

variable {L M : ℕ} {I : Type*} [DecidableEq I]

def R (i j : I) (u : ℂ) (w : SpinAmplitudes I) : SpinAmplitudes I :=
  fun x => if x i = x j then (u+1)*w x else u*w x + swapSpin i j w x

def row (i : I) (θ : I → ℂ) : List I → ℂ → SpinAmplitudes I → SpinAmplitudes I
  | [], _, w => w
  | b::bs, u, w => R i b (u-θ b) (row i θ bs u (R i b (u+θ b) w))

def transfer (M : ℕ) (θ : Fin L → ℂ) (u : ℂ) : Matrix (Sector L M) (Sector L M) ℂ :=
  fun s t => partialTrace
    (row none (Option.elim' 0 θ) ((List.ofFn (id : Fin L → Fin L)).map some) u)
    (basisAmplitude t) (sectorBits s)

def shifts (θ : Fin L → ℂ) (z : ℂ) (i : Fin L) := fcDirectionShift (z * θ i)

theorem shift_deriv : HasDerivAt fcDirectionShift 1 0 := by
  have ha := fcDirectionShift_analytic.differentiableAt.hasDerivAt
  have hh := (hasDerivAt_sinh _).comp 0 ha
  rw [fcDirectionShift_zero,cosh_zero,one_mul,
    show sinh ∘ fcDirectionShift = id from funext fcDirectionShift_sinh] at hh
  have he := hh.unique (hasDerivAt_id _)
  rwa [he] at ha

theorem shift {θ : Fin L → ℂ} (i : Fin L) : shifts θ 0 i = 0 ∧
    HasDerivAt (fun z => shifts θ z i) (θ i) 0 := by
  refine ⟨by simp [shifts,fcDirectionShift_zero],?_⟩
  have h := (hasDerivAt_id' (0:ℂ)).mul_const (θ i)
  have he := shift_deriv.comp_of_eq 0 h (zero_mul (θ i)).symm
  rw [one_mul,one_mul] at he
  exact he

theorem sinh_linear {f : ℂ → ℂ} {a : ℂ} (h : HasDerivAt f a 0) (h0 : f 0 = 0) :
    Tendsto (fun z => sinh (f z) / z) (𝓝[≠] (0:ℂ)) (𝓝 a) := by
  have ht := (hasDerivAt_sinh _).comp 0 h
  rw [h0,cosh_zero,one_mul] at ht
  apply ht.tendsto_slope.congr'
  filter_upwards with z
  rw [slope_def_field,Function.comp_apply,Function.comp_apply,h0,sinh_zero,sub_zero,sub_zero]

theorem sinh_ratio {f : ℂ → ℂ} {a : ℂ} (h : HasDerivAt f a 0) (h0 : f 0 = 0) :
    Tendsto (fun z => sinh (f z) / sinh z) (𝓝[≠] (0:ℂ)) (𝓝 a) := by
  have ht := (sinh_linear h h0).div (sinh_linear (hasDerivAt_id' _) rfl) one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact div_div_div_cancel_right₀ (show z ≠ (0:ℂ) from hz) _ _

theorem sinh_regular : ∀ᶠ z in 𝓝[≠] (0:ℂ), sinh z ≠ 0 := by
  filter_upwards [(sinh_linear (hasDerivAt_id' _) rfl).eventually_ne one_ne_zero] with z hz h
  exact hz (by simp [h])

theorem R_limit {f : ℂ → ℂ} {a : ℂ} (i j : I)
    {w : ℂ → SpinAmplitudes I} {v : SpinAmplitudes I}
    (hf : HasDerivAt f a 0) (h0 : f 0 = 0)
    (hw : ∀ x, Tendsto (fun z => w z x) (𝓝[≠] (0:ℂ)) (𝓝 (v x))) (x : I → Bool) :
    Tendsto (fun z => localR i j z (f z) (w z) x) (𝓝[≠] (0:ℂ)) (𝓝 (R i j a v x)) := by
  by_cases h : x i = x j
  · simp only [localR,R,ite_eq_left h]
    exact (sinh_ratio (hf.add (hasDerivAt_id' _)) (by simp [h0])).mul (hw x)
  simp only [localR,R,ite_eq_right h,swapSpin]
  exact ((sinh_ratio hf h0).mul (hw x)).add (hw _)

theorem row_limit {δ : ℂ → I → ℂ} {θ : I → ℂ} {f : ℂ → ℂ} {a : ℂ}
    (i : I) (bs : List I) {w : ℂ → SpinAmplitudes I} {v : SpinAmplitudes I}
    (hd : ∀ j, δ 0 j = 0 ∧ HasDerivAt (fun z => δ z j) (θ j) 0)
    (hf : HasDerivAt f a 0) (h0 : f 0 = 0)
    (hw : ∀ x, Tendsto (fun z => w z x) (𝓝[≠] (0:ℂ)) (𝓝 (v x))) (x : I → Bool) :
    Tendsto (fun z => inhomogeneousSpinRow i z (δ z) bs (f z) (w z) x)
      (𝓝[≠] (0:ℂ)) (𝓝 (row i θ bs a v x)) := by
  induction bs generalizing w v x with
  | nil => exact hw x
  | cons j bs ih =>
    exact R_limit i j (hf.sub (hd j).2) (by simp [h0,(hd j).1])
      (fun y => ih (fun u => R_limit i j (hf.add (hd j).2)
        (by simp [h0,(hd j).1]) hw u) y) x

theorem transfer_limit (M : ℕ) {δ : ℂ → Fin L → ℂ} {θ : Fin L → ℂ}
    (hd : ∀ j, δ 0 j = 0 ∧ HasDerivAt (fun z => δ z j) (θ j) 0) (u : ℂ) :
    Tendsto (fun z => inhomogeneousSectorTransfer L M z (δ z) (z*u))
      (𝓝[≠] (0:ℂ)) (𝓝 (transfer M θ u)) := by
  apply tendsto_pi_nhds.mpr
  intro s
  apply tendsto_pi_nhds.mpr
  intro t
  have h (j : Option (Fin L)) : Option.elim' 0 (δ 0) j = 0 ∧
      HasDerivAt (fun z => Option.elim' 0 (δ z) j) (Option.elim' 0 θ j) 0 := by
    cases j with
    | none => exact ⟨rfl,hasDerivAt_const _ _⟩
    | some j => exact hd j
  have hu : HasDerivAt (fun z : ℂ => z*u) u 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).mul_const u
  let bs := (List.ofFn (id : Fin L → Fin L)).map some
  have term (b : Bool) := row_limit none bs (δ:=fun z => Option.elim' 0 (δ z))
    (θ:=Option.elim' 0 θ) h hu (zero_mul u)
    (w:=fun _ => auxKet b (basisAmplitude t)) (v:=auxKet b (basisAmplitude t))
    (fun _ => tendsto_const_nhds) (addAux b (sectorBits s))
  exact (term false).add (term true)

theorem scaled_limit (M : ℕ) (θ : Fin L → ℂ) (u : ℂ) :
    Tendsto (fun z => inhomogeneousSectorTransfer L M z (shifts θ z) (z*u))
      (𝓝[≠] (0:ℂ)) (𝓝 (transfer M θ u)) :=
  transfer_limit M shift u

end XXZ.Step61.Site.XXX

end

