import XXZ.PhaseThreeSeries

/-! Step 61 rank, §3. Homogeneous expressions in the generating function
coefficients. Prepending a positive exponent preserves this class and
raises the weight by exactly the exponent. -/
noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Alternant
abbrev Func := Finset ℝ → ℝ

inductive Hom : ℕ → Func → Prop
  | unit : Hom 0 (fun _ => 1)
  | zero (d : ℕ) : Hom d (fun _ => 0)
  | add {d : ℕ} {f g : Func} : Hom d f → Hom d g → Hom d (fun s => f s + g s)
  | scale {d : ℕ} {f : Func} (c : ℝ) : Hom d f → Hom d (fun s => c * f s)
  | step {d : ℕ} {f : Func} (i : ℕ) : Hom d f → Hom (i+d) (fun s => coef i s * f s)
  | congr {d : ℕ} {f g : Func} : Hom d f → (∀ s, 0 ∉ s → f s = g s) → Hom d g

theorem Hom.sum {d : ℕ} (b : Finset ℕ) {f : ℕ → Func} (hf : ∀ i ∈ b, Hom d (f i)) :
    Hom d (fun s => ∑ i ∈ b, f i s) := by
  induction b using Finset.induction_on with
  | empty => simpa using Hom.zero d
  | @insert i b hi ih =>
    simp only [sum_insert hi]
    exact .add (hf _ (mem_insert_self ..)) (ih (fun j hj => hf _ (mem_insert_of_mem hj)))

def prepend (k : ℕ) (f : Func) (s : Finset ℝ) : ℝ :=
  ∑ x ∈ s, (x^k * weight s x) * f (s.erase x)

theorem Hom.pre {d : ℕ} {f : Func} (hf : Hom d f) (k : ℕ) (hk : 0 < k) :
    Hom (k+d) (prepend k f) := by
  induction hf generalizing k with
  | unit =>
    refine Hom.congr (Hom.scale (1/2) (Hom.step k Hom.unit)) ?_
    intro s hs
    rw [coef_pos hk.ne' hs]
    unfold prepend
    simp only [mul_one]
    ring
  | zero d =>
    exact Hom.congr (Hom.zero _) (by intros; simp [prepend])
  | add _ _ ih ig =>
    exact Hom.congr (Hom.add (ih k hk) (ig k hk)) (by intros; simp [prepend,mul_add,sum_add_distrib])
  | scale c _ ih =>
    refine Hom.congr (Hom.scale c (ih k hk)) ?_
    intro s _
    simp only [prepend,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  | @step d f i _ ih =>
    have ht (j : ℕ) (hj : j ∈ range (i+1)) :
        Hom (k+(i+d)) (fun s => Alternant.scale j * (coef (i-j) s * prepend (k+j) f s)) := by
      have := mem_range.mp hj
      rw [show k+(i+d) = (i-j)+((k+j)+d) by omega]
      exact Hom.scale _ (Hom.step _ (ih _ (by omega)))
    refine Hom.congr (Hom.sum _ ht) ?_
    intro s _
    simp only [prepend, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [coef_erase i hx,sum_mul,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  | congr _ he ih =>
    refine Hom.congr (ih k hk) ?_
    intro s hs
    unfold prepend
    refine sum_congr rfl fun x _ => ?_
    rw [he (s.erase x) (fun hm => hs (mem_of_mem_erase hm))]

end XXZ.Step61.Fixed.Alternant

