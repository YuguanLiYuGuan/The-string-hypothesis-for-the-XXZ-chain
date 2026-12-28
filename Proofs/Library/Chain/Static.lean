import Grades
import PathsDyson

/-! Zero jumps at arbitrary coupling, with the field and free ends. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original
open XXZ.AnnalsGibbs.Product Step61.Site.Fusion.Spin.Pass

private theorem integrate_two {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} (f : α → ℝ≥0∞) (a : Bool → α)
    (hd : a false ≠ a true) (hm : ∀ i, μ {a i} = 1)
    (hs : ∀ x, x ≠ a false → x ≠ a true → f x = 0) :
    (∫⁻ x, f x ∂μ) = ∑ i, f (a i) := by
  let p : Finset α := {a false, a true}
  have he : (p : Set α).indicator f = f := by
    funext x
    by_cases hx : x ∈ (p : Set α)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hs x (by rintro rfl; simp [p] at hx)
          (by rintro rfl; simp [p] at hx)]
  calc
    _ = ∫⁻ x in (p : Set α), f x ∂μ := by
      rw [← lintegral_indicator p.measurableSet, he]
    _ = _ := by rw [lintegral_finset]; simp [p,hd,hm,add_comm]

theorem zero_grade_empty (b Δ z : ℝ) (n : ℕ) (s : Triple) (h : s.2.1 ≠ empty) :
    grade b Δ z n 0 s = 0 := by
  cases n with
  | zero => simp [grade,rightWeight,h]
  | succ n =>
    have hp : ¬ width s ≤ 0 := by
      intro hw
      have he := weight_zero s.2.1
      change s.2.1.events.length ≤ 0 at hw
      simp [Nat.eq_zero_of_le_zero hw,h] at he
    rw [grade,ite_eq_right hp]

theorem zero_grade_base (b Δ z : ℝ) (n : ℕ) (i : Bool) :
    grade b Δ z (n+1) 0 (base i) =
      ∑ l, ENNReal.ofReal (rate b Δ z (base i) (base l)) * grade b Δ z n 0 (base l) := by
  rw [grade, show width (base i) = 0 from rfl, ite_eq_left le_rfl, Nat.sub_zero]
  refine integrate_two _ (fun l => (empty,l)) (by simp) mass_tail ?_
  rintro ⟨D, l⟩ h₁ h₂
  have hn : D ≠ empty := by
    rintro rfl
    cases l <;> simp_all
  rw [zero_grade_empty b Δ z n _ hn, mul_zero]

theorem zero_grade_start (b Δ z : ℝ) (n : ℕ) :
    pathGrade b Δ z n 0 =
      ENNReal.ofReal (Real.exp (-z * ((n+1 : ℕ) : ℝ) / 2)) *
      ∑ i, ENNReal.ofReal (leftWeight b z (base i)) * grade b Δ z n 0 (base i) := by
  unfold pathGrade
  congr 1
  refine integrate_two _ base (by simp [base]) mass_base ?_
  rintro ⟨A,B,l⟩ h₁ h₂
  by_cases hb : B = empty
  · have ha : A ≠ empty := by
      rintro rfl
      cases l <;> simp_all [base]
    simp [leftWeight,ha]
  · rw [zero_grade_empty _ _ _ _ _ hb,mul_zero]

def spin (i : Bool) : ℝ := if i then 1 else 0

theorem base_rate (b Δ z : ℝ) (i l : Bool) :
    rate b Δ z (base i) (base l) = Real.exp (z * spin l - b * Δ * (spin i - spin l)^2) := by
  rw [rate,ite_eq_left ⟨legal_base i,legal_base l⟩]
  cases i <;> cases l <;> simp [base,empty,interaction,atTime,through,total,spin]

def uncentred (b Δ z : ℝ) {L : ℕ} (x : Bits L) : ℝ :=
  diagonalEnergy b z Δ x + z * L / 2

theorem uncentred_cons (b Δ z : ℝ) {n : ℕ} (i l : Bool) (x : Bits n) :
    uncentred b Δ z (Fin.cons i (Fin.cons l x)) =
      z * spin i - b * Δ * (spin i - spin l)^2 + uncentred b Δ z (Fin.cons l x) := by
  let u : Bits (n+1) := Fin.cons l x
  let v : Bits (n+2) := Fin.cons i u
  have h (j : Fin (n+1)) : adjacentDiffSq v j.succ = adjacentDiffSq u j := by
    simp only [adjacentDiffSq,Fin.val_succ]
    split <;> split
    · rename_i h1 h2
      rw [show (⟨j.val+1+1,h1⟩ : Fin (n+2)) = (⟨j.val+1,h2⟩ : Fin (n+1)).succ from rfl]
      simp only [v,occupation,Fin.cons_succ]
    · omega
    · omega
    · rfl
  have h₀ : adjacentDiffSq v 0 = (spin i - spin l)^2 := by
    rw [adjacentDiffSq,dite_eq_left (by simp)]
    change (occupation v 0 - occupation v (Fin.succ 0))^2 = _
    simp [v,u,occupation,spin]
  change uncentred b Δ z v = _ + uncentred b Δ z u
  rw [uncentred,uncentred,diagonalEnergy,diagonalEnergy,Fin.sum_univ_succ (occupation v),
    Fin.sum_univ_succ (adjacentDiffSq v),h₀]
  simp only [h,show occupation v 0 = spin i from by simp [v,occupation,spin],
    show ∀ j, occupation v (Fin.succ j) = occupation u j from by intro j; simp [v,occupation],
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

private theorem zero_grade_sum (b Δ z : ℝ) (n : ℕ) (i : Bool) :
    ENNReal.ofReal (Real.exp (z * spin i)) * grade b Δ z n 0 (base i) =
      ∑ x : Bits n, ENNReal.ofReal (Real.exp (uncentred b Δ z (Fin.cons i x))) := by
  induction n generalizing i with
  | zero =>
    have h : grade b Δ z 0 0 (base i) = 1 := by
      rw [grade,ite_eq_left rfl,rightWeight,indicator_of_mem
         (show legal (base i) ∧ (base i).2.1 = empty from ⟨legal_base i,rfl⟩)]
      simp
    rw [h,mul_one,Fintype.sum_unique]
    congr 2
    simp only [uncentred,diagonalEnergy,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    cases i <;> simp [adjacentDiffSq,occupation,spin] <;> ring
  | succ n ih =>
    rw [zero_grade_base, Finset.mul_sum,
      ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [base_rate,← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
      show z * spin i + (z * spin l - b * Δ * (spin i - spin l)^2) =
        z * spin i - b * Δ * (spin i - spin l)^2 + z * spin l by ring,
      Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc,ih,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fin.consEquiv_apply,uncentred_cons, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]

theorem diagonal_matches (b Δ z : ℝ) (n : ℕ) :
    (pathGrade b Δ z n 0).toReal = hopTraceTerm b z Δ (n+1) 0 := by
  have h (i : Bool) : leftWeight b z (base i) = Real.exp (z * spin i) := by
    rw [leftWeight_base]; cases i <;> simp [spin]
  rw [zero_grade_start]
  simp_rw [h,zero_grade_sum]
  rw [← Fintype.sum_prod_type (f := fun a : Bool × Bits n =>
    ENNReal.ofReal (Real.exp (uncentred b Δ z (Fin.cons a.1 a.2))))]
  have he := Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool)
    (fun x => ENNReal.ofReal (Real.exp (uncentred b Δ z x)))
  simp only [Fin.consEquiv_apply] at he
  rw [he, Finset.mul_sum, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,hopTerm_zero,ite_eq_left rfl,uncentred]
  congr 1
  ring

end XXZ.AnnalsGibbs.Original
