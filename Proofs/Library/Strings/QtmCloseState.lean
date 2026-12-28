import StringsIX.QtmClosePass

/-! Evaluate the product of all pairs on the tensor of scalar
vectors at zero displacement. Divide by the pair factors G only
on the locus where they are nonzero. The eigenvalue of the
normalized product is exactly the sum of its two twist weights. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
namespace Expansion
variable {n : ℕ} (d : Fin n → ℕ)

def parameter (η : ℂ) (ζ : Variables n) (i : Fin n) :=
  (ζ i-((d i+1:ℕ):ℂ)*η)/2

theorem first_argument (η : ℂ) (ζ δ : Variables n) (i : Fin n) :
    origin (multiplicity d) η (centers η ζ δ) 0 (i,false) =
      parameter d η ζ i + η + δ i / 4 := by
  simp [origin,multiplicity,centers,parameter]
  ring

theorem second_argument (η : ℂ) (ζ δ : Variables n) (i : Fin n) :
    origin (multiplicity d) η (centers η ζ δ) 0 (i,true) =
      parameter d η ζ i - δ i / 4 := by
  simp [origin,multiplicity,centers,parameter]
  ring

def G (η : ℂ) (ζ : Variables n) (i : Fin n) :=
  Pair.G (d i) η (parameter d η ζ i)

def denominator (η : ℂ) (ζ : Variables n) := ∏ i, G d η ζ i

theorem G_eq (α : Angle) (ζ : Variables n) (i : Fin n) :
    G d α.η ζ i = gFactor (Q.hyperbolic α.t) (d i+1) (-ζ i) := by
  rw [G,Pair.G,Spin.S,parameter,gFactor,neg_neg,phi,phi]
  change sinh _ * sinh _ = sinh ((ζ i+((d i+1:ℕ):ℂ)*α.η)/2) *
    sinh ((ζ i-((d i+1:ℕ):ℂ)*α.η)/2)
  rw [mul_comm,show (ζ i-((d i+1:ℕ):ℂ)*α.η)/2 + ((d i+1:ℕ):ℂ)*α.η =
    (ζ i+((d i+1:ℕ):ℂ)*α.η)/2 by ring]

theorem denominator_ne (α : Angle) {ζ : Variables n}
    (hg : ∀ i, Good (Q.hyperbolic α.t) (d i+1) (-ζ i)) :
    denominator d α.η ζ ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [G_eq]
  exact mul_ne_zero (hg i).1 (hg i).2

theorem all_sing {η : ℂ} (h : ∀ i, Pair.Regular (d i) η) (ζ : Variables n)
    (l : List (Fin n)) (e : Bool → ℂ) :
    product (multiplicity d) η (origin (multiplicity d) η (centers η ζ 0) 0)
      (l.product [false,true]) (fun r x => e r * tensor d η x) =
        fun r x => ((l.map (G d η ζ)).prod * e r) * tensor d η x := by
  induction l with
  | nil =>
    funext r x
    change e r * tensor d η x = (1*e r)*tensor d η x
    rw [one_mul]
  | cons i l ih =>
    let u := origin (multiplicity d) η (centers η ζ 0) 0
    change gateAt (multiplicity d) η (u (i,false)) (i,false)
      (gateAt (multiplicity d) η (u (i,true)) (i,true)
        (product (multiplicity d) η u (l.product [false,true]) _)) = _
    have hf : u (i,false) = parameter d η ζ i + η := by
      unfold u
      rw [first_argument]
      simp
    have ht : u (i,true) = parameter d η ζ i := by
      unfold u
      rw [second_argument]
      simp
    unfold u at hf ht ⊢
    rw [hf,ht,ih]
    funext r x
    rw [pair_sing d i (h i)]
    simp only [List.map_cons,List.prod_cons,G]
    ring

theorem trace_sing {η : ℂ} (h : ∀ i, Pair.Regular (d i) η) (ζ : Variables n)
    (b : Bool) (x : Config (multiplicity d)) :
    product (multiplicity d) η (origin (multiplicity d) η (centers η ζ 0) 0)
      (pairs n) (entry (multiplicity d) b (tensor d η)) b x =
      denominator d η ζ * tensor d η x := by
  let e := fun r => if r=b then (1:ℂ) else 0
  have he : entry (multiplicity d) b (tensor d η) = fun r y => e r * tensor d η y := by
    funext r y
    by_cases hr : r=b <;> simp [entry,e,hr]
  have hu : (List.finRange n).toFinset = univ := by ext; simp
  rw [he,pairs,all_sing d h ζ (List.finRange n) e,
    ← List.prod_toFinset _ (List.nodup_finRange n),hu]
  simp [denominator,e]

def character (z : ℝ) := 2 * cosh ((z:ℂ)/2)

theorem twist_character (z : ℝ) : twist z 1 * (1+exp z) = character z := by
  rw [twist,Nat.cast_one,mul_one,mul_add,mul_one,← Complex.exp_add,
    show -(z:ℂ)/2+(z:ℂ) = (z:ℂ)/2 by ring,neg_div,character,Complex.cosh]
  ring

theorem character_ne (z : ℝ) : character z ≠ 0 := by
  have hz : 1+exp z ≠ 0 := by
    rw [←ofReal_exp,←ofReal_one,←ofReal_add]
    exact ofReal_ne_zero.mpr (by positivity)
  rw [←twist_character]
  exact mul_ne_zero (exp_ne_zero _) hz

theorem matrix_zero {η : ℂ} (h : ∀ i, Pair.Regular (d i) η) (z : ℝ) (ζ : Variables n) :
    matrix d η z ζ 0 (tensor d η) =
      (character z * denominator d η ζ) • tensor d η := by
  funext x
  rw [matrix,raw,trace_sing d h,trace_sing d h,Pi.smul_apply,smul_eq_mul,←twist_character]
  ring

def W (η : ℂ) (z : ℝ) (ζ δ : Variables n) (w : Vector (multiplicity d)) :=
  (denominator d η ζ)⁻¹ • matrix d η z ζ δ w

theorem W_zero {η : ℂ} (h : ∀ i, Pair.Regular (d i) η) (z : ℝ) {ζ : Variables n}
    (hg : denominator d η ζ ≠ 0) :
    W d η z ζ 0 (tensor d η) = character z • tensor d η := by
  rw [W,matrix_zero d h,smul_smul,mul_comm (character z),←mul_assoc,inv_mul_cancel₀ hg,one_mul]

end Expansion
#print axioms XXZ.StringsIX.QtmClose.Expansion.first_argument
#print axioms XXZ.StringsIX.QtmClose.Expansion.second_argument
#print axioms XXZ.StringsIX.QtmClose.Expansion.G_eq
#print axioms XXZ.StringsIX.QtmClose.Expansion.all_sing
#print axioms XXZ.StringsIX.QtmClose.Expansion.trace_sing
#print axioms XXZ.StringsIX.QtmClose.Expansion.matrix_zero
#print axioms XXZ.StringsIX.QtmClose.Expansion.W_zero
end XXZ.StringsIX.QtmClose
end
