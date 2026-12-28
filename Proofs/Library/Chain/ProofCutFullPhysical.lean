import ProofCutFullLocus

/-! Real perturbations at a fixed nonzero scaling parameter.
Every site and the angle have independently varying real coordinates. -/
noncomputable section
namespace XXZ.Annals55.Coordinate
open Complex Separate
open AnnalsGibbs.Q AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
set_option autoImplicit false
set_option maxHeartbeats 1250000

variable {L M : ℕ} {l : List (Fin L)}

private def localCentre (b : ℂ) (a : ℝ) (θ : Fin L → ℝ) : Option (Fin L) → ℂ
  | none => b * (I * a) / 2
  | some i => b * (θ i : ℂ)

private def localDirection (b : ℂ) : Option (Fin L) → ℂ
  | none => b * I / 2
  | some _ => b

private theorem direction_ne {b : ℂ} (hb : b ≠ 0) (i : Option (Fin L)) :
    localDirection b i ≠ 0 := by
  cases i
  · exact div_ne_zero (mul_ne_zero hb I_ne_zero) two_ne_zero
  · exact hb

private theorem shift_angle (b : ℂ) (a : ℝ) (θ : Fin L → ℝ) (u : Option (Fin L) → ℝ) :
    2 * (localCentre b a θ none + localDirection (L:=L) b none * (u none : ℂ)) =
      b * (I * ((a+u none : ℝ) : ℂ)) := by
  simp only [localCentre,localDirection,Complex.ofReal_add]
  ring

private theorem shift_sites (b : ℂ) (a : ℝ) (θ : Fin L → ℝ) (u : Option (Fin L) → ℝ) :
    (fun i => localCentre b a θ (some i) + localDirection b (some i) * (u (some i) : ℂ)) =
      b • (fun i => ((θ i + u (some i) : ℝ) : ℂ)) := by
  funext i
  simp only [localCentre,localDirection,Complex.ofReal_add,Pi.smul_apply,smul_eq_mul,mul_add]

theorem periodic_physical (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (b : ℂ) (hb : b ≠ 0) (a φ : ℝ) (θ : Fin L → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a' φ' : ℝ) (θ' : Fin L → ℝ) (w : Roots L M),
      |a'-a| < ε ∧ |φ'-φ| < ε ∧ (∀ i, |θ' i - θ i| < ε) ∧
      PerFull hl hall (b * (I*a'), b • (fun i => (θ' i : ℂ)), twist φ') w := by
  obtain ⟨p,hp⟩ := periodic_full_locus M hl hall
  obtain ⟨u,v,r,hu,hv,hr⟩ := (periodic_cut M hl hall).perturb_twist hp
    (localCentre b a θ, fun _ => twist φ) (localDirection b) (fun _ => -I)
    (fun _ => exp_ne_zero _) (direction_ne hb) (fun _ => neg_ne_zero.mpr I_ne_zero) hε
  refine ⟨a + u none,φ + v (),fun i => θ i + u (some i),fun s i => r ⟨s,i⟩,
    by simpa using hu none,by simpa using hv (),fun i => by simpa using hu (some i),?_⟩
  have ht : twist (φ + v ()) = twist φ * exp (-I * (v () : ℂ)) := by
    rw [twist,twist,Complex.ofReal_add,mul_add,exp_add]
  rw [ht,← shift_angle b a θ u,← shift_sites b a θ u]
  exact hr

theorem open_physical (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (b : ℂ) (hb : b ≠ 0) (a : ℝ) (p q : ℂ) (θ : Fin L → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a' d e : ℝ) (θ' : Fin L → ℝ) (w : Roots L M),
      |a'-a| < ε ∧ |d| < ε ∧ |e| < ε ∧ (∀ i, |θ' i - θ i| < ε) ∧
      OpFull hl hall (b * (I*a'), b • (fun i => (θ' i : ℂ)),
        (p + I*d)*b⁻¹, (q + I*e)*b⁻¹) w := by
  obtain ⟨w,hw⟩ := open_full_locus M hl hall
  obtain ⟨u,v,r,hu,hv,hr⟩ := (open_cut M hl hall).perturb hw
    (localCentre b a θ, fun j => if j then q*b⁻¹ else p*b⁻¹) (localDirection b)
    (fun _ => I*b⁻¹) (direction_ne hb) (fun _ => mul_ne_zero I_ne_zero (inv_ne_zero hb)) hε
  refine ⟨a + u none,v false,v true,fun i => θ i + u (some i),fun s i => r ⟨s,i⟩,
    by simpa using hu none,hv false,hv true,fun i => by simpa using hu (some i),?_⟩
  have shift (x : ℂ) (t : ℝ) : (x + I*t)*b⁻¹ = x*b⁻¹ + I*b⁻¹*t := by ring
  rw [shift p,shift q,← shift_angle b a θ u,← shift_sites b a θ u]
  exact hr

#print axioms periodic_physical
#print axioms open_physical
end XXZ.Annals55.Coordinate
end
