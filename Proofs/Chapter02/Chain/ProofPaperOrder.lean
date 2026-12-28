import ProofAttainPass
import Bridge.LinesAxis

/-! Conversion at homogeneous sites only. Keep the vector frame and
all Q coefficients fixed. Crossing reverses the list of sites,
interchanges the two boundary fields, and replaces u by −u−η. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.TBA.Bridge.LinesAxis (op_crossZ open_flipZ s_odd)
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Frame Values Coeff)
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L M : ℕ} {l : List (Fin L)} {z : ℂ} {t b d : ℝ}
  {V : Frame L M} {f : Values L M} {q : Coeff L M}

theorem reverse_action (hl : l.Nodup) (z : ℂ) (t b d : ℝ) (u : ℂ)
    (v : Sector L M → ℂ) :
    transfer false M l.reverse z 0 t b d u *ᵥ v =
      transfer false M l z 0 t d b (-u-I*t) *ᵥ v := by
  let w := fun j : Finset (Fin L) => if h : j.card = M then v ⟨j,h⟩ else 0
  have hw : (fun i : Sector L M => w i.val) = v := by
    funext i
    simp only [w,dite_eq_left i.property]
  simp only [transfer_zero,Bool.false_eq_true,ite_false,Limit.openTransfer]
  rw [← hw]
  funext i
  rw [Limit.op_restrict,Limit.op_restrict,op_crossZ hl]

private theorem swap_ends (L M : ℕ) (z : ℂ) (t b d : ℝ) (w : ℂ → ℂ) :
    Q.openEnds L M (Limit.s z) (Limit.c z) w (I*t) d b =
      Q.openEnds L M (Limit.s z) (Limit.c z) w (I*t) b d := by
  have he : Q.ends (Limit.s z) (Limit.c z) (I*t) d b =
      Q.ends (Limit.s z) (Limit.c z) (I*t) b d := funext fun _ => mul_comm _ _
  simp only [Q.openEnds,he]

theorem reverse_hom_list (hl : l.Nodup) (h : Hom false l z t d b V f q) :
    Hom false l.reverse z t b d V (fun i u => f i (-u-I*t)) q := by
  intro i
  obtain ⟨he,hq⟩ := h i
  constructor
  · intro u
    rw [reverse_action hl]
    exact he _
  · simp only [equation_zero,Bool.false_eq_true,ite_false] at hq ⊢
    rw [swap_ends L M z t b d] at hq
    exact open_flipZ (s_odd z) hq

/-- Paper order, with g₊ outside and g₋ inside, to Selection order. -/
theorem reverse_hom (h : Hom false (Energy.chain L) z t d b V f q) :
    Hom false (List.finRange L) z t b d V (fun i u => f i (-u-I*t)) q := by
  simpa only [Energy.chain,List.reverse_reverse] using
    reverse_hom_list (List.nodup_reverse.mpr (List.nodup_finRange L)) h

/-- The converse conversion is the same involution. -/
theorem paper_hom (h : Hom false (List.finRange L) z t b d V f q) :
    Hom false (Energy.chain L) z t d b V (fun i u => f i (-u-I*t)) q :=
  reverse_hom_list (List.nodup_finRange L) h

#print axioms reverse_action
#print axioms reverse_hom_list
#print axioms reverse_hom
#print axioms paper_hom
end XXZ.Annals55.BetheFrame
end
