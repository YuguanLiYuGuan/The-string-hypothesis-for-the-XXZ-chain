import ProofAttainPass
import ProofAlignBranch

/-! At scale one the matrix and the coefficient basis are exactly those
of the physical angle selection, with opposite list order for open ends. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex Filter
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Frame Values Coeff normalize)
open scoped Topology ComplexConjugate
set_option maxHeartbeats 950000

variable {L M : ℕ} {l : List (Fin L)} {hl : l.Nodup} {hall : ∀ i, i ∈ l}
  {per : Bool} {z : ℂ} {t b d : ℝ} {V : Frame L M} {q : Coeff L M}

open AnnalsGibbs.Inversion.Reorder.Fusion
def order (per : Bool) (L : ℕ) : List (Fin L) :=
  if per then Energy.chain L else List.finRange L

theorem noDup (per : Bool) (L : ℕ) : (order per L).Nodup := by
  cases per <;> simp [order,Energy.chain,List.nodup_finRange]

theorem memOrder (per : Bool) (L : ℕ) : ∀ i, i ∈ order per L := by
  cases per <;> simp [order,Energy.chain]

theorem s_one : Limit.s 1 = sinh := by
  funext u
  rw [Limit.s_ne one_ne_zero,inv_one,one_mul,one_mul]

theorem hom_one {f : Values L M} :
    Hom per (order per L) 1 t b d V f q ↔ Selection.Fixed per L M t b d V f q := by
  have he (u : ℂ) : transfer per M (order per L) 1 0 t b d u =
      Selection.transfer per L M t b d u := by
    cases per
    · simp only [transfer,Selection.transfer,Bool.false_eq_true,ite_false,order,
        SiteAdjoint.Scale.op_scale one_ne_zero,inv_one,one_mul,one_smul,one_pow,mul_one,
        Limit.ratio,Open.ratio,s_one]
    · simp only [transfer,Selection.transfer,ite_true,order,SiteAdjoint.Scale.per_scale one_ne_zero,
        inv_one,one_mul,one_smul,one_pow]
  have hc : Limit.c 1 = cosh := by funext u; simp [Limit.c]
  simp only [Hom,he,equation_zero,s_one,hc,Selection.Fixed,Selection.equation]

def PaperAttain (per : Bool) (z : ℂ) (t b d : ℝ) (V : Frame L M) (q : Coeff L M) : Prop :=
  Attain per (noDup true L) (memOrder true L) z t (if per then b else d) (if per then d else b) V q

abbrev Achieved (per : Bool) (t b d : ℝ) (V : Frame L M) (q : Coeff L M) :=
  PaperAttain per 1 t b d V q

theorem PaperAttain.rescale (h : PaperAttain per z t b d V q)
    (a : Sector L M → ℂ) (ha : ∀ i, a i ≠ 0) :
    PaperAttain per z t b d V (fun i => a i • q i) := Attain.rescale h a ha

theorem PaperAttain.limit {T B D : ℕ → ℝ} {F : ℕ → Frame L M} {Q : ℕ → Coeff L M}
    (h : ∀ n, PaperAttain per z (T n) (B n) (D n) (F n) (Q n))
    (ht : Tendsto T atTop (𝓝 t)) (hb : Tendsto B atTop (𝓝 b)) (hd : Tendsto D atTop (𝓝 d))
    (hv : ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (V i)))
    (hq : ∀ i, Tendsto (fun n => Q n i) atTop (𝓝 (q i))) :
    PaperAttain per z t b d V q := by
  cases per
  · exact Attain.limit (F:=F) (Q:=Q) (T:=T) (B:=D) (D:=B) h ht hd hb hv hq
  · exact Attain.limit (F:=F) (Q:=Q) (T:=T) (B:=B) (D:=D) h ht hb hd hv hq

#print axioms PaperAttain.limit
#print axioms PaperAttain.rescale

#print axioms hom_one
end XXZ.Annals55.BetheFrame
end
