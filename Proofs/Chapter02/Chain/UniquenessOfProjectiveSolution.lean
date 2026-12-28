import ProofLimitUnique
import StringsIX.SpinSelected

/-! Recover the companion polynomial by spin reversal on each
specified line and compare two solutions for its eigenvalue. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Complex StringsIX AnnalsGibbs AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1150000

variable {L M p s : ℕ} {per : Bool} {t b d : ℝ}
  {V : Frame L M} {f : Values L M} {q c : Coeff L M}

theorem angle_from_real (hs : 1 < s) (ht : (s:ℝ) * t = p * π) :
    I * (t:ℂ) = Terminal.angle p s := by
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have he : t = (p:ℝ) * π / s := (eq_div_iff hs').mpr ((mul_comm _ _).trans ht)
  rw [he,Terminal.angle,ofReal_div,ofReal_mul,ofReal_natCast,ofReal_natCast]
  ring

theorem unique_columns_tq (hM : M ≤ L) (hs : 1 < s) (hp : p.Coprime s)
    (ht : I * (t:ℂ) = Terminal.angle p s)
    (hn : Nonresonant per L p s t b d) (hf : Fixed per L M t b d V f q)
    (hne : ∀ i, c i ≠ 0)
    (hTQ : ∀ i, (Selection.equation per L M t b d (f i)).TQ
      ((Selection.equation per L M t b d (f i)).eval (c i))) :
    ∃ a : Sector L M → ℂ, (∀ i, a i ≠ 0) ∧ ∀ i, q i = a i • c i := by
  have hsum : L-M+M=L := Nat.sub_add_cancel hM
  have h (i : Sector L M) : ∃ a : ℂ, q i = a • c i := by
    have hw : (V i).ofLp ≠ 0 := fun e => V.orthonormal.ne_zero i (WithLp.ofLp_injective 2 e)
    have hq := (hf i).2.2.1
    have hc := hTQ i
    cases per
    · obtain ⟨a,ha⟩ := Reversal.dual_ends (List.nodup_finRange L) (fun j => List.mem_finRange j)
        hsum t b d (f := f i) hw (hf i).1
      simp only [Selection.equation,Bool.false_eq_true,ite_false] at hq hc
      rw [ht] at hq hc ha
      exact RegularLimit.open_unique hs hp hsum (τ := f i) (hn.ends ht)
        (Wronskian.coeff_ne ha) (hne i) ha.2.1 hc hq
    · have hk : Q.twist b ^ s ≠ (-1:ℂ)^(p*L) := by
        intro he
        apply hn
        rw [← he]
        exact div_self (pow_ne_zero _ (exp_ne_zero _))
      obtain ⟨a,ha⟩ := Reversal.dual_periodic (l := Energy.chain L)
        (List.nodup_reverse.mpr (List.nodup_finRange L)) (fun j => by simp [Energy.chain])
        hsum t b (f := f i) hw (hf i).1
      simp only [Selection.equation,ite_true] at hq hc
      rw [ht] at hq hc ha
      exact RegularLimit.periodic_unique hs hp hsum (τ := f i) (z := Q.twist b)
        (exp_ne_zero _) hk (Wronskian.coeff_ne ha) (hne i) ha.2.1 hc hq
  choose a ha using h
  refine ⟨a,fun i he => Wronskian.coeff_ne (hf i).2 ?_,ha⟩
  rw [ha i,he,zero_smul]

theorem unique_columns (hM : M ≤ L) (hs : 1 < s) (hp : p.Coprime s)
    (ht : I * (t:ℂ) = Terminal.angle p s)
    (hn : Nonresonant per L p s t b d) (hf : Fixed per L M t b d V f q)
    (hc : ∀ i, (Selection.equation per L M t b d (f i)).RealSolution (c i)) :
    ∃ a : Sector L M → ℂ, (∀ i, a i ≠ 0) ∧ ∀ i, q i = a i • c i :=
  unique_columns_tq hM hs hp ht hn hf (fun i => Wronskian.coeff_ne (hc i))
    (fun i => (hc i).2.1)

#print axioms angle_from_real
#print axioms unique_columns_tq
#print axioms unique_columns
end XXZ.Annals55.BetheFrame
end
