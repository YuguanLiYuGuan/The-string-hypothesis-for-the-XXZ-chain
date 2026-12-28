import StringsIX.HighestIXChain

/-! Both traces at the ends of the height range. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}

def sector (w : Vec c n) : Prop := ∀ i, number c i ≠ n → w i = 0
def freeValue (u : Sites n → ℂ) := ((pairs n).map (fun i => sinh (u i))).prod

theorem bulk_sign (x : Bool) (f : Singlet.State n) :
    (-1:ℂ)^(c.p*spinCount x (pairs n) f) = c.phase^(numberDown f) := by
  rw [pow_mul]
  have ht := count_total (pairs n) f
  rw [pairs_length,count_complete (pairs n) (pairs_nodup n) mem_pairs] at ht
  cases x
  · have hh : c.phase ^ spinCount false (pairs n) f * c.phase ^ numberDown f = 1 := by
      rw [← pow_add,ht, pow_add,← mul_pow,c.phase_sq,one_pow]
    have h := congrArg (fun y => y*c.phase ^ numberDown f) hh
    rw [mul_assoc,← mul_pow,c.phase_sq,one_pow,mul_one,one_mul] at h
    exact h
  rw [count_complete (pairs n) (pairs_nodup n) mem_pairs]
  rfl

theorem close_at (hp : c.p.Coprime c.s) (e v : ℂ) (u : Sites n → ℂ)
    {w : Vec c n} (hw : sector c w) (i : Space c n) (x : Bool) :
    close c e v u w i c.s (height c x) =
      (-1:ℂ)^(c.p*n) * vacuum c e v x * freeValue u * w i := by
  have he (j : ℕ) :
      entry c e v (c.s-height c x) (height c x) j =
      if j=height c x then
        Matrix.diagonal (fun l : Fin c.s => c.phase^l.val * vacuum c e v x)
      else 0 := by
    cases x
    · exact top c hp e v j
    change entry c e v (c.s-c.s) c.s j = _
    rw [Nat.sub_self];exact bottom c hp e v j
  rw [close,sum_eq_single (height c x)]
  · rw [he,ite_eq_left rfl,sum_eq_single i.1]
    · rw [Matrix.diagonal_apply_eq,thermalStep,
        end_slot c u (pairs n) _ x i.2 rfl,bulk_sign]
      change c.phase^i.1.val * vacuum c e v x *
        (c.phase^(numberDown i.2) * freeValue u * w i) = _
      by_cases h : number c i = n
      · rw [pow_mul]
        change i.1.val+numberDown i.2 = n at h
        rw [← show ((-1:ℂ)^c.p)^(i.1.val+numberDown i.2)=((-1:ℂ)^c.p)^n from congrArg _ h,pow_add]
        unfold Resonance.Model.phase
        ring
      rw [hw i h,mul_zero,mul_zero,mul_zero]
    · intro l _ hl
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hl),zero_mul]
    simp
  · intro j _ hj
    simp [he,hj]
  intro h
  have : height c x < c.s+1 := by cases x <;> simp [height]
  exact (h (mem_range.mpr this)).elim

#print axioms bulk_sign
#print axioms close_at
end XXZ.StringsIX.Highest.Ends
end
