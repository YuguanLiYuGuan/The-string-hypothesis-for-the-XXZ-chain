import StringsIX.HighestIXTotal
import ReadHighRestriction
import Bridge.StepsColMatrix

/-! Thermal columns with the varying highest weight site at the right end. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose
open AnnalsGibbs.TBA.Bridge.Steps (ordered_sum)
set_option maxHeartbeats 950000
variable (c : Resonance.Model) {n : ℕ}

theorem step_charge (e v : ℂ) (x y : Bool) (i l : Fin c.s)
    (h : step c e v x y i l ≠ 0) : i.val + x.toNat = l.val + y.toNat := by
  by_cases hx : x = y
  · subst y
    rw [same] at h
    have he : i = l := by by_contra ht; exact h (ite_eq_right ht)
    rw [he]
  · have hy : y = !x := by cases x <;> cases y <;> simp_all
    rw [hy,flip] at h
    have he : (levels c x i).val = (levels c x l).val + 1 := by
      by_contra ht
      exact h (ite_eq_right ht)
    rw [hy]
    cases x <;> simp [levels,Fin.rev] at he ⊢ <;> omega

theorem word_charge (e v : ℂ) (xs : List Bool) (j : ℕ) (i l : Fin c.s)
    (h : word c e false xs v j i l ≠ 0) :
    i.val + xs.count true = l.val + j := by
  induction xs generalizing v j i with
  | nil =>
    change (if j=0 then (1 : Mat c.s) else 0) i l ≠ 0 at h
    by_cases hj : j = 0
    · simp [hj,Matrix.one_apply] at h
      simp [hj,h]
    · simp [hj] at h
  | cons x xs ih =>
    rw [word_cons,act,Matrix.add_apply] at h
    have one (y : Bool) (k : ℕ) (hk : k + y.toNat = j)
        (ht : (step c e v x y * word c e false xs (v+c.eta 0) k) i l ≠ 0) :
        i.val + (x::xs).count true = l.val + j := by
      rw [Matrix.mul_apply] at ht
      obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
      have hs := step_charge c e v x y i r (left_ne_zero_of_mul hr)
      have hw := ih (v+c.eta 0) k r (right_ne_zero_of_mul hr)
      cases x <;> simp at hs ⊢ <;> omega
    by_cases ha : (step c e v x false * word c e false xs (v+c.eta 0) j) i l = 0
    · rw [ha,zero_add] at h
      by_cases hj : j=0
      · simp [hj] at h
      rw [ite_eq_right hj] at h
      exact one true (j-1) (by simp; omega) h
    exact one false j rfl ha

theorem entry_charge (e v : ℂ) (a b j : ℕ) (i l : Fin c.s)
    (h : entry c e v a b j i l ≠ 0) : i.val + b = l.val + j := by
  have hz : (List.replicate a false).count true = 0 := List.count_eq_zero_of_not_mem (by simp)
  simpa [basis,hz] using word_charge c e v (basis a b) j i l h

/-- D_z acts on the height coordinate alone. -/
def heightScale (z : ℝ) (w : Vec c n) : Vec c n :=
  fun i => exp (z:ℂ)^i.1.val * w i

theorem height_inverse (z : ℝ) (w : Vec c n) :
    heightScale c z (heightScale c (-z) w) = w := by
  funext i
  simp [heightScale,exp_neg,exp_ne_zero]

/-- Extra site first. For initial auxiliary height j its output k is
fed into the ordinary ordered column. The trace closes at j. -/
def extraFirst (e v : ℂ) (u : Sites n → ℂ) (w : Vec c n) (i : Space c n)
    (z : ℝ) (m : ℕ) : ℂ :=
  twist z m * ∑ j ∈ range (m+1), exp (z:ℂ)^j *
    ordered sinh m (c.eta 0) u (pairs n)
      (fun k x => ∑ l : Fin c.s, entry c e v (m-k) k j i.1 l * w (l,x)) j i.2

theorem extraFirst_expand (e v : ℂ) (u : Sites n → ℂ) (w : Vec c n) (i : Space c n)
    (z : ℝ) (m : ℕ) :
    extraFirst c e v u w i z m =
      twist z m * ∑ j ∈ range (m+1), exp (z:ℂ)^j *
        ∑ k ∈ range (m+1), ∑ l : Fin c.s,
          entry c e v (m-k) k j i.1 l * thermalStep c m k u w l j i.2 := by
  unfold extraFirst
  congr 1
  refine sum_congr rfl fun j hj => congrArg (_ * ·) ?_
  let a (t : ℕ × Fin c.s) := entry c e v (m-t.1) t.1 j i.1 t.2
  let b (t : ℕ × Fin c.s) := Spin.slot t.1 (fun x => w (t.2,x))
  rw [← Finset.sum_product']
  refine Eq.trans ?_ (ordered_sum (f:=sinh) (M:=m) (η:=c.eta 0)
    ((range (m+1)) ×ˢ (univ : Finset (Fin c.s))) a b u (pairs n) j i.2)
  apply AnnalsGibbs.TBA.Bridge.Steps.ordered_congr _ u (pairs n) j
    (Nat.le_of_lt_succ (mem_range.mp hj)) i.2
  intro k hk x
  rw [Finset.sum_product]
  simp [a,b,Spin.slot,mul_ite,Finset.sum_ite_irrel, Nat.lt_succ_of_le hk]

theorem thermal_height (z : ℝ) (m k : ℕ) (u : Sites n → ℂ) (w : Vec c n)
    (l : Fin c.s) (j : ℕ) (x : Sites n → Bool) :
    thermalStep c m k u (heightScale c z w) l j x =
      exp (z:ℂ)^l.val * thermalStep c m k u w l j x := by
  unfold thermalStep
  rw [← AnnalsGibbs.TBA.Bridge.Steps.ordered_smul]
  congr 1
  funext t y
  simp [Spin.slot,heightScale,mul_ite]

theorem height_intertwine (e v : ℂ) (u : Sites n → ℂ) (w : Vec c n)
    (z : ℝ) (m : ℕ) :
    (fun i => extraFirst c e v u (heightScale c z w) i z m) =
      heightScale c z (fun i => raw c e v u w i z m) := by
  funext i
  rw [extraFirst_expand,heightScale,raw,mul_left_comm]
  congr 1
  simp only [close,Finset.mul_sum,thermal_height]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  by_cases he : entry c e v (m-k) k j i.1 l = 0
  · simp [he]
  have hc := entry_charge c e v (m-k) k j i.1 l he
  have hp : exp (z:ℂ)^i.1.val * exp (z:ℂ)^k = exp (z:ℂ)^l.val * exp (z:ℂ)^j := by
    rw [← pow_add,← pow_add,hc]
  linear_combination -entry c e v (m-k) k j i.1 l * thermalStep c m k u w l j i.2 * hp

/-- Equality on every vector, without a sector or spectral restriction. -/
theorem extraFirst_similarity (e v : ℂ) (u : Sites n → ℂ) (w : Vec c n)
    (z : ℝ) (m : ℕ) :
    (fun i => extraFirst c e v u w i z m) =
      heightScale c z (fun i => raw c e v u (heightScale c (-z) w) i z m) := by
  rw [← height_intertwine,height_inverse]

theorem extraFirst_eigen (e v : ℂ) (u : Sites n → ℂ) (w : Vec c n) (z : ℝ) (m : ℕ)
    (a : ℂ) (h : (fun i => raw c e v u w i z m) = a • w) :
    (fun i => extraFirst c e v u (heightScale c z w) i z m) = a • heightScale c z w := by
  rw [height_intertwine,h]
  funext i
  simp only [heightScale,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms entry_charge
#print axioms extraFirst_expand
#print axioms height_intertwine
#print axioms extraFirst_similarity
#print axioms extraFirst_eigen
end XXZ.StringsIX.Highest.Ends
end
