import StringsIX.ProjIXColumn
import StringsIX.ReturnIXNumber
import StringsIX.QtmCloseSupport

/-! The rotated eigenline stays in the sector of its normalizing
coordinate even at nonzero highest weight variation. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)

def number (i : Space c n) := i.1.val + numberDown i.2

theorem highest_weight (e : ℂ) (x y : Bool) (i j : Fin c.s)
    (h : i.val + x.toNat ≠ j.val + y.toNat) :
    c.highest (x,y) e i j = 0 := by
  have hh : (i.castSucc,x) ≠ (j.castSucc,y) := by
    intro he
    simp only [Prod.mk.injEq,Fin.castSucc_inj] at he
    exact h (by rw [he.1,he.2])
  by_cases hd : Spin.depth (M:=c.s) (i.castSucc,x) = 0
  · cases x <;> simp [Spin.depth] at hd
    · simp [highest,highestFull,highestRaw,hd]
      intro he hy
      exact (h (by rw [he,hy])).elim
    omega
  have hn : Spin.opposite (M:=c.s) (i.castSucc,x) ≠ (j.castSucc,y) := by
    intro he
    have ht := c.opposite_down i.castSucc x hd
    rw [he] at ht
    apply h
    cases x <;> cases y <;> simpa [Resonance.Model.down] using ht
  simp only [highest,highestFull,Matrix.submatrix_apply,Matrix.of_apply,
    highestRaw,ite_eq_right hh,ite_eq_right hn,mul_zero,add_zero]

theorem half_single (b : Variables n) (x y : Singlet.State n) (a d : Bool)
    (j k : Fin c.s) (h : j ≠ k ∨ d.toNat + numberDown x ≠ a.toNat + numberDown y) :
    half c b (fun u => (Pi.single (k,y) 1 : Vec c n) (j,u)) d a x = 0 := by
  by_cases hj : j = k
  · subst j
    let w : SpinAmplitudes (Sites n) := fun u => (Pi.single (k,y) 1 : Vec c n) (k,u)
    have he : restrictNumber (numberDown y) w = w := by
      funext u
      by_cases hu : u=y
      · simp [hu,restrictNumber]
      simp [restrictNumber,w,Pi.single_apply,hu]
    have hh := ordered_sector (weights c).s 1 (weights c).η
      (shifted (weights c) (ColumnTrace.shift (weights c) b) 1 0) (pairs n) w
      (numberDown y) a.toNat d.toNat x
    rw [he,ite_eq_right (h.resolve_left (by simp))] at hh
    unfold half
    exact congrArg (fun t => t / normPair c n) hh |>.trans (zero_div _)
  have he : (fun u => (Pi.single (k,y) 1 : Vec c n) (j,u)) = 0 := by
    funext u; simp [hj]
  rw [he]
  simpa using add_half c b d a 0 0 x 1

theorem column_block (z : ℝ) (p : Param n) (i j : Space c n) (h : number c i ≠ number c j) :
    columnM c z p i j = 0 := by
  obtain ⟨b,x⟩ := i
  obtain ⟨k,y⟩ := j
  change b.val + numberDown x ≠ k.val + numberDown y at h
  change joint c z p (Pi.single (k,y) 1) (b,x) = 0
  unfold joint
  refine sum_eq_zero fun j _ => sum_eq_zero fun a _ => sum_eq_zero fun d _ => ?_
  by_cases hi : b.val + a.toNat = j.val + d.toNat
  · have hf : j ≠ k ∨ d.toNat + numberDown x ≠ a.toNat + numberDown y := by
      by_cases hj : j = k
      · subst j; right; omega
      exact Or.inl hj
    rw [half_single c p.2 x y a d j k hf,mul_zero]
  rw [highest_weight c p.1 a d b j hi,mul_zero,zero_mul]

def inSector (w : Vec c n) : Vec c n := fun i => if number c i = n then w i else 0

theorem sector_stable (z : ℝ) (p : Param n) (w : Vec c n) :
    joint c z p (inSector c w) = inSector c (joint c z p w) := by
  rw [← column_vec,← column_vec]
  funext i
  simp only [Matrix.mulVec,dotProduct,inSector]
  by_cases hi : number c i = n
  · rw [ite_eq_left hi]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : number c j = n
    · rw [ite_eq_left hj]
    rw [column_block c z p i j (by omega),zero_mul,zero_mul]
  rw [ite_eq_right hi]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : number c j = n
  · rw [column_block c z p i j (by omega),zero_mul]
  rw [ite_eq_right hj,mul_zero]

theorem Branch.sector {c : Resonance.Model} {z : ℝ} (v : Branch c z n) :
    ∀ᶠ p in 𝓝 0, ∀ i, number c i ≠ n → v.line p i = 0 := by
  filter_upwards [v.selected] with p hp i hi
  have hn : number c (distinguished c n) = n := by
    change 0 + numberDown (canonical n) = n
    rw [canonical_down,zero_add]
  have he : joint c z p (inSector c (v.line p)) =
      joint c z p (v.line p) (distinguished c n) • inSector c (v.line p) := by
    rw [sector_stable]
    conv_lhs => rw [hp.eigen]
    funext j
    by_cases hj : number c j = n <;> simp [inSector,hj]
  have h := congrFun (hp.unique _ he) i
  simpa [inSector,hn,hi,hp.normalized] using h.symm

#print axioms column_block
#print axioms sector_stable
#print axioms Branch.sector
#print axioms highest_weight
#print axioms half_single
end XXZ.StringsIX.Highest
end
