import StringsIX.QtmCloseSupport

/-! Restrict a block of consecutive expanded spins to coefficients
which depend only on their number of down spins. The unexpanded
operator is the original L gate acting on the common trace spin.
At each step use the existing symmetric fusion identity. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
namespace Expansion
open Function
variable {ι : Type} [DecidableEq ι] {l : List ι} {i : ι}
variable {x : ι → Bool} {e : Aux ι} {f : Aux Unit} {η u : ℂ} {v : ι → ℂ}

def down (l : List ι) (x : ι → Bool) := (l.map fun j => (x j).toNat).sum

omit [DecidableEq ι] in
theorem down_append (l : List ι) (i : ι) (x : ι → Bool) :
    down (l++[i]) x = down l x + (x i).toNat := by simp [down]

omit [DecidableEq ι] in
theorem down_le (l : List ι) (x : ι → Bool) : down l x ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    change (x i).toNat + down l x ≤ l.length+1
    cases x i <;> simp <;> omega

omit [DecidableEq ι] in
theorem down_count (l : List ι) (x : ι → Bool) : down l x = spinCount true l x := by
  unfold down spinCount
  apply congrArg List.sum
  exact List.map_congr_left fun j _ => by cases x j <;> rfl

theorem down_update (hi : i ∉ l) (x : ι → Bool) (b : Bool) :
    down l (update x i b) = down l x := by
  unfold down
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have hij : j ≠ i := fun he => hi (he ▸ hj)
  rw [update_of_ne hij]

def Outside (l : List ι) (x y : ι → Bool) := ∀ j, j ∉ l → y j = x j
def Symmetric (l : List ι) (x : ι → Bool) (e : Aux ι) (f : Aux Unit) :=
  ∀ y, Outside l x y → ∀ b : Bool, e b.toNat y = f (down l y) (fun _ => b)

theorem fresh_site (η v : ℂ) (i : ι) (e : Aux ι) (b : Bool) (y : ι → Bool) :
    localAction sinh 1 η v i e b.toNat y =
      if b = y i then sinh (v+η)*e b.toNat y else
        sinh v*e b.toNat y + sinh η*e (y i).toNat (update y i b) := by
  cases b <;> cases hx : y i <;> simp [localAction,hx]

theorem unit_update (r b : Bool) :
    update (fun _ : Unit => b) () r = fun _ => r := by
  funext t
  cases t
  simp

theorem Symmetric.peel (h : Symmetric (l++[i]) x e f) (hi : i ∉ l) (η v : ℂ) :
    Symmetric l x (localAction sinh 1 η v i e) (fresh η v () (inc f) (x i)) := by
  intro y hy b
  have hy' : Outside (l++[i]) x y := fun j hj => hy j (by simp at hj; exact hj.1)
  have hu : Outside (l++[i]) x (update y i b) := by
    intro j hj
    simp at hj
    rw [update_of_ne hj.2,hy j hj.1]
  rw [fresh_site,h y hy' b,h (update y i b) hu (y i),down_append,down_append,
    down_update hi,update_self,hy i hi,fresh,unit_update]
  rfl

theorem singleton (h : Symmetric [i] x e f) (η v : ℂ) (b : Bool) :
    localAction sinh 1 η v i e b.toNat x = gate 1 η v () f (down [i] x) (fun _ => b) := by
  have hh := Symmetric.peel (l:=[]) h (by simp) η v x (fun _ _ => rfl) b
  rw [hh]
  cases b <;> cases hx : x i <;> simp [fresh,gate,inc,hx,down,unit_update]

def Spaced (η u : ℂ) (v : ι → ℂ) (l : List ι) :=
  ∀ p i q, l = p++i::q → v i = u+p.length*η

omit [DecidableEq ι] in
theorem Spaced.before (h : Spaced η u v (l++[i])) : Spaced η u v l := by
  intro p j q he
  exact h p j (q++[i]) (by simp [he,List.append_assoc])

def scalar (η u : ℂ) (m : ℕ) := ∏ k ∈ range (m-1), Spin.S η u (k+1)

theorem scalar_next (η u : ℂ) {m : ℕ} (hm : 0 < m) :
    scalar η u (m+1) = scalar η u m * Spin.S η u m := by
  cases m with
  | zero => omega
  | succ k => simp only [scalar,Nat.add_sub_cancel,Finset.prod_range_succ]

theorem ordered_append (η : ℂ) (v : ι → ℂ) (l a : List ι) (e : Aux ι) :
    ordered sinh 1 η v (l++a) e = ordered sinh 1 η v l (ordered sinh 1 η v a e) := by
  simp only [ordered,List.foldr_append]

theorem fuse (hn : l.Nodup) (hl : 0 < l.length) (hv : Spaced η u v l)
    (h : Symmetric l x e f) (b : Bool) :
    ordered sinh 1 η v l e b.toNat x =
      scalar η u l.length * gate l.length η u () f (down l x) (fun _ => b) := by
  induction l using List.reverseRecOn generalizing f e with
  | nil => simp at hl
  | append_singleton l i ih =>
    have hi := hv l i [] rfl
    by_cases h0 : l = []
    · subst l
      simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero] at hi
      change localAction sinh 1 η (v i) i e b.toNat x =
        scalar η u 1 * gate 1 η u () f (down [i] x) (fun _ => b)
      rw [hi,singleton h]
      simp [scalar]
    obtain ⟨hn',_,hd⟩ := List.nodup_append'.mp hn
    have hne : i ∉ l := fun he => hd he (by simp)
    have hpos := List.length_pos_iff.mpr h0
    have hp := h.peel hne η (u+l.length*η)
    have he := ih hn' hpos hv.before hp
    rw [ordered_append,show ordered sinh 1 η v [i] e = localAction sinh 1 η (v i) i e from rfl,
      hi,he,List.length_append,List.length_singleton,scalar_next η u hpos,down_append]
    change scalar η u l.length * joint l.length η u () (inc f) (x i)
      (down l x) (fun _ => b) = _
    rw [Spin.symmetric η u () f (x i) (down_le l x),mul_assoc]
    rfl

end Expansion
#print axioms XXZ.StringsIX.QtmClose.Expansion.Symmetric.peel
#print axioms XXZ.StringsIX.QtmClose.Expansion.singleton
#print axioms XXZ.StringsIX.QtmClose.Expansion.fuse
end XXZ.StringsIX.QtmClose
end
