import Mathlib.Algebra.Group.Commute.Basic

/-! Step65_station §2.1 and manuscript/finite, the two signed
permutations in (9). Number the generators from the reflecting end:
r 0 changes the sign of the last site, r j exchanges the sites
at distances j and j−1. The equations are the Coxeter relations
of type B. Products act from right to left. -/
noncomputable section
namespace XXZ.Step61.Site.Station.Signed

variable {G : Type} [Group G] {L : ℕ} {r : ℕ → G}

structure Relations (L : ℕ) (r : ℕ → G) : Prop where
  square : ∀ i, r i * r i = 1
  far : ∀ i j, i+1 < j → Commute (r i) (r j)
  braid : ∀ i, 0 < i → i+1 < L →
    r i * r (i+1) * r i = r (i+1) * r i * r (i+1)
  reflect : 1 < L → r 0 * r 1 * r 0 * r 1 = r 1 * r 0 * r 1 * r 0

def cycle (r : ℕ → G) : ℕ → G
  | 0 => 1
  | k+1 => cycle r k * r k

def reverse (r : ℕ → G) : ℕ → G
  | 0 => 1
  | k+1 => cycle r (k+1) * reverse r k

def flip (r : ℕ → G) (k : ℕ) := (cycle r (k+1))⁻¹ * r 0 * cycle r (k+1)

namespace Relations
variable (h : Relations L r)
include h

theorem inv (i : ℕ) : (r i)⁻¹ = r i := inv_eq_of_mul_eq_one_right (h.square i)

theorem distant {i j : ℕ} (hij : i < j) : Commute (cycle r i) (r j) := by
  induction i with
  | zero => exact Commute.one_left _
  | succ i ih =>
    rw [cycle]
    exact (ih (by omega)).mul_left (h.far i j hij)

theorem reversal {i j : ℕ} (hij : i < j) : Commute (reverse r i) (r j) := by
  induction i with
  | zero => exact Commute.one_left _
  | succ i ih =>
    rw [reverse]
    exact (h.distant hij).mul_left (ih (by omega))

theorem twin (k : ℕ) :
    (reverse r k)⁻¹ = reverse r k ∧
    reverse r k * (cycle r (k+1))⁻¹ = cycle r (k+1) * reverse r k := by
  induction k with
  | zero => simp [reverse,cycle,h.inv]
  | succ k ih =>
    have hr : (reverse r (k+1))⁻¹ = reverse r (k+1) := by
      rw [reverse,mul_inv_rev,ih.1,ih.2]
    refine ⟨hr,?_⟩
    rw [reverse,show cycle r (k+1+1) = cycle r (k+1)*r (k+1) from rfl,mul_inv_rev,h.inv,
      ←mul_assoc, mul_assoc (cycle _ _) (reverse _ _) (r _),
      (h.reversal (Nat.lt_succ_self k)).eq,←mul_assoc,
      mul_assoc _ (reverse _ _) _,ih.2,mul_assoc]

theorem slide {i k : ℕ} (hk : k < L) (hi : 0 < i) (hik : i+1 ≤ k) :
    r (i+1) * cycle r (k+1) = cycle r (k+1) * r i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k = i
    · subst k
      rw [cycle,cycle,←mul_assoc,←mul_assoc,←(h.distant (Nat.lt_succ_self i)).eq]
      simp only [mul_assoc]
      rw [←mul_assoc (r (i+1)),←h.braid i hi hk,mul_assoc]
    rw [cycle,←mul_assoc,ih (by omega) (by omega),mul_assoc,
      (h.far i (k+1) (by omega)).eq,mul_assoc]

theorem flip_zero {k : ℕ} (hk : k < L) : Commute (flip r k) (r 0) := by
  induction k with
  | zero => simp [flip,cycle,h.inv,h.square,Commute,SemiconjBy]
  | succ k ih =>
    have he : flip r (k+1) = r (k+1) * flip r k * r (k+1) := by
      rw [flip,cycle,mul_inv_rev,h.inv,flip]
      simp only [mul_assoc]
    rw [he]
    cases k with
    | zero =>
      have e : flip r 0 = r 0 := by simp [flip,cycle,h.inv,h.square]
      rw [e]
      simpa [Commute,SemiconjBy,mul_assoc] using (h.reflect hk).symm
    | succ k =>
      have hc := (h.far 0 (k+1+1) (by omega)).symm
      exact (hc.mul_left (ih (by omega))).mul_left hc

theorem flip_commute {i k : ℕ} (hk : k < L) (hi : i < k) : Commute (flip r k) (r i) := by
  by_cases he : i = 0
  · subst i;exact h.flip_zero hk
  have es := h.slide hk (show 0 < i by omega) hi
  have et : (cycle r (k+1))⁻¹ * r (i+1) = r i * (cycle r (k+1))⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,←mul_assoc,←es,mul_assoc,mul_inv_cancel,mul_one]
  change flip r k * r i = r i * flip r k
  rw [flip,mul_assoc,←es,←mul_assoc,←mul_assoc,
    mul_assoc _ (r 0) _,(h.far 0 (i+1) (by omega)).eq,←mul_assoc,et]
  simp only [mul_assoc]

theorem flip_cycle {i k : ℕ} (hk : k < L) (hi : i ≤ k) : Commute (flip r k) (cycle r i) := by
  induction i with
  | zero => exact Commute.one_right _
  | succ i ih =>
    rw [cycle]
    exact (ih (by omega)).mul_right (h.flip_commute hk hi)

end Relations
end XXZ.Step61.Site.Station.Signed

end

/-! A Coxeter element on k terminal coordinates has order
dividing 2k. The k-th power is a product of commuting sign
changes. The proof uses precisely the braid and end relations. -/
noncomputable section
namespace XXZ.Step61.Site.Station.Signed

variable {G : Type} [Group G] {L : ℕ} {r : ℕ → G}

def tail (r : ℕ → G) (k : ℕ) : ℕ → G
  | 0 => 1
  | j+1 => tail r k j * r (k-j)

theorem tail_cons (r : ℕ → G) (k j : ℕ) :
    tail r (k+1) (j+1) = r (k+1) * tail r k j := by
  induction j with
  | zero => simp [tail]
  | succ j ih =>
    rw [tail,ih,show tail r k (j+1) = tail r k j * r (k-j) from rfl,mul_assoc, Nat.add_sub_add_right]

namespace Relations
variable (h : Relations L r)
include h

theorem top (k : ℕ) : tail r k k = (cycle r (k+1))⁻¹ * r 0 := by
  induction k with
  | zero => simp [tail,cycle,h.inv,h.square]
  | succ k ih =>
    rw [tail_cons,ih,show cycle r (k+1+1) = cycle r (k+1) * r (k+1) from rfl,
      mul_inv_rev,h.inv,mul_assoc]

theorem slide_tail {k j : ℕ} (hk : k < L) (hj : j < k) :
    tail r k j * cycle r (k+1) = cycle r (k+1) * tail r (k-1) j := by
  induction j with
  | zero => simp [tail]
  | succ j ih =>
    have he : k-j = k-1-j+1 := by omega
    have es := h.slide hk (show 0 < k-1-j by omega) (by omega)
    rw [show tail r k (j+1) = tail r k j * r (k-j) from rfl,he,
      mul_assoc,es,←mul_assoc,ih (by omega),mul_assoc]
    rfl

theorem mix {k j : ℕ} (hk : k < L) (hj : j ≤ k) :
    cycle r (k+1)^j = cycle r k^j * tail r k j := by
  induction j with
  | zero => simp [tail]
  | succ j ih =>
    rw [pow_succ,ih (by omega),mul_assoc,h.slide_tail hk hj,pow_succ,
      show cycle r (k+1) = cycle r k * r k from rfl,←mul_assoc,←mul_assoc]
    cases k with
    | zero => omega
    | succ k =>
      rw [tail_cons,mul_assoc _ (r (k+1)) _,Nat.add_sub_cancel]

theorem period {k : ℕ} (hk : k ≤ L) : cycle r k ^ (2*k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : cycle r (k+1)^(k+1) = cycle r k^k * flip r k := by
      rw [pow_succ,h.mix hk (Nat.le_refl k),h.top,mul_assoc]
      rfl
    have hf : flip r k * flip r k = 1 := by
      rw [flip,mul_assoc,←mul_assoc (cycle r (k+1)) _ _,←mul_assoc (cycle r (k+1)) _ _,
        mul_inv_cancel,one_mul,←mul_assoc,mul_assoc _ (r 0),mul_assoc _ (r 0),←mul_assoc (r 0),h.square,one_mul,inv_mul_cancel]
    have hg := (h.flip_cycle hk (Nat.le_refl k)).pow_right k
    rw [Nat.two_mul,pow_add,ht,mul_assoc,←mul_assoc (flip r k),hg.eq,
      mul_assoc _ (flip r k),hf,mul_one,←pow_add,←Nat.two_mul]
    exact ih (by omega)

end Relations
end XXZ.Step61.Site.Station.Signed

end


