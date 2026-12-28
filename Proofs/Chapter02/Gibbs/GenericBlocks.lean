import AnnalsGibbs.GenericSpin

/-! In auxiliary space, extract a factor sinh η from each of the
two off-diagonal entries. Multiplication of the resulting four
coefficients involves no denominators. The order is that of U in
the paper, with the auxiliary up spin indexed by false. -/
noncomputable section
open Matrix Complex
namespace XXZ.AnnalsGibbs.Q.Generic

variable {L : ℕ}

structure Block (L : ℕ) where
  A : Op L
  B : Op L
  C : Op L
  D : Op L

namespace Block

def full (r : ℂ) (P : Block L) : Matrix Bool Bool (Op L) :=
  Matrix.of fun a b => if a then (if b then P.D else r • P.C)
    else (if b then r • P.B else P.A)

def join (r : ℂ) (P Q : Block L) : Block L :=
  ⟨P.A * Q.A + (r*r) • (P.B * Q.C),
    P.A * Q.B + P.B * Q.D,
    P.C * Q.A + P.D * Q.C,
    P.D * Q.D + (r*r) • (P.C * Q.B)⟩

theorem full_join (r : ℂ) (P Q : Block L) :
    (join r P Q).full r = P.full r * Q.full r := by
  ext a b : 1
  rw [Matrix.mul_apply]
  cases a <;> cases b <;>
    simp only [full,of_apply,join,Fintype.sum_bool,Bool.false_eq_true,
      ite_false,ite_true,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,add_comm]

def ends (L : ℕ) (a d : ℂ) : Block L := ⟨a • 1,0,0,d • 1⟩

def site (i : Fin L) (η u : ℂ) : Block L :=
  ⟨diagonal fun s => if i ∈ s then sinh u else sinh (u+η),
    lower i, (lower i)ᵀ, diagonal fun s => if i ∈ s then sinh (u+η) else sinh u⟩

theorem site_zero (i : Fin L) (u : ℂ) :
    site i 0 u = ⟨sinh u • 1,lower i,(lower i)ᵀ,sinh u • 1⟩ := by
  have h : (diagonal (fun _ => sinh u) : Op L) = sinh u • 1 := by
    ext s t
    by_cases he : s = t <;> simp [he]
  simp [site,h]

/-- A product of local factors with an arbitrary diagonal right end. -/
def row (η : ℂ) (u : Fin L → ℂ) (P : Block L) (l : List (Fin L)) : Block L :=
  l.foldr (fun i R => join (sinh η) (site i η (u i)) R) P

theorem row_cons (η : ℂ) (u : Fin L → ℂ) (P : Block L) (i : Fin L) (l : List (Fin L)) :
    row η u P (i :: l) = join (sinh η) (site i η (u i)) (row η u P l) := rfl

theorem row_full (η : ℂ) (u : Fin L → ℂ) (P : Block L) (l : List (Fin L)) :
    (row η u P l).full (sinh η) =
      (l.map fun i => (site i η (u i)).full (sinh η)).prod * P.full (sinh η) := by
  induction l with
  | nil => simp [row]
  | cons i l ih => simp [row_cons,full_join,ih,mul_assoc]

/-- Both diagonal entries have nonzero scalar limits when all site
arguments avoid the zeros of sinh. -/
def Scalars (P : Block L) : Prop :=
  (∃ a : ℂ, a ≠ 0 ∧ P.A = a • 1) ∧ (∃ d : ℂ, d ≠ 0 ∧ P.D = d • 1)

theorem Scalars.join {P Q : Block L} (h : Scalars P) (k : Scalars Q) :
    Scalars (join 0 P Q) := by
  obtain ⟨⟨a,ha,hA⟩,⟨d,hd,hD⟩⟩ := h
  obtain ⟨⟨b,hb,hB⟩,⟨e,he,hE⟩⟩ := k
  exact ⟨⟨a*b,mul_ne_zero ha hb,by simp [Block.join,hA,hB,smul_smul,mul_comm]⟩,
    ⟨d*e,mul_ne_zero hd he,by simp [Block.join,hD,hE,smul_smul,mul_comm]⟩⟩

theorem Scalars.ends {a d : ℂ} (ha : a ≠ 0) (hd : d ≠ 0) :
    Scalars (ends L a d) := ⟨⟨a,ha,rfl⟩,⟨d,hd,rfl⟩⟩

theorem Scalars.site (i : Fin L) {u : ℂ} (h : sinh u ≠ 0) :
    Scalars (site i 0 u) := by rw [site_zero]; exact ⟨⟨_,h,rfl⟩,⟨_,h,rfl⟩⟩

theorem Scalars.row {P : Block L} (h : Scalars P) {u : Fin L → ℂ} {l : List (Fin L)}
    (hu : ∀ i ∈ l, sinh (u i) ≠ 0) : Scalars (row 0 u P l) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    rw [row_cons,sinh_zero]
    exact (Scalars.site i (hu i (by simp))).join (ih fun j hj => hu j (by simp [hj]))

/-- Only the chosen site contributes to the normalized creation
operator. Terms involving an off-diagonal entry of another site
vanish because the chosen site's diagonal entries are zero. -/
theorem row_lower {P : Block L} (h : Scalars P) {u : Fin L → ℂ}
    {l : List (Fin L)} (hl : l.Nodup) {i : Fin L} (hi : i ∈ l) (hz : u i = 0)
    (hu : ∀ j ∈ l, j ≠ i → sinh (u j) ≠ 0) :
    (row 0 u P l).D = 0 ∧ ∃ a : ℂ, a ≠ 0 ∧ (row 0 u P l).B = a • lower i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [row_cons,sinh_zero,site_zero]
    rcases List.mem_cons.mp hi with he|hm
    · subst j
      have hs := h.row (l := l) (u := u) (fun j hj => hu j (by simp [hj])
        (fun he => (List.nodup_cons.mp hl).1 (he ▸ hj)))
      obtain ⟨d,hd,hD⟩ := hs.2
      exact ⟨by simp [join,hz],d,hd,by simp [join,hz,hD]⟩
    · have hj : j ≠ i := fun he => (List.nodup_cons.mp hl).1 (he.symm ▸ hm)
      obtain ⟨hd,a,ha,hb⟩ := ih (List.nodup_cons.mp hl).2 hm
        (fun k hk => hu k (by simp [hk]))
      exact ⟨by simp [join,hd],sinh (u j)*a,mul_ne_zero (hu j (by simp) hj) ha,
        by simp [join,hd,hb,smul_smul,mul_comm]⟩

#print axioms full_join
#print axioms site_zero
#print axioms row_full
#print axioms Scalars.join
#print axioms Scalars.ends
#print axioms Scalars.site
#print axioms Scalars.row
#print axioms row_lower
end Block
end XXZ.AnnalsGibbs.Q.Generic
