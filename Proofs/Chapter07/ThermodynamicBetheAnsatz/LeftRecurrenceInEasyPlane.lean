import AnnalsGibbs.ClaudeTBAInvert

/-!
The recurrence of the scattering kernels: for a fixed row i the vector b_j = B_ji satisfies
b = 𝒦 b + σ_i 𝒦(δ_i), and s_α * B_1i = a_i - δ_{i1} s_α.  These are (7.8) with the Dirac masses
removed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane
open Species

/-! ### Transforms of the kernels -/

theorem ci_trap {F : ℕ → ℝ → ℝ} {m : ℕ} (h : ∀ l, l ≤ m → CI (F l)) :
    CI fun x => trap (fun l => F l x) m := by
  unfold trap
  exact CI.sum _ fun l hl => by
    have := Finset.mem_range.1 hl
    exact (h l (by omega)).add (h (l+1) (by omega))

theorem ft_trap {F : ℕ → ℝ → ℝ} {φ : ℕ → ℝ} {m : ℕ} {k : ℝ} (h : ∀ l, l ≤ m → CI (F l))
    (hφ : ∀ l, l ≤ m → ft (F l) k = (φ l : ℂ)) :
    ft (fun x => trap (fun l => F l x) m) k = (trap φ m : ℂ) := by
  unfold trap
  rw [ft_sum _ fun l hl => by
    have := Finset.mem_range.1 hl
    exact ((h l (by omega)).add (h (l+1) (by omega))).int]
  push_cast
  refine Finset.sum_congr rfl fun l hl => ?_
  have := Finset.mem_range.1 hl
  rw [ft_add (h l (by omega)).int (h (l+1) (by omega)).int, hφ l (by omega), hφ (l+1) (by omega)]

/-- Opposite vertices pair to a multiple of S_A. -/
theorem trap_Sh {X : ℕ → ℝ} {m : ℕ} (hX : ∀ l, l ≤ m → X (m - l) = - X l) (A k : ℝ) :
    trap (fun l => Sh (A - X l) k) m = Sh A k * Gs X m k := by
  have h1 : trap (fun l => Sh (A - X l) k) m = trap (fun l => Sh (A + X l) k) m := by
    rw [← trap_reflect]
    exact trap_congr fun l hl => by rw [hX l hl, sub_neg_eq_add]
  have h2 : trap (fun l => Sh (A + X l) k + Sh (A - X l) k) m = 2 * Sh A k * Gs X m k := by
    unfold Gs
    rw [← trap_mul]
    exact trap_congr fun l _ => by rw [← Sh_add]; ring
  rw [trap_add, ← h1] at h2
  linarith

section Pair
variable {α : ℝ} {i j : Species} (hi : Data α i) (hj : Data α j)
include hi hj

theorem vertex_le (h : j.wid α ≤ i.wid α) {l : ℕ} (hl : l ≤ i.len α) :
    |j.wid α - i.lst α l| ≤ 1 := by
  have h1 := hi.wid_pos
  have h2 := hi.wid_lt
  have h3 := hj.wid_pos
  rcases Nat.eq_zero_or_pos l with rfl | h4
  · rw [hi.zero, abs_le]; constructor <;> linarith
  · rcases hl.eq_or_lt with rfl | h5
    · rw [hi.last, abs_le]; constructor <;> linarith
    · have := abs_lt.1 (hi.inside l h4 h5)
      rw [abs_le]; constructor <;> linarith [this.1, this.2]

theorem vertex_lt (h : j.wid α < i.wid α) {l : ℕ} (hl : l ≤ i.len α) :
    |j.wid α - i.lst α l| < 1 := by
  have h1 := hi.wid_pos
  have h2 := hi.wid_lt
  have h3 := hj.wid_pos
  rcases Nat.eq_zero_or_pos l with rfl | h4
  · rw [hi.zero, abs_lt]; constructor <;> linarith
  · rcases hl.eq_or_lt with rfl | h5
    · rw [hi.last, abs_lt]; constructor <;> linarith
    · have := abs_lt.1 (hi.inside l h4 h5)
      rw [abs_lt]; constructor <;> linarith [this.1, this.2]

theorem B_fun : B α i j = fun x => j.sg α * trap (fun l => KK (j.wid α - i.lst α l) x) (i.len α) :=
  funext fun x => B_eq hi hj.len_pos x

theorem ci_B (h : j.wid α ≤ i.wid α) : CI (B α i j) := by
  rw [B_fun hi hj]
  exact (ci_trap fun l hl => ci_KK (vertex_le hi hj h hl)).smul _

theorem ft_B_lt (h : j.wid α < i.wid α) (k : ℝ) :
    ft (B α i j) k = ((j.sg α * Sh (j.wid α) k * Gs (i.lst α) (i.len α) k : ℝ) : ℂ) := by
  rw [B_fun hi hj, ft_smul, ft_trap (φ := fun l => Sh (j.wid α - i.lst α l) k)
    (fun l hl => ci_KK (vertex_le hi hj h.le hl)) (fun l hl => ft_KK (vertex_lt hi hj h hl) k),
    trap_Sh hi.sym]
  push_cast; ring

omit hj in
/-- For i = j exactly one endpoint is at angle zero, which removes σ_i. -/
theorem ft_B_self (k : ℝ) :
    ft (B α i i) k = ((i.sg α * Sh (i.wid α) k * Gs (i.lst α) (i.len α) k - i.sg α : ℝ) : ℂ) := by
  have h1 := hi.wid_pos
  have h2 := hi.wid_lt
  have e : i.wid α - i.lst α (i.len α) = 1 := by rw [hi.last]; ring
  have hv : ∀ l, l < i.len α → |i.wid α - i.lst α l| < 1 := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | h4
    · rw [hi.zero, abs_lt]; constructor <;> linarith
    · have := abs_lt.1 (hi.inside l h4 hl)
      rw [abs_lt]; constructor <;> linarith [this.1, this.2]
  rw [B_fun hi hi, ft_smul, ft_trap
    (φ := fun l => if l < i.len α then Sh (i.wid α - i.lst α l) k else 0)
    (fun l hl => ci_KK (vertex_le hi hi le_rfl hl)) (fun l hl => ?_)]
  · have h3 := trap_last (h := fun l => if l < i.len α then Sh (i.wid α - i.lst α l) k else 0)
      (h' := fun l => Sh (i.wid α - i.lst α l) k) hi.len_pos (fun l hl => ite_eq_left hl)
    rw [ite_eq_right (lt_irrefl _), e, Sh_one, trap_Sh hi.sym] at h3
    rw [h3]; push_cast; ring
  · rcases hl.eq_or_lt with rfl | h5
    · rw [ite_eq_right (lt_irrefl _), e, ft_KK_one]; rfl
    · rw [ite_eq_left h5, ft_KK (hv l h5)]

end Pair

/-! ### Rows -/

variable {α : ℝ} {N : ℕ∞}

theorem IsLen.A_succ (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) < N) :
    (row α (j+1)).A < (row α j).A := by
  have hd := hL.d_pos j h1 h2
  have hc := hL.c_pos h1 h2.le
  rw [row_succ hL.le_half, Step.next_A]
  unfold Step.d at hd ⊢
  exact max_lt (by linarith) (by linarith)

theorem IsLen.A_strict (hL : IsLen α N) {i : ℕ} (h1 : 1 ≤ i) : ∀ {j : ℕ}, i < j → (j:ℕ∞) ≤ N →
    (row α j).A < (row α i).A
  | 0 => fun h _ => absurd h (Nat.not_lt_zero _)
  | j+1 => fun h h2 => by
    have h3 : (j:ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) h2
    have h4 := hL.A_succ (show 1 ≤ j by omega) h3
    rcases (Nat.lt_succ_iff.1 h).eq_or_lt with rfl | h5
    · exact h4
    · exact h4.trans (hL.A_strict h1 h5 h3.le)

theorem IsLen.dataU (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) : Data α (U j) :=
  data hL (U j) ⟨h1, h2⟩

/-- B between two rows. -/
def BR (α : ℝ) (i j : ℕ) (x : ℝ) : ℝ := B α (U i) (U j) x

theorem BR_symm (α : ℝ) (i j : ℕ) (x : ℝ) : BR α i j x = BR α j i x := B_symm _ _ _ _

section Rows
variable (hL : IsLen α N) {i j : ℕ} (hi : 1 ≤ i) (hi2 : (i:ℕ∞) ≤ N) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N)
include hL hi hi2 h1 h2

theorem ci_BR : CI (BR α i j) := by
  have di := hL.dataU hi hi2
  have dj := hL.dataU h1 h2
  rcases lt_trichotomy i j with h | rfl | h
  · exact ci_B di dj (hL.A_strict hi h h2).le
  · exact ci_B di di le_rfl
  · rw [show BR α i j = BR α j i from funext (BR_symm α i j)]
    exact ci_B dj di (hL.A_strict h1 h hi2).le

theorem ft_BR (k : ℝ) : ft (BR α j i) k =
    ((Mh α k j i - (row α i).σ * if j = i then 1 else 0 : ℝ) : ℂ) := by
  have di := hL.dataU hi hi2
  have dj := hL.dataU h1 h2
  rcases lt_trichotomy i j with h | rfl | h
  · rw [show BR α j i = BR α i j from funext (BR_symm α j i)]
    refine (ft_B_lt di dj (hL.A_strict hi h h2) k).trans ?_
    unfold Mh
    rw [ite_eq_right (by omega), ite_eq_right h.ne', mul_zero, sub_zero, mul_comm]
    rfl
  · refine (ft_B_self di k).trans ?_
    unfold Mh
    rw [ite_eq_left le_rfl, ite_eq_left rfl, mul_one, mul_comm (Gh α i k)]
    rfl
  · refine (ft_B_lt dj di (hL.A_strict h1 h hi2) k).trans ?_
    unfold Mh
    rw [ite_eq_left h.le, ite_eq_right h.ne, mul_zero, sub_zero, mul_comm (Gh α j k)]
    rfl

end Rows

/-- The entry of 𝒦 in row j and column i. -/
def Ker (α : ℝ) (N : ℕ∞) (j i : ℕ) (x : ℝ) : ℝ :=
  (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * (if j-1 = i then sP (row α j).c x else 0) else 0) +
  (if (j:ℕ∞) < N then (if j+1 = i then sP (row α (j+1)).c x else 0) else 0) +
  (if (row α j).sw then (if j = i then dP (row α j).c (row α j).d x else 0) else 0)

theorem Ker_parts (hL : IsLen α N) (i : ℕ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    (2 ≤ j → CI fun x => if j-1 = i then sP (row α j).c x else 0) ∧
    ((j:ℕ∞) < N → CI fun x => if j+1 = i then sP (row α (j+1)).c x else 0) ∧
    ((row α j).sw → CI fun x => if j = i then dP (row α j).c (row α j).d x else 0) := by
  have hc := hL.c_pos h1 h2
  exact ⟨fun _ => CI.ite fun _ => (den_sP hc).ci, fun h3 => CI.ite fun _ =>
    (den_sP (hL.c_pos (by omega) (hL.succ_le h3))).ci, fun h3 => CI.ite fun _ => (den_dP hc h3.1).ci⟩

theorem ci_Ker (hL : IsLen α N) (i : ℕ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) : CI (Ker α N j i) := by
  obtain ⟨p1, p2, p3⟩ := Ker_parts hL i h1 h2
  exact ((CI.ite fun h3 => (p1 h3).smul _).add (CI.ite p2)).add (CI.ite p3)

theorem ft_two {p q : Prop} [Decidable p] [Decidable q] {f : ℝ → ℝ} {s : ℝ} (k : ℝ)
    (h : p → ft f k = (s : ℂ)) :
    ft (fun x => if p then (if q then f x else 0) else 0) k =
      ((if p then s * (if q then 1 else 0) else 0 : ℝ) : ℂ) := by
  by_cases hp : p
  · by_cases hq : q
    · simp only [ite_eq_left hp, ite_eq_left hq, h hp, mul_one]
    · simp only [ite_eq_left hp, ite_eq_right hq, ft_zero, mul_zero, Complex.ofReal_zero]
  · simp only [ite_eq_right hp, ft_zero, Complex.ofReal_zero]

theorem ft_two' {p q : Prop} [Decidable p] [Decidable q] {f : ℝ → ℝ} {s : ℝ} (c k : ℝ)
    (h : p → ft f k = (s : ℂ)) :
    ft (fun x => if p then c * (if q then f x else 0) else 0) k =
      ((if p then c * (s * (if q then 1 else 0)) else 0 : ℝ) : ℂ) := by
  have e : (fun x => if p then c * (if q then f x else 0) else 0) =
      fun x => c * (if p then (if q then f x else 0) else 0) := funext fun x => by
    by_cases hp : p
    · simp only [ite_eq_left hp]
    · simp only [ite_eq_right hp, mul_zero]
  rw [e, ft_smul, ft_two k h, ← Complex.ofReal_mul]
  congr 1
  by_cases hp : p
  · simp only [ite_eq_left hp]
  · simp only [ite_eq_right hp, mul_zero]

theorem ft_Ker (hL : IsLen α N) (i : ℕ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (k : ℝ) :
    ft (Ker α N j i) k = (KF α N k (fun l => if l = i then 1 else 0) j : ℂ) := by
  obtain ⟨p1, p2, p3⟩ := Ker_parts hL i h1 h2
  have hc := hL.c_pos h1 h2
  have q1 : CI fun x => if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
      (if j-1 = i then sP (row α j).c x else 0) else 0 := CI.ite fun h3 => (p1 h3).smul _
  have q2 : CI fun x => if (j:ℕ∞) < N then (if j+1 = i then sP (row α (j+1)).c x else 0) else 0 :=
    CI.ite p2
  have q3 : CI fun x => if (row α j).sw then (if j = i then dP (row α j).c (row α j).d x else 0) else 0 :=
    CI.ite p3
  have e : Ker α N j i = fun x => ((if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
      (if j-1 = i then sP (row α j).c x else 0) else 0) +
      (if (j:ℕ∞) < N then (if j+1 = i then sP (row α (j+1)).c x else 0) else 0)) +
      if (row α j).sw then (if j = i then dP (row α j).c (row α j).d x else 0) else 0 := rfl
  rw [e, ft_add (q1.add q2).int q3.int, ft_add q1.int q2.int, ft_two' _ k fun _ => ft_sP hc k,
    ft_two k fun h3 => ft_sP (hL.c_pos (show 1 ≤ j+1 by omega) (hL.succ_le h3)) k,
    ft_two k fun h3 => ft_dP hc h3.1 k]
  unfold KF
  push_cast
  rfl

/-- (7.8), first identity, without the Dirac masses: B_ji = (𝒦 B_{·i})_j + σ_i 𝒦_ji. -/
theorem B_rec (hL : IsLen α N) {i j : ℕ} (hi : 1 ≤ i) (hi2 : (i:ℕ∞) ≤ N) (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    BR α j i x = KP α N (fun l => BR α l i) j x + (row α i).σ * Ker α N j i x := by
  have hB : ∀ l : ℕ, 1 ≤ l → (l:ℕ∞) ≤ N → CI (BR α l i) := fun l a b => ci_BR hL a b hi hi2
  have c1 := ci_KP hL hB h1 h2
  have c2 := (ci_Ker hL i h1 h2).smul (row α i).σ
  refine congrFun (ft_inj (hB j h1 h2) (c1.add c2) fun k => ?_) x
  rw [ft_add c1.int c2.int, ft_smul, ft_Ker hL i h1 h2,
    ft_KP hL hB (φ := fun l => Mh α k l i - (row α i).σ * if l = i then 1 else 0)
      (fun l a b => ft_BR hL hi hi2 a b k) h1 h2, ft_BR hL hi hi2 h1 h2,
    KF_sub, KF_Mh hL k hi hi2 h1 h2]
  push_cast
  split_ifs <;> push_cast <;> ring

/-- (7.8), last identity: s_α * M_1i = a_i. -/
theorem B_first (hL : IsLen α N) {i : ℕ} (hi : 1 ≤ i) (hi2 : (i:ℕ∞) ≤ N) (x : ℝ) :
    conv (sP α) (BR α 1 i) x = (U i).a α x - if i = 1 then sP α x else 0 := by
  have h1N : ((1:ℕ):ℕ∞) ≤ N := le_trans (by exact_mod_cast hi) hi2
  have di := hL.dataU hi hi2
  have hB := ci_BR hL le_rfl h1N hi hi2
  have c1 := CI.conv (half_sP hL.pos) hB
  have ca : CI ((U i).a α) := by
    rw [show (U i).a α = fun x => (U i).sg α * KK ((U i).wid α) x from funext (a_eq (U i))]
    exact (ci_KK (by rw [abs_of_pos di.wid_pos]; exact di.wid_lt.le)).smul _
  have c2 : CI fun x => if i = 1 then sP α x else 0 := CI.ite fun _ => (den_sP hL.pos).ci
  have e : (fun x => (U i).a α x - if i = 1 then sP α x else 0) =
      fun x => (U i).a α x + (-1) * (if i = 1 then sP α x else 0) := funext fun x => by ring
  change _ = (fun x => (U i).a α x - if i = 1 then sP α x else 0) x
  refine congrFun (ft_inj c1 (e ▸ ca.add (c2.smul _)) fun k => ?_) x
  have fa : ft ((U i).a α) k = (ah α i k : ℂ) := by
    rw [show (U i).a α = fun x => (U i).sg α * KK ((U i).wid α) x from funext (a_eq (U i)), ft_smul,
      ft_KK (by rw [abs_of_pos di.wid_pos]; exact di.wid_lt)]
    unfold ah; push_cast; rfl
  rw [e, ft_add ca.int (c2.smul _).int, ft_smul, ft_ite, ft_sP hL.pos, fa,
    ft_conv (den_sP hL.pos).int hB.int, ft_sP hL.pos, ft_BR hL hi hi2 le_rfl h1N]
  have h3 : Mh α k 1 i = Gh α 1 k * ah α i k := ite_eq_left hi
  have h6 := Ch_pos α k
  have h7 : ((1 / (2 * Ch α k) * (Mh α k 1 i - (row α i).σ * if 1 = i then 1 else 0) : ℝ) : ℂ) =
      ((ah α i k + (-1) * if i = 1 then 1 / (2 * Ch α k) else 0 : ℝ) : ℂ) := by
    congr 1
    rw [h3, Gh_one]
    by_cases h4 : i = 1
    · subst h4
      have h5 : (row α 1).σ = 1 := rfl
      rw [ite_eq_left rfl, ite_eq_left rfl, h5]; field_simp; ring
    · rw [ite_eq_right h4, ite_eq_right (fun h => h4 h.symm)]; field_simp; ring
  have h8 : (if i = 1 then ((1 / (2 * Ch α k) : ℝ) : ℂ) else 0) =
      ((if i = 1 then 1 / (2 * Ch α k) else 0 : ℝ) : ℂ) := by split_ifs <;> simp
  rw [h8]
  push_cast at h7 ⊢
  exact h7

#print axioms B_rec
#print axioms B_first
end XXZ.AnnalsGibbs.TBA.Plane
end
