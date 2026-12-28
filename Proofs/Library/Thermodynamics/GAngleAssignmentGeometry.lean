import XXZ.PhaseFourGAngleAssignmentCounts
import XXZ.PhaseFourGAngleNodeSum

/-! Step 70, step70_assignment.md §2. Order the edges by absolute value
of their representative in [-π,π). At irrational angles equal heights
within one string can occur only at reflected indices. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles.Contour
open StringAngles

variable {α θ ψ φ : ℝ} {m : ℤ} {N i j : ℕ}

theorem principal_abs_le (θ : ℝ) : |principal θ| ≤ π := by
  have h := foldedAngle_mem (θ+π)
  rw [principal,abs_le]
  constructor <;> linarith [h.1,h.2]

theorem principal_abs_neg (θ : ℝ) : |principal (-θ)| = |principal θ| := by
  rcases (principal_abs_le θ).lt_or_eq with h|h
  · have hb := principal_flip h 0
    rw [Int.cast_zero,zero_mul,add_zero] at hb
    rw [hb,abs_neg]
  rcases (principal_abs_le (-θ)).lt_or_eq with h'|h'
  · have hb := principal_flip h' 0
    rw [Int.cast_zero,zero_mul,add_zero,neg_neg] at hb
    rw [hb,abs_neg]
  · exact h'.trans h.symm

theorem principal_equal (h : principal θ = principal ψ) :
    ∃ k : ℤ, θ - ψ = k*(2*π) := by
  refine ⟨⌊(θ+π)/(2*π)⌋-⌊(ψ+π)/(2*π)⌋,?_⟩
  rw [Int.cast_sub]
  linarith [principal_add θ,principal_add ψ]

theorem principal_opposite (h : principal θ = -principal ψ) :
    ∃ k : ℤ, θ + ψ = k*(2*π) := by
  refine ⟨⌊(θ+π)/(2*π)⌋+⌊(ψ+π)/(2*π)⌋,?_⟩
  rw [Int.cast_add]
  linarith [principal_add θ,principal_add ψ]

theorem irr_linear (hi : Irrational α) {k n : ℤ} (h : α * k = n) : k = 0 := by
  by_contra hk
  exact hi.ne_rational n k ((eq_div_iff (Int.cast_ne_zero.mpr hk)).mpr h)

def height (α φ : ℝ) (N i : ℕ) := |principal (node α N φ i)|

theorem height_reflection (hm : φ = π*m) (hi : i ≤ N) :
    height α φ N (N-i) = height α φ N i := by
  have he : node α N φ (N-i) = -node α N φ i + (m:ℝ)*(2*π) := by
    rw [node,node,hm,Nat.cast_sub hi]
    ring
  rw [height,height,he,principal_periodic,principal_abs_neg]

theorem height_equal (hi : Irrational α) (hm : φ = π*m)
    (h : height α φ N i = height α φ N j) : i = j ∨ i+j=N := by
  unfold height at h
  rcases abs_eq_abs.mp h with h|h
  · obtain ⟨k,hk⟩ := principal_equal h
    have hu : ((i:ℤ)-j) = 0 := by
      apply irr_linear hi (n:=k)
      apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
      rw [node,node] at hk
      push_cast
      linarith
    omega
  · obtain ⟨k,hk⟩ := principal_opposite h
    have hu : ((i:ℤ)+j-N) = 0 := by
      apply irr_linear hi (n:=k-m)
      apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
      rw [node,node,hm] at hk
      push_cast
      linarith
    omega

theorem height_distinct_left (hi : Irrational α) (hm : φ = π*m) (u v : ℕ) :
    InjOn (height α φ (u+2*v)) (Ioo 0 v) := by
  intro i hi' j hj he
  rcases height_equal hi hm he with h|h
  · exact h
  · have := hi'.2
    have := hj.2
    omega

theorem height_distinct_right (hi : Irrational α) (hm : φ = π*m) (u v : ℕ) :
    InjOn (height α φ (u+2*v)) (Ioo (u+v) (u+2*v)) := by
  intro i hi' j hj he
  rcases height_equal hi hm he with h|h
  · exact h
  · have := hi'.1
    have := hj.1
    omega

end XXZ.Step70.Angles.Contour

end

/-! Step 70, step70_assignment.md §2. The reflected left extension
and the right extension each have v edges beyond J_U. The interior
of the right extension is a translate of the interior for V by
−σπ(A−B), modulo a period. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles.Contour
open StringAngles

structure Extension (α : ℝ) where
  u : ℕ
  v : ℕ
  m : ℤ
  n : ℤ
  A : ℝ
  B : ℝ
  σ : ℝ
  hu : 0 < u
  hv : 0 < v
  upper : A < 1
  lower : 0 < B
  order : B < A
  sign : σ = 1 ∨ σ = -1
  first : π*m + u*(π*α) = π - σ*π*A
  second : π*n + v*(π*α) = π + σ*π*B
  interiorU : Interior α u (π*m) A B
  interiorV : Interior α v (π*n) B A

namespace Extension

variable {α : ℝ} (t : Extension α)

def H := height α (π*t.m) (t.u+2*t.v)

theorem reflect {i : ℕ} (hi : i ≤ t.u+2*t.v) :
    t.H (t.u+2*t.v-i) = t.H i :=
  height_reflection (m := t.m) rfl hi

theorem inner_node (k : ℕ) :
    t.H (t.v+k) = height α (π*t.m) t.u k := by
  unfold H height node
  push_cast
  congr 2
  ring

theorem inner_end : t.H (t.u+t.v) = π*(1-t.A) := by
  rw [add_comm t.u t.v,t.inner_node,height,
    show node α t.u (π*t.m) t.u = π*t.m + t.u*(π*α) by rw [node]; ring,t.first]
  apply principal_end_abs (t.lower.trans t.order) t.upper
  rcases t.sign with h|h
  · exact Or.inl (by rw [h]; ring)
  · exact Or.inr (by rw [h]; ring)

theorem extension_node (i : ℕ) :
    node α (t.u+2*t.v) (π*t.m) (t.u+t.v+i) =
      node α t.v (π*t.n) i + (-(t.σ*π*(t.A-t.B))) +
      ((1-t.n:ℤ):ℝ)*(2*π) := by
  unfold node
  push_cast
  linarith [t.first,t.second]

theorem extension_bound {i : ℕ} (hi : 0 < i) (hv : i < t.v) :
    t.H (t.u+t.v+i) ≤ π*(1-t.A-2*t.B) := by
  have hu : |-(t.σ*π*(t.A-t.B))| = π*(t.A-t.B) := by
    rw [abs_neg,abs_mul,abs_mul,abs_of_pos (sub_pos.mpr t.order),abs_of_pos pi_pos]
    rcases t.sign with h|h <;> simp [h]
  have hb : |principal (node α t.v (π*t.n) i) + (-(t.σ*π*(t.A-t.B)))| ≤
      π*(1-t.A-2*t.B) := by
    refine (abs_add_le _ _).trans ?_
    rw [hu]
    linarith [t.interiorV i hi hv]
  have hl := hb.trans_lt (mul_lt_of_lt_one_right pi_pos (show 1-t.A-2*t.B < 1 by
    linarith [t.order,t.lower]))
  rw [H,height,t.extension_node,principal_translate _ _ _ hl]
  exact hb

theorem end_ne (hi : Irrational α) : t.A ≠ 2*t.B := by
  intro he
  have hu : ((t.u:ℤ)+2*t.v) = 0 := by
    apply irr_linear hi (n:=3-t.m-2*t.n)
    apply mul_left_cancel₀ pi_pos.ne'
    have hb := t.first
    rw [he] at hb
    push_cast
    linarith [t.second]
  have := t.hu
  omega

theorem extension_end (hi : Irrational α) : t.H (t.u+2*t.v) = π*(1-|t.A-2*t.B|) := by
  have h1 : 0 < |t.A-2*t.B| := abs_pos.mpr (sub_ne_zero.mpr (t.end_ne hi))
  have h2 : |t.A-2*t.B| < 1 := abs_lt.mpr
    ⟨by linarith [t.order,t.upper],by linarith [t.lower,t.upper]⟩
  have ht : node α (t.u+2*t.v) (π*t.m) (t.u+2*t.v) =
      (π-t.σ*π*(t.A-2*t.B)) + ((1-t.n:ℤ):ℝ)*(2*π) := by
    unfold node
    push_cast
    linarith [t.first,t.second]
  rw [H,height,ht,principal_periodic]
  apply principal_end_abs h1 h2
  rcases lt_or_gt_of_ne (t.end_ne hi) with h|h
  · rw [abs_of_neg (sub_neg.mpr h)]
    rcases t.sign with hs|hs
    · exact Or.inr (by rw [hs]; ring)
    · exact Or.inl (by rw [hs]; ring)
  · rw [abs_of_pos (sub_pos.mpr h)]
    rcases t.sign with hs|hs
    · exact Or.inl (by rw [hs]; ring)
    · exact Or.inr (by rw [hs]; ring)

theorem higher (hi : Irrational α) : t.H (t.u+t.v) < t.H (t.u+2*t.v) := by
  have hb : |t.A-2*t.B| < t.A := abs_lt.mpr
    ⟨by linarith [t.order],by linarith [t.lower]⟩
  rw [t.inner_end,t.extension_end hi]
  exact mul_lt_mul_of_pos_left (by linarith) pi_pos

theorem inner_less {i : ℕ} (hl : t.v < i) (hr : i < t.u+t.v) :
    t.H i < t.H (t.u+t.v) := by
  have hb := t.interiorU (i-t.v) (by omega) (by omega)
  have hlt : t.H i = height α (π*t.m) t.u (i-t.v) := by
    rw [← t.inner_node, Nat.add_sub_of_le hl.le]
  rw [hlt,t.inner_end]
  exact hb.trans_lt (mul_lt_mul_of_pos_left (by linarith [t.lower]) pi_pos)

theorem right_less {i : ℕ} (hl : t.u+t.v < i) (hr : i < t.u+2*t.v) :
    t.H i < t.H (t.u+t.v) := by
  have hb := t.extension_bound (i:=i-(t.u+t.v)) (by omega) (by omega)
  rw [Nat.add_sub_of_le hl.le] at hb
  rw [t.inner_end]
  exact hb.trans_lt (mul_lt_mul_of_pos_left (by linarith [t.lower]) pi_pos)

end Extension
end XXZ.Step70.Angles.Contour

end

/-! Step 70, step70_assignment.md §2. Check all four finite segments
using the two actual Euclidean remainders, the parity phases and the
strict irrational-angle ordering. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles.Contour
open StringAngles

variable {α : ℝ}

namespace Extension
variable (t : Extension α)

theorem geometry (hi : Irrational α) : Geometry t.H 0 t.v (t.u+t.v) (t.u+2*t.v) := by
  have hu := t.hu
  have hv := t.hv
  have he := t.reflect (i:=t.v) (by omega)
  rw [show t.u+2*t.v-t.v = t.u+t.v by omega] at he
  have ho := t.reflect (i:=0) (by omega)
  rw [Nat.sub_zero] at ho
  have hh := t.higher hi
  have hleft (i : ℕ) (hl : 0 < i) (hr : i < t.v) : t.H i < t.H (t.u+t.v) := by
    rw [← t.reflect (show i ≤ t.u+2*t.v by omega)]
    exact t.right_less (by omega) (by omega)
  have hwhole (i : ℕ) (hl : 0 < i) (hr : i < t.u+2*t.v) :
      t.H i ≤ t.H (t.u+t.v) := by
    rcases lt_trichotomy i t.v with h|h|h
    · exact (hleft i hl h).le
    · rw [h,he]
    rcases lt_trichotomy i (t.u+t.v) with g|g|g
    · exact (t.inner_less h g).le
    · rw [g]
    · exact (t.right_less g hr).le
  refine ⟨⟨by omega,?_⟩,⟨by omega,?_⟩,⟨hv,?_⟩,⟨by omega,?_⟩,
    height_distinct_left hi (m:=t.m) rfl t.u t.v,
    height_distinct_right hi (m:=t.m) rfl t.u t.v,hh⟩
  · intro i hl hr
    have h := (hwhole i hl hr).trans_lt hh
    exact ⟨h.trans_eq ho,h⟩
  · intro i hl hr
    have h := t.inner_less hl hr
    exact ⟨h.trans_eq he,h⟩
  · intro i hl hr
    have h := hleft i hl hr
    exact ⟨(h.trans hh).trans_eq ho,h.trans_eq he⟩
  · intro i hl hr
    have h := t.right_less hl hr
    exact ⟨h,h.trans hh⟩

/-- The interchange of U and V follows exactly the two cases in
Pair.rowLength and Pair.phase. -/
def ofPair (p : Pair) (h : p.Active α) (hi : Irrational α) (hs : PairInterior α p) :
    Extension α :=
  if hb : p.b α < p.a α then by
    refine ⟨p.u,p.v,1-(p.m:ℤ),1-(p.n:ℤ),p.a α,p.b α,1,p.hu,p.hv,h.1.2,h.2.1,
      hb,Or.inl rfl,?_,?_,?_,?_⟩
    · rw [Pair.a]; push_cast; ring
    · rw [Pair.b]; push_cast; ring
    · simpa using hs.1
    · simpa using hs.2
  else by
    have ha : p.a α < p.b α := lt_of_le_of_ne (not_lt.mp hb) (p.no_tie hi)
    refine ⟨p.v,p.u,1-(p.n:ℤ),1-(p.m:ℤ),p.b α,p.a α,-1,p.hv,p.hu,h.2.2,h.1.1,
      ha,Or.inr rfl,?_,?_,?_,?_⟩
    · rw [Pair.b]; push_cast; ring
    · rw [Pair.a]; push_cast; ring
    · simpa using hs.2
    · simpa using hs.1

def atRow (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ) : Extension α :=
  ofPair (state α j) (state_active hα j) hi (stateInterior hα j)

theorem atRow_data (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ) :
    let s := atRow hα hi j
    s.u = (state α j).rowLength α ∧ π*s.m = (state α j).phase α ∧
      s.u+s.v = (state α j).u+(state α j).v ∧
      (state α j).rowDensity α = stringDensity s.u s.v s.A s.B := by
  rcases lt_or_gt_of_ne ((state α j).no_tie hi) with h|h
  · simp [atRow,ofPair,Pair.rowLength,Pair.phase,Pair.rowDensity,h,not_lt.mpr h.le,
      add_comm (state α j).v (state α j).u]
  · simp [atRow,ofPair,Pair.rowLength,Pair.phase,Pair.rowDensity,h]

theorem atRow_geometry (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ) :
    let s := atRow hα hi j
    Geometry (height α ((state α j).phase α) (s.u+2*s.v))
      0 s.v (s.u+s.v) (s.u+2*s.v) := by
  dsimp only
  rw [← (atRow_data hα hi j).2.1]
  exact (atRow hα hi j).geometry hi

end Extension
end XXZ.Step70.Angles.Contour

end

