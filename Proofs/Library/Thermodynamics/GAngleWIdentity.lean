import XXZ.PhaseFourGAnglePotentialRational

/-! Step 69, step69_sum_alt.md §§2–3. A direct finite summation proof
of the identity involving ∂(2cd IᵢIⱼ) and 2d² IᵢIⱼ.
The shifts below are by one unit of the angle step. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles
namespace StringAngles

def index (u i : ℕ) := 2*(i:ℝ)+1-u
def members (u : ℕ) (F : ℝ → ℝ) := ∑ i ∈ Finset.range u, F (index u i)
def ends (F : ℝ → ℝ) (x : ℝ) := F (x+1) + F (x-1)
def outer (F : ℝ → ℝ) (x : ℝ) := F (x+2) + F (x-2)
def slope (F : ℝ → ℝ) (x : ℝ) := F (x+1) - F (x-1)
def moment (F : ℝ → ℝ) (x : ℝ) := x * F x

theorem members_add (u : ℕ) (F G : ℝ → ℝ) :
    members u (fun x => F x + G x) = members u F + members u G := by
  simp only [members,Finset.sum_add_distrib]

theorem members_sub (u : ℕ) (F G : ℝ → ℝ) :
    members u (fun x => F x - G x) = members u F - members u G := by
  simp only [members,Finset.sum_sub_distrib]

theorem members_mul (u : ℕ) (F : ℝ → ℝ) (d : ℝ) :
    members u (fun x => d * F x) = d * members u F := by
  simp only [members,Finset.mul_sum]

theorem members_div (u : ℕ) (F : ℝ → ℝ) (d : ℝ) :
    members u (fun x => F x / d) = members u F / d := by
  simp only [members,Finset.sum_div]

theorem members_comm (u v : ℕ) (F : ℝ → ℝ → ℝ) :
    members u (fun x => members v (F x)) = members v (fun y => members u (fun x => F x y)) :=
  Finset.sum_comm

theorem members_reflect (u : ℕ) (F : ℝ → ℝ) :
    members u (fun x => F (-x)) = members u F := by
  unfold members
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [index,index,Nat.cast_sub (show j ≤ u-1 by omega),
    Nat.cast_sub (show 1 ≤ u by omega),Nat.cast_one]
  ring

theorem members_slope (u : ℕ) (F : ℝ → ℝ) :
    members u (slope F) = F u - F (-(u:ℝ)) := by
  let f (i : ℕ) := F (2*(i:ℝ)-u)
  have he (i : ℕ) : slope F (index u i) = f (i+1) - f i := by
    unfold slope index f
    push_cast
    rw [show 2*(i:ℝ)+1-(u:ℝ)+1 = 2*((i:ℝ)+1)-u by ring,
      show 2*(i:ℝ)+1-u-1 = 2*(i:ℝ)-u by ring]
  simp only [members,he]
  rw [Finset.sum_range_sub f]
  simp only [f,Nat.cast_zero,mul_zero,zero_sub,show 2*(u:ℝ)-u = u by ring]

theorem members_weighted_slope (u : ℕ) (F : ℝ → ℝ) :
    members u (fun x => x*slope F x) =
      u * (F u + F (-(u:ℝ))) - members u (ends F) := by
  have he : (fun x => x*slope F x) = fun x => slope (moment F) x - ends F x := by
    ext x
    rw [slope,slope,moment,moment,ends]
    ring
  rw [he,members_sub,members_slope,moment,moment]
  ring

def block (F : ℝ → ℝ) (x y : ℝ) :=
  x * (F (x+y+2) - F (x+y-2)) + outer F (x+y) + 2*F (x+y)

theorem members_block (u : ℕ) (F : ℝ → ℝ) (y : ℝ) :
    members u (fun x => block F x y) =
      u * (ends F (u+y) + ends F (-(u:ℝ)+y)) := by
  let g (x : ℝ) := ends F (x+y)
  have hs (x : ℝ) : slope g x = F (x+y+2) - F (x+y-2) := by
    unfold slope g ends
    rw [show x+1+y+1 = x+y+2 by ring,show x+1+y-1 = x+y by ring,
      show x-1+y+1 = x+y by ring,show x-1+y-1 = x+y-2 by ring]
    ring
  have hc (x : ℝ) : ends g x = outer F (x+y) + 2*F (x+y) := by
    simp only [g,ends,outer]
    rw [show x+1+y+1 = x+y+2 by ring,show x+1+y-1 = x+y by ring,
      show x-1+y+1 = x+y by ring,show x-1+y-1 = x+y-2 by ring]
    ring
  have hb : (fun x => block F x y) = fun x => x*slope g x + ends g x := by
    ext x
    rw [block,hs,hc,add_assoc]
  rw [hb,members_add,members_weighted_slope,sub_add_cancel]

def interaction (F : ℝ → ℝ) (x y : ℝ) :=
  (x+y) * (F (x+y+2) - F (x+y-2))/4 + F (x+y)

def W (u v : ℕ) (F : ℝ → ℝ) :=
  members u (fun x => members v (fun y => interaction F x y))

def directed (u v : ℕ) (F : ℝ → ℝ) :=
  (u:ℝ) * members v (fun y => ends F (-(u:ℝ)+y)) -
    members u (fun x => members v (fun y => outer F (x+y))) / 2

theorem W_comm (u v : ℕ) (F : ℝ → ℝ) : W u v F = W v u F := by
  unfold W
  rw [members_comm u v (interaction F)]
  simp only [interaction,add_comm _ _]

theorem interaction_blocks (F : ℝ → ℝ) (x y : ℝ) :
    interaction F x y = (block F x y + block F y x)/4 - outer F (x+y)/2 := by
  rw [interaction,block,block,add_comm y x]
  unfold outer
  ring

theorem block_sum {F : ℝ → ℝ} (he : ∀ x, F (-x) = F x) (u v : ℕ) :
    members u (fun x => members v (fun y => block F x y)) =
      2*((u:ℝ) * members v (fun y => ends F (-(u:ℝ)+y))) := by
  have hr : members v (fun y => ends F (u+y)) = members v (fun y => ends F (-(u:ℝ)+y)) := by
    rw [← members_reflect v (fun y => ends F (u+y))]
    have h (y : ℝ) : ends F (u + -y) = ends F (-(u:ℝ)+y) := by
      rw [ends,ends,show (u:ℝ) + -y+1 = -(-(u:ℝ)+y-1) by ring,
        show (u:ℝ) + -y-1 = -(-(u:ℝ)+y+1) by ring,he,he,add_comm]
    simp only [h]
  rw [members_comm u v (block F)]
  simp only [members_block,members_mul,members_add,hr]
  ring

theorem W_eq_directed {F : ℝ → ℝ} (he : ∀ x, F (-x) = F x) (u v : ℕ) :
    W u v F = (directed u v F + directed v u F)/2 := by
  have hi : members u (fun x => members v (fun y => block F y x)) =
      members v (fun y => members u (fun x => block F y x)) :=
    members_comm u v (fun x y => block F y x)
  have ho : members v (fun y => members u (fun x => outer F (y+x))) =
      members u (fun x => members v (fun y => outer F (x+y))) := by
    rw [members_comm v u (fun y x => outer F (y+x))]
    simp only [add_comm _ _]
  simp only [W,interaction_blocks,members_sub,members_div,members_add,
    hi,block_sum he,directed,ho]
  ring

end StringAngles
end XXZ.Step70.Angles
