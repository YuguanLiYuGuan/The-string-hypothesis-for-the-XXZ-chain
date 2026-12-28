import XXZ.PhaseFourShiftGrid

/-! Step 65, orbit §3. A node disk of radius exponential in n and
the distance to the endpoints remains useful at a nearby real point. -/
noncomputable section
open Filter Real Set
open scoped Topology
namespace XXZ.Step65.Orbits
open Arithmetic Arithmetic.Near Step70.Shift
variable {n : ℕ} {x y c d : ℝ} {z : ℂ}

def cost (x : ℝ) := 1 + log (1/sigma x)
def radius (n : ℕ) (c x : ℝ) := exp (-(c*n*cost x))

theorem sq (hx : x ∈ Ioo (-2:ℝ) 2) : sigma x ^ 2 = 1-x^2/4 :=
  sq_sqrt (by nlinarith [hx.1,hx.2])

theorem pos (hx : x ∈ Ioo (-2:ℝ) 2) : 0 < sigma x :=
  sqrt_pos.mpr (by nlinarith [hx.1,hx.2])

theorem one_cost (hx : x ∈ Ioo (-2:ℝ) 2) : 1 ≤ cost x := by
  have h : sigma x ≤ 1 := by nlinarith [sq hx]
  exact le_add_of_nonneg_right (log_nonneg (one_le_div (pos hx) |>.mpr h))

theorem radius_pos (n : ℕ) (c x : ℝ) : 0 < radius n c x := exp_pos _

theorem antitone (hx : x ∈ Ioo (-2:ℝ) 2) (h : c ≤ d) :
    radius n d x ≤ radius n c x := by
  rw [radius,radius,exp_le_exp,neg_le_neg_iff]
  have hc : 0 ≤ cost x := zero_le_one.trans (one_cost hx)
  gcongr

theorem add (n : ℕ) (c d x : ℝ) :
    radius n (c+d) x = radius n c x * radius n d x := by
  rw [radius,radius,radius,←exp_add]
  congr 1
  ring

theorem twice (hn : 1 ≤ n) (hx : x ∈ Ioo (-2:ℝ) 2) :
    2 * radius n (c+1) x ≤ radius n c x := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : 2 ≤ exp (1*n*cost x) := by
    apply le_trans _ (add_one_le_exp _)
    nlinarith [one_cost hx]
  rw [add,mul_left_comm]
  have hs : 2 * radius n 1 x ≤ 1 := by
    rw [radius,exp_neg,←div_eq_mul_inv]
    exact (div_le_one (exp_pos _)).mpr he
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (radius_pos n c x).le

theorem radius_small (hn : 1 ≤ n) (hx : x ∈ Ioo (-2:ℝ) 2) (hc : 3 ≤ c) :
    2 * radius n c x ≤ sigma x ^ 2 := by
  have h₁ : radius n 2 x ≤ sigma x ^ 2 := by
    rw [radius,← Real.log_le_log_iff (exp_pos _) (pow_pos (pos hx) 2),log_exp,log_pow]
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hg := one_cost hx
    unfold cost at *
    rw [one_div,Real.log_inv] at *
    norm_num
    nlinarith
  exact (mul_le_mul_of_nonneg_left (antitone hx (by linarith : (2:ℝ)+1 ≤ c))
    (by norm_num : (0:ℝ) ≤ 2)).trans ((twice hn hx).trans h₁)

theorem cost_near (hx : x ∈ Ioo (-2:ℝ) 2) (hy : y ∈ Ioo (-2:ℝ) 2)
    (hxy : 2*|x-y| ≤ sigma x ^ 2) : cost y ≤ 2*cost x := by
  have h : sigma x ^ 2 - sigma y ^ 2 ≤ |x-y| := by
    rw [sq hx,sq hy]
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (by linarith : x-y≤0)]
      nlinarith [hx.2,hy.2]
    · rw [abs_of_nonneg (by linarith : 0≤x-y)]
      nlinarith [hx.1,hy.1]
  have h' : sigma x ≤ 2*sigma y := by nlinarith [pos hy]
  have hc : 1/sigma y ≤ 2*(1/sigma x) := by
    rw [←mul_div_assoc, mul_one,div_le_div_iff₀ (pos hy) (pos hx),one_mul]
    exact h'
  have hh := Real.log_le_log (div_pos one_pos (pos hy)) hc
  rw [Real.log_mul (by norm_num) (div_pos one_pos (pos hx)).ne'] at hh
  have : cost y ≤ cost x + 1 := by
    unfold cost
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [one_cost hx]

end XXZ.Step65.Orbits
end

/-! Step 65 orbit (1) from the two local assertions.  Only the
regular finite-dimensional equations have to give disks away from
the finite set. This reduction is uniform right up to the open ends. -/
noncomputable section
open Filter Real Set
open scoped Topology
namespace XXZ.Step65.Orbits
open Arithmetic Arithmetic.Near Step70.Shift
variable {n : ℕ} {x y c d : ℝ} {z : ℂ}

def NodeDisks (n : ℕ) (c : ℝ) : Prop :=
  ∀ y ∈ grid n, ∀ z ∈ zeros n, radius n c y ≤ ‖(y:ℂ)-z‖

def RegularDisks (n : ℕ) (d : ℝ) (k : ℕ) : Prop :=
  ∀ x ∈ Ioo (-2:ℝ) 2, ∀ δ ∈ Ioc (0:ℝ) 1, Avoids n δ x →
    ∀ z ∈ zeros n, radius n d x * δ^k ≤ ‖(x:ℂ)-z‖

theorem radius_power (n k : ℕ) (c d x : ℝ) :
    radius n d x * radius n c x ^ k = radius n (d+k*c) x := by
  rw [add]
  congr 1
  rw [radius,radius,← exp_nat_mul]
  congr 1
  ring

theorem endpoint (hn : 0<n) (hx : x ∈ Ioo (-2:ℝ) 2) (hc : 3 ≤ c) :
    -2+radius n c x ≤ x ∧ x ≤ 2-radius n c x ∧ radius n c x ≤ 1 := by
  have hs := radius_small hn hx hc
  rw [sq hx] at hs
  have hp := radius_pos n c x
  exact ⟨by nlinarith [sq_nonneg (x+2)],by nlinarith [sq_nonneg (x-2)],by nlinarith [sq_nonneg x]⟩

theorem node (hn : 0<n) (hx : x ∈ Ioo (-2:ℝ) 2) (hc : 1 ≤ c) (h : NodeDisks n c)
    (hy : y ∈ grid n) (he : |x-y| ≤ radius n (2*c+1) x)
    (hz : z ∈ zeros n) : radius n (2*c+1) x ≤ ‖(x:ℂ)-z‖ := by
  have hi : y ∈ Ioo (-2:ℝ) 2 := by
    obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp hy
    exact ⟨(nodes_sigma hs).1,(nodes_sigma hs).2.1⟩
  have hm := cost_near hx hi ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2)).trans
    (radius_small hn hx (by linarith : 3 ≤ 2*c+1)))
  have hs : radius n (2*c) x ≤ radius n c y := by
    rw [radius,radius,exp_le_exp,neg_le_neg_iff]
    have hc' : 0 < c := by linarith
    convert mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ c*n by positivity) using 1
    ring
  have ht := dist_triangle (y:ℂ) (x:ℂ) z
  simp only [dist_eq_norm] at ht
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm y x] at ht
  linarith [(twice (c:=2*c) hn hx).trans (hs.trans (h y hy z hz))]

theorem interval (hn : 0<n) (hc : 1 ≤ c) (hd : 0 ≤ d)
    (h : NodeDisks n c) {k : ℕ} (g : RegularDisks n d k) :
    IntervalEstimate n (d+(k+1:ℝ)*(2*c+1)) := by
  intro x hl hr z hz
  have hx : x ∈ Ioo (-2:ℝ) 2 := ⟨hl,hr⟩
  let δ := radius n (2*c+1) x
  have he := endpoint hn hx (by linarith : 3 ≤ 2*c+1)
  by_cases hp : ∀ y ∈ grid n, δ ≤ |x-y|
  · have hs := g x hx δ ⟨radius_pos _ _ _,he.2.2⟩ ⟨he.1,he.2.1,hp⟩ z hz
    unfold δ at hs
    rw [radius_power] at hs
    exact (antitone hx (by linarith : d+(k:ℝ)*(2*c+1) ≤ d+(k+1:ℝ)*(2*c+1))).trans hs
  push Not at hp
  obtain ⟨y,hy,hy'⟩ := hp
  have ht := node hn hx hc h hy hy'.le hz
  exact (antitone hx (show 2*c+1 ≤ d+(k+1:ℝ)*(2*c+1) by
    nlinarith [Nat.cast_nonneg (α:=ℝ) k])).trans ht

end XXZ.Step65.Orbits
end
