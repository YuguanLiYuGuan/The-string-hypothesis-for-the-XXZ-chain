import XXZ.PhaseThreeRamifiedAnnulus
import XXZ.PhaseThreeFrozenGrid
/-! From ../lean/XXZ/ (4.19), FusionInteriorPhysicalWeight, FusionWidePhysical
    (split and markings), FusionPhysicalShallowShift. The two finite-size examples
    in FusionWidePhysical are not required for the general estimates. -/
noncomputable section
namespace XXZ.FusionInteriorPhysicalWeight

/-- A single normalized Baxter root in the ratio between rows r and r+2.
Here d=(f-r+1).toNat. -/
def weight (q Y ξ : ℂ) (d : ℕ) : ℂ :=
  match d with
  | 0 => 1
  | 1 => ((1-q*ξ*Y)*(1-Y/(q*ξ)))⁻¹
  | 2 => ((1-ξ*Y)*(1-Y/(q^2*ξ)))⁻¹
  | 3 => (1-q*Y/ξ)/(1-Y/(q^3*ξ))
  | n+4 => (1-Y/(q^n*ξ))/(1-Y/(q^(n+4)*ξ))

/-- The exponent saturates at four. All shallower roots disappear exactly.
The bound is uniform at arbitrary layer index, wall density and multiplicity. -/
theorem bound_at_probe {R:ℝ} {q Y ξ:ℂ} (large:8≤R) (qR:‖q‖*R≤1/4) (nq:q≠0)
    (lo:1/R≤‖Y‖) (hi:‖Y‖≤R) (middle:‖(1-ξ*Y)⁻¹‖≤2) (shell:1/2≤‖ξ‖ ∧ ‖ξ‖≤2) (d:ℕ) :
    ‖weight q Y ξ d‖≤(8*R*‖q‖)^(min 4 d) := by
  have pR : 0<R := by linarith
  have q1 : ‖q‖≤1 := by nlinarith [mul_le_mul_of_nonneg_left large (norm_nonneg q)]
  have py : 0<‖Y‖ := (one_div_pos.mpr pR).trans_le lo
  have ny := norm_pos_iff.mp py
  have nx := norm_pos_iff.mp (by linarith [shell.1] : 0<‖ξ‖)
  have iy : ‖Y⁻¹‖≤R := by rw [norm_inv,inv_le_comm₀ py pR,←one_div];exact lo
  have xi : ‖ξ⁻¹‖≤2 := by rw [norm_inv,inv_le_comm₀ (norm_pos_iff.mpr nx) (by norm_num)];norm_num;linarith [shell.1]
  have unit {a:ℂ} (ha:‖a‖≤1/2) : 1-a≠0 ∧ ‖(1-a)⁻¹‖≤2 := by
    have sub := norm_sub_norm_le (1:ℂ) a
    rw [norm_one] at sub
    have v : 0<‖1-a‖ := by linarith
    refine ⟨norm_pos_iff.mp v,?_⟩
    rw [norm_inv,inv_le_comm₀ v (by norm_num)]
    norm_num
    linarith
  have powers (m:ℕ) : ‖q^m‖≤1 := by rw [norm_pow];exact pow_le_one₀ (norm_nonneg q) q1
  have prop (m:ℕ) (hm:1 ≤ m) : ‖q^m*ξ/Y‖≤1/2 := by
    rw [div_eq_mul_inv,norm_mul,norm_mul,norm_pow]
    have u:‖q‖^m≤‖q‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg q) q1 hm
    have b:=mul_le_mul (mul_le_mul u shell.2 (norm_nonneg _) (norm_nonneg _)) iy (norm_nonneg _) (by positivity)
    linarith
  have shrink (m:ℕ) (hm:1 ≤ m) : ‖(1-Y/(q^m*ξ))⁻¹‖≤4*R*‖q‖^m := by
    let a:=q^m*ξ
    have na:a≠0 := mul_ne_zero (pow_ne_zero _ nq) nx
    have eq : (1-Y/a)⁻¹= -(a*Y⁻¹)*(1-a/Y)⁻¹ := by
      rw [show 1-Y/a= -(Y/a)*(1-a/Y) by field_simp [na,ny];ring,mul_inv_rev,inv_neg,inv_div]
      ring
    rw [show q^m*ξ=a by rfl,eq,norm_mul,norm_neg,norm_mul]
    have ua:= (unit (prop m hm)).2
    have b:‖a‖≤‖q‖^m*2 := by
      rw [show a=q^m*ξ by rfl,norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left shell.2 (by positivity)
    have total:=mul_le_mul (mul_le_mul b iy (norm_nonneg _) (by positivity)) ua (norm_nonneg _) (by positivity)
    linarith
  have phase : ‖(1-q*ξ*Y)⁻¹‖≤2 := by
    apply (unit _).2
    rw [norm_mul,norm_mul]
    have h:=mul_le_mul_of_nonneg_left hi (norm_nonneg q)
    nlinarith [mul_le_mul_of_nonneg_left shell.2 (mul_nonneg (norm_nonneg q) (norm_nonneg Y))]
  have numeral (m:ℕ) (hm:1 ≤ m) : 8*R*‖q‖^m≤(8*R*‖q‖)^m := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ (by linarith : 1≤8*R) hm) (by positivity)
  rcases d with _|d
  · simp [weight]
  rcases d with _|d
  · change ‖((1-q*ξ*Y)*(1-Y/(q*ξ)))⁻¹‖≤(8*R*‖q‖)^1
    rw [pow_one]
    rw [mul_inv_rev,norm_mul]
    have h:=mul_le_mul (shrink 1 (by decide)) phase (norm_nonneg _) (by positivity)
    simp only [pow_one] at h
    linarith
  rcases d with _|d
  · change ‖((1-ξ*Y)*(1-Y/(q^2*ξ)))⁻¹‖≤(8*R*‖q‖)^2
    rw [mul_inv_rev,norm_mul]
    have h:=mul_le_mul (shrink 2 (by decide)) middle (norm_nonneg _) (by positivity)
    exact (by linarith : _≤8*R*‖q‖^2) |>.trans (numeral 2 (by decide))
  rcases d with _|d
  · change ‖(1-q*Y/ξ)/(1-Y/(q^3*ξ))‖≤(8*R*‖q‖)^3
    have top:‖1-q*Y/ξ‖≤2 := by
      have qy:‖q‖*‖Y‖≤1/4 := (mul_le_mul_of_nonneg_left hi (norm_nonneg q)).trans qR
      have b:=mul_le_mul qy xi (norm_nonneg _) (by norm_num)
      have tri:=norm_sub_le (1:ℂ) (q*Y/ξ)
      rw [norm_one,div_eq_mul_inv,norm_mul,norm_mul] at tri
      rw [div_eq_mul_inv]
      linarith
    rw [div_eq_mul_inv,norm_mul]
    have h:=mul_le_mul top (shrink 3 (by decide)) (norm_nonneg _) (by norm_num)
    exact (by linarith : _≤8*R*‖q‖^3) |>.trans (numeral 3 (by decide))
  · change ‖(1-Y/(q^d*ξ))/(1-Y/(q^(d+4)*ξ))‖≤(8*R*‖q‖)^(min 4 (d+4))
    rw [min_eq_left (by omega)]
    have nb:= (unit (prop (d+4) (by omega))).1
    have identity : (1-Y/(q^d*ξ))/(1-Y/(q^(d+4)*ξ)) =
        q^4*(1-q^d*ξ/Y)/(1-q^(d+4)*ξ/Y) := by
      have a := mul_ne_zero (pow_ne_zero d nq) nx
      have b := mul_ne_zero (pow_ne_zero (d+4) nq) nx
      have eq:1-Y/(q^(d+4)*ξ)= -(Y/(q^(d+4)*ξ))*(1-q^(d+4)*ξ/Y) := by
        field_simp [b,ny];ring
      have den:1-Y/(q^(d+4)*ξ)≠0 := eq ▸ mul_ne_zero (neg_ne_zero.mpr (div_ne_zero ny b)) nb
      apply (div_eq_div_iff den nb).mpr
      field_simp [a,b,ny,pow_ne_zero d nq,pow_ne_zero 4 nq,nx,pow_add]
      ring
    have top:‖1-q^d*ξ/Y‖≤1+2*R := by
      have b:=mul_le_mul (mul_le_mul (powers d) shell.2 (norm_nonneg _) zero_le_one) iy (norm_nonneg _) (by norm_num)
      have tri:=norm_sub_le (1:ℂ) (q^d*ξ/Y)
      rw [norm_one,div_eq_mul_inv,norm_mul,norm_mul] at tri
      rw [div_eq_mul_inv]
      linarith
    rw [identity,div_eq_mul_inv,norm_mul,norm_mul,norm_pow]
    have b:=mul_le_mul (mul_le_mul_of_nonneg_left top (by positivity : 0≤‖q‖^4))
      (unit (prop (d+4) (by omega))).2 (norm_nonneg _) (by positivity)
    exact (by linarith [mul_nonneg (by linarith : 0≤4*R-2) (by positivity : 0≤‖q‖^4)] : _≤8*R*‖q‖^4)
      |>.trans (numeral 4 (by decide))

theorem bound {R:ℝ} {q Y ξ:ℂ} (large:8≤R) (qR:‖q‖*R≤1/4) (nq:q≠0)
    (lo:1/R≤‖Y‖) (hi:‖Y‖≤1/4) (shell:1/2≤‖ξ‖ ∧ ‖ξ‖≤2) (d:ℕ) :
    ‖weight q Y ξ d‖≤(8*R*‖q‖)^(min 4 d) := by
  have t:=norm_sub_norm_le (1:ℂ) (ξ*Y)
  rw [norm_one,norm_mul] at t
  have xy:=mul_le_mul shell.2 hi (norm_nonneg _) (by norm_num)
  have mid:‖(1-ξ*Y)⁻¹‖≤2 := by rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)];norm_num;linarith
  exact bound_at_probe large qR nq lo (by linarith) mid shell d

theorem on_fixed_circles {q Y ξ:ℂ} (nq:q≠0) (small:‖q‖≤1/32)
    (circle:‖Y‖=1/4 ∨ ‖Y‖=4) (shell:1/2≤‖ξ‖ ∧ ‖ξ‖≤2) (d:ℕ) :
    ‖weight q Y ξ d‖≤(64*‖q‖)^(min 4 d) := by
  have middle:‖(1-ξ*Y)⁻¹‖≤2 := by
    rcases circle with h|h
    · have t:=norm_sub_norm_le (1:ℂ) (ξ*Y)
      rw [norm_one,norm_mul,h] at t
      rw [norm_inv,inv_le_comm₀ (by linarith [shell.2]) (by norm_num)];norm_num;linarith [shell.2]
    · have t:=norm_sub_norm_le (ξ*Y) (1:ℂ)
      rw [norm_one,norm_mul,h,norm_sub_rev] at t
      rw [norm_inv,inv_le_comm₀ (by linarith [shell.1]) (by norm_num)];norm_num;linarith [shell.1]
  have lo:1/8≤‖Y‖ := by rcases circle with h|h <;> linarith
  have hi:‖Y‖≤8 := by rcases circle with h|h <;> linarith
  simpa only [show (8:ℝ)*8=64 by norm_num] using
    bound_at_probe (R:=8) (by norm_num) (by linarith) nq lo hi middle shell d

/-- Multiplicities are retained, while roots at or below r-1 contribute
zero to the exponent and exactly one to the product. -/
theorem product_bound {R:ℝ} {q Y:ℂ} (large:8≤R) (qR:‖q‖*R≤1/4) (nq:q≠0)
    (lo:1/R≤‖Y‖) (hi:‖Y‖≤1/4) (r:ℤ) (xs:List (ℤ × ℂ))
    (shell:∀x∈xs,1/2≤‖x.2‖ ∧ ‖x.2‖≤2) :
    ‖(xs.map (fun x=>weight q Y x.2 (x.1-r+1).toNat)).prod‖≤
      (8*R*‖q‖)^((xs.map (fun x=>min 4 (x.1-r+1).toNat)).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons,norm_mul,List.map_cons,List.sum_cons,pow_add]
    exact mul_le_mul (bound large qR nq lo hi (shell x (by simp)) _)
      (ih (fun a h=>shell a (List.mem_cons_of_mem x h))) (norm_nonneg _)
      (by positivity)

end XXZ.FusionInteriorPhysicalWeight
end

noncomputable section
open Polynomial Finset
namespace XXZ.FusionWidePhysical
theorem split (L j : ℕ) (q Y : ℂ) (A : ℂ[X]) :
    W L q A (j+2) Y = V L q A (-(j+2:ℕ):ℤ) Y +
      W L q A j Y + V L q A (j+2:ℕ) Y := by
  unfold W
  rw [sum_range_succ,sum_range_succ']
  simp only [Nat.cast_add,Nat.cast_two,Nat.cast_zero,mul_zero,zero_sub]
  have middle : (∑ k∈range (j+1), V L q A (2*((k+1:ℕ):ℤ)-(j+2)) Y) =
      ∑ k∈range (j+1), V L q A (2*(k:ℤ)-j) Y := by
    apply sum_congr rfl
    intro k hk
    congr 1
    push_cast
    ring
  simp only [Nat.cast_one]
  push_cast at middle
  rw [middle]
  rw [show 2*((j:ℤ)+2)-(j+2)=j+2 by ring]
  ring

/-- A marking at one scale records precisely all roots with multiplicities.
The three lists hold normalized roots w/c. -/
structure Mark where
  deep : List ℂ
  middle : List ℂ
  shallow : List ℂ

def Mark.roots (m : Mark) := m.deep++m.middle++m.shallow

def Mark.marks (m : Mark) (A : ℂ[X]) (c : ℂ) : Prop :=
  ((m.roots.map (fun z => c*z) : List ℂ) : Multiset ℂ)=A.roots
def scaled (q : ℂ) (e : ℤ) := q^e/q
def negative (q : ℂ) (e : ℤ) (s : List ℂ) := (-scaled q e)::(s.map (fun z => z⁻¹/q))
def count (m : Mark) := m.middle.length+2*m.deep.length
end XXZ.FusionWidePhysical
end

noncomputable section
namespace XXZ.FusionPhysicalShallowShift
open Polynomial
open FusionWidePhysical (V)

abbrev Layers := List (ℤ × ℂ)

def actual (q : ℂ) (r : ℤ × ℂ) := q^r.1*r.2

/-- One complete list of physical Baxter roots, recording multiplicity. -/
def Marks (q : ℂ) (xs : Layers) (A : ℂ[X]) : Prop :=
  ((xs.map (actual q) : List ℂ) : Multiset ℂ) = A.roots

def unit (q Y : ℂ) (e : ℤ) (r : ℤ × ℂ) := 1-q^(e-r.1)*Y/r.2
def shallow (q Y : ℂ) (e : ℤ) (xs : Layers) :=
  (xs.map (fun r => if r.1<e then unit q Y e r else 1)).prod
def middle (Y : ℂ) (e : ℤ) (xs : Layers) :=
  (xs.map (fun r => if r.1=e then 1-Y/r.2 else 1)).prod
def deep (q Y : ℂ) (e : ℤ) (xs : Layers) :=
  (xs.map (fun r => if e<r.1 then unit q Y e r else 1)).prod

private theorem unshift {q : ℂ} (nq : q≠0) (Y : ℂ) (e : ℤ) (r : ℤ × ℂ) :
    unit q Y (e+1) r=unit q (q*Y) e r := by
  unfold unit
  rw [show e+1-r.1=(e-r.1)+1 by omega,zpow_add₀ nq,zpow_one]
  ring

/-- On shifting one layer only the roots at the preceding equality are added. -/
theorem shallow_step {q : ℂ} (nq : q≠0) (Y : ℂ) (e : ℤ) (xs : Layers) :
    shallow q Y (e+1) xs = shallow q (q*Y) e xs * middle (q*Y) e xs := by
  induction xs with
  | nil => simp [shallow,middle]
  | cons r xs ih =>
    change (if r.1<e+1 then unit q Y (e+1) r else 1)*shallow q Y (e+1) xs =
      ((if r.1<e then unit q (q*Y) e r else 1)*shallow q (q*Y) e xs)*
      ((if r.1=e then 1-q*Y/r.2 else 1)*middle (q*Y) e xs)
    rw [ih,unshift nq]
    rcases lt_trichotomy r.1 e with h|h|h
    · simp [h,show r.1<e+1 by omega,h.ne];ring
    · simp [h,unit]; ring
    · simp [show ¬r.1<e+1 by omega,show ¬r.1<e by omega,h.ne']

private theorem mark_eval {A : ℂ[X]} (mon : A.Monic) {q : ℂ} {xs : Layers} (mark : Marks q xs A)
    (X : ℂ) : A.eval X=(xs.map (fun r => X-actual q r)).prod := by
  rw [(IsAlgClosed.splits A).eval_eq_prod_roots_of_monic mon,←mark]
  simp [Function.comp_def]

/-- The full unshifted Baxter denominator is recovered at every probe, including
zeros. A(0)=1 fixes the scalar discarded in the normalized linear factors. -/
theorem physical_factorization {A : ℂ[X]} (mon : A.Monic) (a0 : A.eval 0=1)
    {q : ℂ} (nq : q≠0) {xs : Layers} (mark : Marks q xs A) (nz : ∀ r∈xs, r.2≠0)
    (e : ℤ) (Y : ℂ) :
    A.eval (q^e*Y) = shallow q Y e xs * middle Y e xs * deep q Y e xs := by
  have algebra (ys : Layers) (ne : ∀ r∈ys, r.2≠0) :
      (ys.map (fun r => q^e*Y-actual q r)).prod =
      (ys.map (fun r => (0:ℂ)-actual q r)).prod *
      (shallow q Y e ys * middle Y e ys * deep q Y e ys) := by
    induction ys with
    | nil => simp [shallow,middle,deep]
    | cons r ys ih =>
      have nr := ne r (by simp)
      have elem : q^e*Y-actual q r= -(actual q r)*unit q Y e r := by
        unfold actual unit
        rw [zpow_sub₀ nq]
        field_simp [nr,zpow_ne_zero r.1 nq]
        ring
      have pieces : unit q Y e r=
          (if r.1<e then unit q Y e r else 1)*(if r.1=e then 1-Y/r.2 else 1)*
          (if e<r.1 then unit q Y e r else 1) := by
        rcases lt_trichotomy r.1 e with h|h|h
        · simp [h,h.ne,show ¬e<r.1 by omega]
        · simp [h,unit]
        · simp [h,h.ne',show ¬r.1<e by omega]
      simp only [List.map_cons,List.prod_cons]
      rw [elem,pieces,ih (fun r h => ne r (by simp [h]))]
      change _=(_*_)* (((if r.1<e then unit q Y e r else 1)*shallow q Y e ys)*
        ((if r.1=e then 1-Y/r.2 else 1)*middle Y e ys)*
        ((if e<r.1 then unit q Y e r else 1)*deep q Y e ys))
      ring
  have e0 := mark_eval mon mark 0
  rw [a0] at e0
  rw [mark_eval mon mark,algebra xs nz,←e0,one_mul]

def G (L : ℕ) (q Y : ℂ) (j : ℤ) (xs : Layers) :=
  (1-q^j*Y)^(2*L+1) / ((1+q^j*Y)*shallow q Y (j-1) xs*shallow q Y (j+1) xs)

theorem physical_row (L : ℕ) {A : ℂ[X]} (mon : A.Monic) (a0 : A.eval 0=1)
    {q : ℂ} (nq : q≠0) {xs : Layers} (mark : Marks q xs A) (nz : ∀ r∈xs, r.2≠0)
    (j : ℤ) (Y : ℂ) :
    V L q A j Y = -2*G L q Y j xs /
      (middle Y (j-1) xs * middle Y (j+1) xs * deep q Y (j-1) xs * deep q Y (j+1) xs) := by
  unfold V G
  rw [physical_factorization mon a0 nq mark nz,physical_factorization mon a0 nq mark nz,
    show q^j*Y-1= -(1-q^j*Y) by ring,Odd.neg_pow (by exact ⟨L,by omega⟩ : Odd (2*L+1))]
  simp only [div_eq_mul_inv,mul_inv_rev,add_comm (q^j*Y) 1]
  ring

theorem G_step (L : ℕ) {q : ℂ} (nq : q≠0) (Y : ℂ) (j : ℤ) (xs : Layers) :
    G L q Y (j+1) xs=G L q (q*Y) j xs /
      (middle (q*Y) (j-1) xs * middle (q*Y) (j+1) xs) := by
  unfold G
  rw [show j+1-1=(j-1)+1 by omega,shallow_step nq,shallow_step nq Y (j+1),
    zpow_add₀ nq,zpow_one,mul_assoc]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def reflectedMiddle (Y : ℂ) (e : ℤ) (xs : Layers) :=
  (xs.map fun r => if r.1=e then 1-Y*r.2 else 1).prod

def reflectedDeep (q Y : ℂ) (e : ℤ) (xs : Layers) :=
  (xs.map fun r => if e<r.1 then 1-q^(r.1-e)*r.2*Y else 1).prod

def innerFactor (q Y : ℂ) (j : ℤ) (xs : Layers) :=
  (if Even j then 1+Y else 1) * reflectedMiddle Y (j+1) xs *
    reflectedDeep q Y (j-1) xs * reflectedDeep q Y (j+1) xs

def J0 (J : ℂ[X]) (Y : ℂ) := J.eval Y / J.eval 0

/-- The previous inner comparison, computed with the G from the physical A. -/
def Xi (L : ℕ) (q Y : ℂ) (j : ℤ) (xs : Layers) (J : ℂ[X]) :=
  innerFactor q Y j xs * G L q Y j xs / (middle Y (j-1) xs * J0 J Y)

/-- The compressed expression for G_{j+1} contains no root of layer j-1.
The nonzero inputs concern only the actual preceding row at the shifted probe. -/
theorem compressed (L : ℕ) {q : ℂ} (nq : q≠0) (Y : ℂ) (j : ℤ) (xs : Layers) (J : ℂ[X])
    (nzJ : J0 J (q*Y)≠0) (regular : innerFactor q (q*Y) j xs ≠0) :
    G L q Y (j+1) xs =
      J0 J (q*Y) * Xi L q (q*Y) j xs J /
      (innerFactor q (q*Y) j xs*middle (q*Y) (j+1) xs) := by
  rw [G_step L nq]
  unfold Xi
  generalize middle (q*Y) (j-1) xs=a
  generalize middle (q*Y) (j+1) xs=b
  generalize innerFactor q (q*Y) j xs=h at regular ⊢
  generalize J0 J (q*Y)=c at nzJ ⊢
  generalize G L q (q*Y) j xs=g
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
    _ = g*(b⁻¹*a⁻¹)*(h*h⁻¹)*(c*c⁻¹) := by rw [mul_inv_cancel₀ regular,mul_inv_cancel₀ nzJ];ring
    _ = _ := by ring

/-- The constant coefficient of the physical polynomial already excludes zero
from the normalized root list. -/
theorem marked_nonzero {A : ℂ[X]} (mon : A.Monic) (a0 : A.eval 0=1)
    {q : ℂ} {xs : Layers} (mark : Marks q xs A) : ∀ r∈xs, r.2≠0 := by
  intro r hr eq
  have zero_mem : (0:ℂ)∈A.roots := by
    rw [←mark]
    exact (List.mem_map.mpr ⟨r,hr,by simp [actual,eq]⟩ : (0:ℂ)∈xs.map (actual q))
  have isroot := (Polynomial.mem_roots mon.ne_zero).mp zero_mem
  change A.eval 0=0 at isroot
  rw [a0] at isroot
  exact one_ne_zero isroot

/-- The actual rational row with its whole shallow product expressed through
the preceding inner comparison, at regular probes. -/
theorem physical_row_compressed (L : ℕ) {A : ℂ[X]} (mon : A.Monic) (a0 : A.eval 0=1)
    {q : ℂ} (nq : q≠0) {xs : Layers} (mark : Marks q xs A)
    (j : ℤ) (Y : ℂ) (J : ℂ[X]) (nzJ : J0 J (q*Y)≠0) (regular : innerFactor q (q*Y) j xs ≠0) :
    V L q A (j+1) Y =
      -2*(J0 J (q*Y)*Xi L q (q*Y) j xs J /
        (innerFactor q (q*Y) j xs*middle (q*Y) (j+1) xs)) /
      (middle Y ((j+1)-1) xs * middle Y ((j+1)+1) xs *
        deep q Y ((j+1)-1) xs * deep q Y ((j+1)+1) xs) := by
  rw [physical_row L mon a0 nq mark (marked_nonzero mon a0 mark),compressed L nq Y j xs J nzJ regular]

end XXZ.FusionPhysicalShallowShift
