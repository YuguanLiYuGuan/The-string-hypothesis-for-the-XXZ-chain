import XXZ.PhaseThreeRadiusAllRows
import XXZ.PhaseThreeRadiusFinite
import XXZ.PhaseThreeFrozenMass

/-! Compare the numerators in ../lean/XXZ/FusionPhysicalAnnulus and
    PhaseThreeAtSignBare. The monic factor of the open annulus is unchanged
    by clearing the negative powers of q and removing the factors of deeper
    roots. We use StepElevenBase.allEleven at the two prescribed radii. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace XXZ.Arithmetic.Exterior.Window

def shell (P : ℂ[X]) (a b : ℝ) : Multiset ℂ :=
  P.roots.filter (fun z => a < ‖z‖ ∧ ‖z‖ < b)

def block (P : ℂ[X]) : ℂ[X] :=
  Step61.Fixed.Anchor.occ (shell P (1/256) 256)

theorem block_monic (P : ℂ[X]) : (block P).Monic :=
  Step61.Fixed.Anchor.occ_monic _

theorem block_roots (P : ℂ[X]) : (block P).roots = shell P (1/256) 256 :=
  Step61.Fixed.Anchor.occ_roots _

open Step61.Fixed.Comparison
open FusionPhysicalAnnulus FusionPhysicalShallowShift
open FusionPhysicalFrozenShift (height height_iff)
open FusionPhysicalRowInduction (Active Source)
open FusionPhysicalInteriorBound (PhysicalRow)
variable {n : ℕ} {q : ℂ} {A B : ℂ[X]} {f : Fin (2*n) → ℤ}

def layers (f : Fin (2*n) → ℤ) (v : Fin (2*n) → ℂ) : Layers :=
  List.ofFn fun i => (f i, v i)

theorem source {v : Fin (2*n) → ℂ} (eq : Equations (2*n) q A B)
    (roots : A.roots = univ.val.map (fun j => q^(f j)*v j))
    (bounds : ∀ i, 1/2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2) :
    Source (2*n) q A B (layers f v) := by
  refine ⟨eq.positive,eq.monic,eq.exact_degree,eq.origin,eq.reciprocal,eq.wronskian,?_,?_⟩
  · rw [Marks,layers,roots,Fin.univ_val_map,List.map_ofFn]
    rfl
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact bounds i

theorem active (v : Fin (2*n) → ℂ) {j : ℕ} (h : 0 < height f j) : Active (layers f v) j := by
  obtain ⟨i,hi⟩ := (height_iff j).mp h
  exact ⟨(f i,v i),List.mem_ofFn.mpr ⟨i,rfl⟩,by dsimp; omega⟩

theorem order_eq (r : ℕ) (v : Fin (2*n) → ℂ) :
    order q (r+1) (layers f v) = countHoles f r := by
  simp only [order,countHoles,tails,selected,List.length_append,List.length_map,FusionPhysicalSmallerEndpoint.count_filter,
    layers,List.map_ofFn,List.sum_ofFn,Function.comp_apply,decide_eq_true_eq,height]
  rw [←mul_add,←sum_add_distrib,←sum_add_distrib]
  congr 2
  apply sum_congr rfl
  intro i _
  unfold edge
  split_ifs <;> omega

private def scaleAt (q : ℂ) (j i : ℕ) : ℂ :=
  if idx j i < 0 then q^(idx j i) else 1

private theorem U_eq (j : ℕ) : U j = Fused.AtSign.U j := by
  simp only [U,Fused.AtSign.U,add_comm (1:ℂ[X])]

private theorem scaled (nq : q ≠ 0) (j i : ℕ) :
    bareD j i q = C (scaleAt q j i) * Fused.AtSign.den q (idx j i) ∧
    bareN j i q = C (scaleAt q j i) * Fused.AtSign.num q j (idx j i) := by
  unfold bareD bareN scaleAt Fused.AtSign.den Fused.AtSign.num
  rw [U_eq]
  rcases lt_trichotomy (idx j i) 0 with h | h | h
  · have eq : C (q^(idx j i)) * C (q^(-idx j i)) = (1 : ℂ[X]) := by
      rw [←map_mul,zpow_neg,mul_inv_cancel₀ (zpow_ne_zero _ nq),map_one]
    simp only [ite_eq_left h,ite_eq_right h.ne]
    constructor
    · rw [mul_add,eq]
    · linear_combination 2*Fused.AtSign.U j*eq
  · simp [h]
  · simp [h,h.ne',h.asymm,mul_assoc]

private def scaleRow (q : ℂ) (j : ℕ) := ∏ i ∈ range (j+1), C (scaleAt q j i)

private theorem scaled_sum (nq : q ≠ 0) (j : ℕ) :
    bareSum j q = scaleRow q j * Fused.AtSign.N q j := by
  rw [bareSum,Fused.AtSign.N,mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [(scaled nq j i).2,fun k => (scaled nq j k).1,prod_mul_distrib]
  rw [scaleRow,←mul_prod_erase _ _ hi]
  ring

private theorem scaled_poly (nq : q ≠ 0) (r : ℕ) (xs : Layers) :
    ∃ c : ℂ, N (r+1) q A B xs =
      C c * pairs (tails q (r+1) xs) * numerator n q A B r := by
  let j := r+1
  let a := (-2:ℂ)⁻¹ * q^((j+1)*(2*n))
  let g := ∏ i ∈ range (j+1), scaleAt q j i
  have common : scaleRow q j = C g := by simp only [scaleRow,g,map_prod]
  have prod : bareProd j q = C g * Fused.AtSign.D q j := by
    rw [bareProd,Fused.AtSign.D,←common,scaleRow]
    simp only [fun k => (scaled nq j k).1,prod_mul_distrib]
  have nz : a ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nq)
  let c := normConstant q j xs * g / a
  have eq : C c * C a = C (normConstant q j xs) * C g := by
    rw [←map_mul,←map_mul]
    exact congrArg C (div_mul_cancel₀ _ nz)
  refine ⟨c,?_⟩
  simp only [N,numerator,U_eq,scaled_sum nq]
  rw [prod,common]
  generalize (shiftP q (-(edge j)) B * shiftP q (edge j) A -
      shiftP q (edge j) B * shiftP q (-(edge j)) A) = t
  change _ = C c * _ * (C a * _)
  rw [show ∀ u v : ℂ[X], C c * u * (C a * v) = (C c * C a) * u * v from by intros; ring,eq]
  ring

private theorem tails_off (nq : q ≠ 0) (sm : ‖q‖ ≤ 1/4294967296)
    {xs : Layers} (bounds : ∀ a ∈ xs, 1/2 ≤ ‖a.2‖ ∧ ‖a.2‖ ≤ 2)
    (j : ℕ) (y : ℂ) (ly : 1/256 < ‖y‖) (uy : ‖y‖ < 256) :
    (pairs (tails q j xs)).eval y ≠ 0 := by
  have ny : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have iy : (1:ℝ)/256 ≤ ‖y⁻¹‖ := by
    rw [norm_inv,one_div]
    exact (inv_le_inv₀ (by norm_num : (0:ℝ)<256) (norm_pos_iff.mpr ny)).mpr uy.le
  have good (e : ℤ) (a : ℤ × ℂ) (ha : a ∈ xs) (hlt : e < a.1) :
      (pair (rootAt q e a)).eval y ≠ 0 := by
    have ne (v : ℂ) (lv : 1/256 ≤ ‖v‖) (iv : 1/256 ≤ ‖v⁻¹‖) : rootAt q e a ≠ v :=
      off_layer nq (by linarith) (by linarith) (sub_ne_zero.mpr hlt.ne')
        (bounds _ ha).1 (bounds _ ha).2 lv iv
    simp only [pair,eval_mul,eval_sub,eval_X,eval_C,eval_one]
    refine mul_ne_zero (sub_ne_zero.mpr (ne _ ly.le iy).symm) ?_
    intro zero
    apply ne _ iy (by simpa using ly.le)
    field_simp
    linear_combination -zero
  rw [pairs,eval_list_prod]
  apply List.prod_ne_zero
  intro eq
  obtain ⟨p,hp,pe⟩ := List.mem_map.mp eq
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
  rcases List.mem_append.mp hb with h | h <;>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h <;>
    obtain ⟨ha,lt⟩ := List.mem_filter.mp ha <;>
    exact good _ a ha (of_decide_eq_true lt) pe

theorem block_eq {r : ℕ} {xs : Layers}
    (src : Source (2*n) q A B xs) (nq : q ≠ 0) (sm : ‖q‖ ≤ 1/4294967296)
    (nz : N (r+1) q A B xs ≠ 0) :
    (block (numerator n q A B r)).roots =
      FusionWronskianRootShell.shell (N (r+1) q A B xs) (1/256) 256 := by
  obtain ⟨c,eq⟩ := scaled_poly (n:=n) (A:=A) (B:=B) nq r xs
  rw [eq] at nz
  have empty : shell (pairs (tails q (r+1) xs)) (1/256) 256 = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro y hy b
    exact tails_off nq sm src.shell _ y b.1 b.2 (isRoot_of_mem_roots hy)
  rw [block_roots,shell,FusionWronskianRootShell.shell,eq,roots_mul nz,
      roots_mul (left_ne_zero_of_mul nz),roots_C,zero_add,Multiset.filter_add]
  unfold shell at empty
  rw [empty,zero_add]

theorem physical_rows {r : ℕ} {v : Fin (2*n) → ℂ}
    (src : Source (2*n) q A B (layers f v)) (nq : q ≠ 0) (sm : ‖q‖ ≤ 1/4294967296)
    (hr : 0 < height f (r+1)) :
    ∀ j ≤ r+1, PhysicalRow (2*n) j q A B (layers f v) (1/256) (1/16) :=
  FusionPhysicalAllRows.allEleven src nq rfl (by linarith) (active v hr)

/-- The physical degree and the first strict bounds on all roots in the
    annulus. The narrower bounds of StepElevenRow are a separate estimate. -/
theorem degree_and_location (f : Fin (2*n) → ℤ) (r : ℕ) (hr : 0 < height f (r+1))
    (eq : Equations (2*n) q A B) (nq : q ≠ 0) (sm : ‖q‖ ≤ 1/4294967296)
    (seed : Seed q A f) :
    let K := block (numerator n q A B r)
    K.natDegree = countHoles f r ∧ (∀ z ∈ K.roots, 1/128 < ‖z‖ ∧ ‖z‖ < 128) := by
  obtain ⟨v,roots,bounds⟩ := seed
  let xs := layers f v
  have src := source eq roots bounds
  have row := physical_rows src nq sm hr (r+1) le_rfl
  obtain ⟨J,K,mj,dj,sj,loc,fac,_,_,unit,_⟩ := FusionWronskianNormalized.normalized row
  have nz : N (r+1) q A B xs ≠ 0 := by
    rw [fac]
    refine mul_ne_zero mj.ne_zero ?_
    intro zero
    apply (unit 1 (by norm_num [FusionWronskianNormalized.Band])).1
    simp [zero]
  have b := block_eq src nq sm nz
  norm_num at sj
  have e : block (numerator n q A B r) = J := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (block_monic _),
        (IsAlgClosed.splits _).eq_prod_roots_of_monic mj,b,sj]
  dsimp only
  rw [e,dj,order_eq]
  refine ⟨rfl,?_⟩
  intro z hz
  have h := loc z hz
  norm_num at h ⊢
  exact h

end XXZ.Arithmetic.Exterior.Window

