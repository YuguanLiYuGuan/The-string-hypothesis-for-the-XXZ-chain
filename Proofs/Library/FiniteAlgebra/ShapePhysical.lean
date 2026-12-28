import XXZ.PhaseThreeShapeSpectral
import XXZ.BetheJointEigenvalue

/-! Step 40 §4 at q=0. The zero-exchange gates are diagonal.
Taking the auxiliary trace gives (2−Y)(1−Y)^W. Reuse Step37FirstOrder's
separation of the auxiliary bond from the physical ones. -/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.Step42.Shape

open Step33 Step37 Matrix Polynomial

variable {L m : ℕ}

private def bit (j : Fin L) (S : Conf L) : ℕ :=
  if j.castSucc ∈ S ↔ j.succ ∈ S then 0 else 1

private def allWalls (S : Conf L) := ∑ j : Fin L, bit j S

private theorem row_zero (c : ℂ) :
    row (L := L) 1 0 c = diagonal (fun S => c ^ allWalls S) := by
  have hg (j : Fin L) : gate 1 0 c j = diagonal (fun S => c ^ bit j S) := by
    ext S T
    by_cases h : S = T
    · subst T
      rw [tr_gate_apply,diagonal_apply_eq,ite_eq_left rfl,bit]
      split <;> simp
    simp [tr_gate_apply,h]
  have he (l : List (Fin L)) : (l.map (gate 1 0 c)).prod =
      diagonal (fun S => c ^ (l.map (fun j => bit j S)).sum) := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons,List.prod_cons,ih,hg,diagonal_mul_diagonal]
      congr 1
      funext S
      rw [List.map_cons,List.sum_cons,pow_add]
  simpa only [Step37.row,allWalls,List.map_ofFn,List.sum_ofFn,Function.comp_def,id_eq] using
    he (List.ofFn (id : Fin L → Fin L))

private theorem double_zero (L : ℕ) (c : ℂ) :
    doubleRow (L := L) 1 0 c = diagonal (fun S => (c^2) ^ allWalls S) := by
  rw [doubleRow,row_zero,diagonal_transpose,diagonal_mul_diagonal]
  congr 1
  funext S
  rw [← sq,← pow_mul,← pow_mul,mul_comm]

private theorem walls_split (hL : 1 ≤ L) (s : Sector L m) (S : Conf L)
    (hs : ∀ i : Fin L, i.succ ∈ S ↔ i ∈ s.val) :
    allWalls S = bit (fo_z hL) S + domainWallCount s := by
  rw [allWalls,fo_sum_split hL]
  congr 1
  change (∑ j : Fin (L-1), bit (fo_r j) S) =
    ∑ j : Fin (L-1), if fo_l j ∈ s.val ↔ fo_r j ∈ s.val then 0 else 1
  simp only [bit,fo_castSucc_r,hs]

theorem transfer_zero (m : ℕ) (hL : 1 ≤ L) (c : ℂ) :
    transfer (L := L) (M := m) 1 0 c =
      diagonal (fun s => (1+c^2)*(c^2)^domainWallCount s) := by
  ext s t
  simp only [tr_transfer_apply,double_zero,diagonal_apply,fo_lift_inj,fo_insert_lift_inj]
  by_cases h : s = t
  · subst t
    simp only [ite_true]
    rw [walls_split hL s _ (fo_succ_mem_lift s),walls_split hL s _ (fo_succ_mem_insert_lift s)]
    simp only [bit,fo_castSucc_z,fo_zero_notMem_lift,fo_succ_mem_lift,mem_insert_self,
      fo_succ_mem_insert_lift]
    by_cases hj : fo_z hL ∈ s.val <;> simp [hj,pow_add] <;> ring
  simp [h]

def pencil (n : ℕ) (Y : ℂ) :=
  WallMatch.atY (2*n) n (X : ℂ[X]) (C Y)

theorem pencil_eval (n : ℕ) (Y q : ℂ) (hq : q ≠ 0) :
    (pencil n Y).map (evalRingHom q) =
      (transferPoly n).map (tr_ev (q+q⁻¹) (q*Y)) := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq ((1-Y)*(1-q^2*Y)) (by decide : 0 < 2)
  have he : c^2 = 1 - (q+q⁻¹)*(q*Y) + (q*Y)^2 := by
    rw [hc]
    field_simp
    ring
  have hw : c^2 = evalRingHom q ((1-C Y)*(1-X^2*C Y)) := by
    simpa only [coe_evalRingHom,eval_mul,eval_sub,eval_one,eval_C,eval_pow,eval_X] using hc
  rw [tr_transferPoly_ev _ _ _ he,pencil,WallMatch.atY,
    WallMatch.reduced_eval _ _ _ _ _ _ hw]
  simp only [coe_evalRingHom,eval_mul,eval_C,eval_X]

theorem pencil_zero {n : ℕ} (hn : 2 ≤ n) (Y : ℂ) :
    (pencil n Y).map (evalRingHom 0) =
      diagonal (fun s => (2-Y)*(1-Y)^domainWallCount s) := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (1-Y) (by decide : 0 < 2)
  have hw : c^2 = evalRingHom (0:ℂ) ((1-C Y)*(1-X^2*C Y)) := by simpa using hc
  rw [pencil,WallMatch.atY,WallMatch.reduced_eval _ _ _ _ _ _ hw]
  simp only [coe_evalRingHom,eval_mul,eval_X,zero_mul]
  rw [transfer_zero n (by omega),hc,show 1+(1-Y)=2-Y by ring]

theorem pencil_limit {n : ℕ} (hn : 2 ≤ n) (Y : ℂ) (q : Sequence) :
    Tendsto (fun i => (transferPoly n).map (tr_ev (q.q i+(q.q i)⁻¹) (q.q i*Y))) atTop
      (𝓝 (diagonal (fun s => (2-Y)*(1-Y)^domainWallCount s))) := by
  rw [← pencil_zero hn]
  apply tendsto_pi_nhds.mpr
  intro w
  apply tendsto_pi_nhds.mpr
  intro k
  apply (((pencil n Y w k).continuous.tendsto 0).comp q.limit).congr'
  filter_upwards with i
  rw [← pencil_eval n Y _ (q.ne i)]
  rfl

end XXZ.Step42.Shape

/-! For h=1 the auxiliary edge need not cost anything in the bound.
A swap contributes two, paying both its own wall and the possible
disappearance of the next one. -/
namespace XXZ.Step42.WallMatch

open Step37 Polynomial

private theorem pass_one {b : Bool} {w : List Bool} {c : ℕ} (p : Pass 1 b w c) :
    w.count true ≤ c + (if b then 1 else 0) := by
  induction p with
  | nil b => simp
  | equal b _ ih | stay b _ ih | swap b _ ih =>
    cases b <;> simp at ih ⊢ <;> omega

section
variable {R : Type*} [CommRing R] {L m : ℕ} {r t c : R}

private theorem row_one_dvd (ht : r^2 ∣ t) (hc : r^1 ∣ c) (u : R)
    (s : Sector L m) (S T : Conf L) (hs : ∀ i : Fin L, i.succ ∈ S ↔ i ∈ s.val) :
    r ^ domainWallCount s ∣ row u t c S T := by
  refine suffix_dvd ht hc u T (fun i => i) 0 (by simp) S (spins _ S 0) false
    (spins L s.val) (by simp) (fun i => by simp [spins,hs]) _ ?_
  intro k hk
  cases L with
  | zero => simp [domainWallCount]
  | succ n =>
    rw [List.ofFn_succ,marks] at hk
    have hp : PathCost 1 s k := by
      refine ⟨spins _ S 0 != spins _ s.val 0, ?_⟩
      rw [List.ofFn_succ,walls]
      exact hk
    obtain ⟨b,hb⟩ := hp
    have := pass_one hb
    rw [List.count_cons,walls_eq_domain] at this
    simp only [Bool.false_eq_true,ite_false] at this
    omega

private theorem transfer_one_dvd (ht : r^2 ∣ t) (hc : r^1 ∣ c) (u : R) (s s' : Sector L m) :
    r ^ (domainWallCount s + domainWallCount s') ∣ transfer u t c s s' := by
  have hd (S T : Conf L) (hs : ∀ i : Fin L, i.succ ∈ S ↔ i ∈ s.val)
      (ht' : ∀ i : Fin L, i.succ ∈ T ↔ i ∈ s'.val) :
      r ^ (domainWallCount s + domainWallCount s') ∣ doubleRow u t c S T := by
    rw [doubleRow,Matrix.mul_apply,pow_add]
    apply Finset.dvd_sum
    intro U _
    exact mul_dvd_mul (row_one_dvd ht hc u s S U hs) (row_one_dvd ht hc u s' T U ht')
  rw [tr_transfer_apply]
  exact dvd_add (hd _ _ (tr_succ_mem_lift s) (tr_succ_mem_lift s'))
    (hd _ _ (by simp [tr_succ_mem_lift]) (by simp [tr_succ_mem_lift]))

private theorem det_one_dvd (L m : ℕ) (ht : r^2 ∣ t) (hc : r^1 ∣ c) (u : R) :
    r ^ (2 * ∑ s : Sector L m, domainWallCount s) ∣ (transfer (L := L) (M := m) u t c).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have he : 2 * ∑ s : Sector L m, domainWallCount s =
      ∑ s, (domainWallCount (σ s) + domainWallCount s) := by
    rw [sum_add_distrib,Equiv.sum_comp σ (domainWallCount),two_mul]
  rw [he,← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun s _ => transfer_one_dvd ht hc u _ _

end

private theorem atY_one_dvd {R : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R]
    (L m : ℕ) (q u : R) :
    q ^ (∑ s : Sector L m, domainWallCount s) ∣ (atY L m q (1-u*q^1)).det := by
  let Y := 1-u*q^1
  apply descend q
  intro S _ f r hr
  apply descend (f (u * (1-q^2*Y)))
  intro T _ g v hv
  let φ := g.comp f
  let a := g r
  have ha : a^2 = φ q := by rw [show a = g r from rfl,← map_pow,hr]; rfl
  have hc : (a^1*v)^2 = φ ((1-Y)*(1-q^2*Y)) := by
    have hY : 1-Y = u*q^1 := by unfold Y; ring
    rw [mul_pow,← pow_mul,mul_comm 1 2,pow_mul,ha,hY,hv]
    change φ q ^ 1 * φ (u * (1-q^2*Y)) = _
    simp only [map_mul,map_pow]
    ring
  change φ (q ^ (∑ s : Sector L m, domainWallCount s)) ∣ φ (atY L m q Y).det
  rw [map_pow,← ha,← pow_mul,RingHom.map_det,RingHom.mapMatrix_apply,atY,
    reduced_eval L m _ _ φ _ hc]
  exact det_one_dvd L m (r := a)
    (by rw [map_mul,ha]; exact dvd_mul_right _ _) (dvd_mul_right _ _) 1

theorem half_one (n : ℕ) (u : ℂ) :
    ∃ p : ℂ[X], ∀ q : ℂ, q ≠ 0 →
      ((transferPoly n).map (tr_ev (q+q⁻¹) (q*(1-u*q^1)))).det =
        q ^ (∑ s : Step33.Word n, domainWallCount s) * p.eval q := by
  obtain ⟨p,hp⟩ := atY_one_dvd (2*n) n X (C u)
  change (atScale 1 (2*n) n u).det = _ at hp
  refine ⟨p,fun q hq => ?_⟩
  have he := RingHom.map_det (evalRingHom q) (atScale 1 (2*n) n u)
  rw [RingHom.mapMatrix_apply,atScale_eval 1 n u q hq,hp] at he
  rw [← he,coe_evalRingHom,eval_mul,eval_pow,eval_X]

end XXZ.Step42.WallMatch

/-! Compare powers at Y=1. Spectral membership persists by the
project's Bethe.transfer_spectrum_of_tendsto. A fixed-row argument
bounds a, and a determinant argument gives its exact sum. -/

namespace XXZ.Step42.Shape

open Step22 Step33 Step37 Matrix Step61.Fixed.Comparison

private theorem power_le {x y : ℕ} (q : Sequence) {f g : ℕ → ℂ} {a b : ℂ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) (hb : b ≠ 0)
    (he : ∃ᶠ i in atTop, f i*q.q i^x = g i*q.q i^y) : x ≤ y := by
  by_contra! hl
  have h := hf.mul (q.limit.pow (x-y))
  rw [zero_pow (show x-y ≠ 0 by omega),mul_zero] at h
  apply hb
  apply tendsto_nhds_unique_of_frequently_eq hg h
  refine he.mono fun i hi => ?_
  apply mul_right_cancel₀ (pow_ne_zero y (q.ne i))
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel hl.le,hi]

namespace Roots
variable {n H : ℕ} (r : Roots n H)

def rest (w : Word n) (Y : ℂ) := 2 * ∏ j, (1-r.z₀ w j * Y)

theorem rest_ne (w : Word n) : r.rest w 1 ≠ 0 := by
  unfold rest
  simp only [mul_one]
  exact mul_ne_zero two_ne_zero (prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (r.z_ne w j).symm)

theorem rest_limit (w : Word n) :
    Tendsto (fun i => r.rest w (1-r.q.q i)) atTop (𝓝 (r.rest w 1)) := by
  have hc : Continuous (r.rest w) := by unfold rest; fun_prop
  exact (hc.tendsto 1).comp (by simpa using r.q.limit.const_sub 1 :
    Tendsto (fun i => 1-r.q.q i) atTop (𝓝 1))

theorem scalar_limit (w : Word n) (Y : ℂ) :
    Tendsto (fun i => scalar (r.τ i) w (r.q.q i * Y)) atTop
      (𝓝 (r.rest w Y * (1-Y)^r.a w)) := by
  have ht : Tendsto (fun i => 2*∏ j, (1-r.z w j i * Y)) atTop (𝓝 (r.rest w Y)) :=
    (tendsto_finsetProd _ (fun j _ => ((r.z_lim w j).mul_const Y).const_sub 1)).const_mul 2
  have hu := tendsto_finsetProd (univ : Finset (Fin (r.a w)))
    (fun j _ => ((r.y_lim w j).mul_const Y).const_sub 1)
  simp only [one_mul,prod_const,card_univ,Fintype.card_fin] at hu
  exact (ht.mul hu).congr' (.of_forall fun i => (r.factor w i Y).symm)

theorem limiting_value (hn : 2 ≤ n) (w : Word n) (Y : ℂ) :
    ∃ s : Word n, r.rest w Y * (1-Y)^r.a w = (2-Y)*(1-Y)^domainWallCount s := by
  have hs := Bethe.transfer_spectrum_of_tendsto (pencil_limit hn Y r.q) (r.scalar_limit w Y)
  have he := hs (.of_forall fun i => by
    obtain ⟨v,hv⟩ := r.joint i
    apply (WallExchange.spectrum_mulVec_iff _ _).mpr
    refine ⟨v w,v.ne_zero w,?_⟩
    simp only [← opC_sum,sum_mulVec,smul_mulVec,hv,smul_smul,← Finset.sum_smul,scalar])
  obtain ⟨x,hx,hv⟩ := (WallExchange.spectrum_mulVec_iff _ _).mp he
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hx
  have hh := congrFun hv s
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at hh
  exact ⟨s,(mul_right_cancel₀ hs hh).symm⟩

theorem exists_wall (hn : 2 ≤ n) (w : Word n) :
    ∃ s : Word n, r.a w = domainWallCount s := by
  have ht : Tendsto (fun i => 2-(1-r.q.q i)) atTop (𝓝 (1:ℂ)) := by
    convert (r.q.limit.const_sub 1).const_sub 2 using 2
    norm_num
  have he : ∃ s : Word n, ∃ᶠ i in atTop,
      r.rest w (1-r.q.q i)*r.q.q i^r.a w =
      (2-(1-r.q.q i))*r.q.q i^domainWallCount s := by
    apply frequently_exists.mp
    exact (Eventually.of_forall fun i => by
      simpa only [sub_sub_cancel] using r.limiting_value hn w (1-r.q.q i)).frequently
  obtain ⟨s,hs⟩ := he
  exact ⟨s,le_antisymm (power_le r.q (r.rest_limit w) ht one_ne_zero hs)
    (power_le r.q ht (r.rest_limit w) (r.rest_ne w) (hs.mono fun _ hi => hi.symm))⟩

theorem a_le (hn : 2 ≤ n) (w : Word n) : r.a w ≤ 2*n := by
  obtain ⟨s,hs⟩ := r.exists_wall hn w
  rw [hs]
  have he : domainWallCount s =
      ∑ j : Fin (2*n-1), if (fo_l j ∈ s.val ↔ fo_r j ∈ s.val) then 0 else 1 := rfl
  rw [he]
  calc
    _ ≤ ∑ _j : Fin (2*n-1), 1 := sum_le_sum fun _ _ => by split <;> omega
    _ ≤ 2*n := by simp

theorem det_fixed (hn : 2 ≤ n) (Y : ℂ) :
    (∏ w, r.rest w Y) * (1-Y)^(∑ w, r.a w) =
      (∏ _ : Word n, (2-Y)) * (1-Y)^(∑ w : Word n, domainWallCount w) := by
  have hl := ((continuous_id.matrix_det : Continuous (Matrix.det : Sq n ℂ → ℂ)).continuousAt.tendsto.comp
    (pencil_limit hn Y r.q))
  simp only [id_eq,Matrix.det_diagonal] at hl
  have he := tendsto_finsetProd univ (fun w _ => r.scalar_limit w Y)
  rw [← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib,← prod_mul_distrib]
  exact tendsto_nhds_unique_of_forall he hl fun i => ((r.joint i).det _).symm

theorem total_walls (hn : 2 ≤ n) : ∑ w, r.a w = ∑ w : Word n, domainWallCount w := by
  have hl := tendsto_finsetProd univ (fun w _ => r.rest_limit w)
  have ht : Tendsto (fun i => 2-(1-r.q.q i)) atTop (𝓝 (1:ℂ)) := by
    convert (r.q.limit.const_sub 1).const_sub 2 using 2
    norm_num
  have hg := tendsto_finsetProd (univ : Finset (Word n)) (fun _ _ => ht)
  have he : ∃ᶠ i in atTop, (∏ w, r.rest w (1-r.q.q i)) * r.q.q i^(∑ w, r.a w) =
      (∏ _ : Word n, (2-(1-r.q.q i))) * r.q.q i^(∑ w : Word n, domainWallCount w) := by
    apply Eventually.frequently
    filter_upwards with i
    simpa only [sub_sub_cancel] using r.det_fixed hn (1-r.q.q i)
  exact le_antisymm (power_le r.q hl hg (by simp) he)
    (power_le r.q hg hl (prod_ne_zero_iff.mpr fun w _ => r.rest_ne w)
      (he.mono fun _ hi => hi.symm))

theorem total_a (hn : 2 ≤ n) : ∑ w, (r.a w:ℝ) = dimR n * n := by
  rw [← Nat.cast_sum,r.total_walls hn,sum_domainWallCount_halfFilling,Nat.cast_mul]
  exact congrArg (· * (n:ℝ)) (card_word n)

theorem one_le (hn : 2 ≤ n) (w : Word n) (j : Fin (r.a w)) : 1 ≤ r.v w j := by
  obtain ⟨u,hu⟩ := r.generic (show 1 ≤ H+1 by omega)
  obtain ⟨P,hP⟩ := WallMatch.half_one n u
  let d := ∑ s : Word n, domainWallCount s
  have hq : Scaled r.q (fun i => specialized n 1 u (r.q.q i)) (d:ℝ) (P.eval 0) := by
    unfold Scaled
    apply ((P.continuous.tendsto 0).comp r.q.limit).congr'
    filter_upwards with i
    rw [specialized,hP _ (r.q.ne i),r.q.unitPower_nat r.positive]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero d (r.q.ne i))).symm
  have hge := hq.le (r.det_limit zero_lt_one u) hu
  have he : (d:ℝ) = ∑ w, ∑ _j : Fin (r.a w), (1:ℝ) := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      ← Nat.cast_sum,r.total_walls hn,d]
  by_contra! hv
  apply (not_lt_of_ge hge)
  rw [he]
  simp only [exponent,power,Nat.cast_one]
  refine sum_lt_sum (fun v _ => sum_le_sum fun k _ => min_le_right _ _) ?_
  exact ⟨w,mem_univ _,sum_lt_sum (fun k _ => min_le_right _ _)
    ⟨j,mem_univ _,lt_of_le_of_lt (min_le_left _ _) hv⟩⟩

theorem exponent_one (hn : 2 ≤ n) : r.exponent 1 = ∑ w, (r.a w:ℝ) := by
  refine sum_congr rfl fun w _ => ?_
  have h : ∀ j, min (r.v w j) ((1:ℕ):ℝ) = 1 := by
    intro j
    rw [Nat.cast_one,min_eq_right (r.one_le hn w j)]
  simp only [power,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem cumulative_eq (hn : 2 ≤ n) (ht : ∑ w, (r.a w:ℝ) = dimR n * n)
    (j : ℕ) (hj : j ≤ H) :
    r.exponent (j+1) = dimR n * (lengthR n * cumulative n j) := by
  by_cases hz : j = 0
  · subst j
    rw [Nat.zero_add,r.exponent_one hn,ht,cumulative,ite_eq_left rfl,lengthR]
    ring
  have hd : 0 < dimR n := states_pos _
  have hL : 0 < lengthR n := by unfold lengthR; positivity
  rw [r.depth_eq (by omega) (by omega),cumulative,ite_eq_right hz,mass,card_word,cast_length]
  field_simp

def profile (hn : 2 ≤ n) (ha : ∀ w, r.a w ≤ 2*n)
    (ht : ∑ w, (r.a w:ℝ) = dimR n * n) : Profile n H where
  a := r.a
  le := ha
  total := ht
  u := r.slice
  interval w k _ j := r.slice_range w k j
  mass k hk := by
    have he : ∑ w, ∑ j, r.slice w k j = r.exponent (k+1+1) - r.exponent (k+1) := by
      simp only [slice,sum_sub_distrib,exponent,power,Nat.cast_add,Nat.cast_one]
      rw [show (k:ℝ)+1+1=k+2 by ring]
    rw [he,r.cumulative_eq hn ht _ hk,r.cumulative_eq hn ht k hk.le,increment]
    ring

theorem rootCost_eq (hn : 2 ≤ n) (ha : ∀ w, r.a w ≤ 2*n)
    (ht : ∑ w, (r.a w:ℝ) = dimR n * n) (w : Word n) (j : Fin (r.a w)) :
    (r.profile hn ha ht).rootCost w j = r.v w j := by
  let f (k : ℕ) := min (r.v w j) (k+1:ℝ)
  have he (k : ℕ) : r.slice w k j = f (k+1) - f k := by
    simp only [slice,f,Nat.cast_add,Nat.cast_one]
    rw [show (k:ℝ)+1+1=k+2 by ring]
  change 1 + (∑ k ∈ Finset.range H, r.slice w k j) = r.v w j
  simp_rw [he]
  rw [sum_range_sub]
  simp only [f,Nat.cast_zero,zero_add,min_eq_left (r.range w j).2,
    min_eq_right (r.one_le hn w j)]
  ring

end Roots
end XXZ.Step42.Shape

/-! Restrictions on the columns in step 42, equation (6), at the actual spectral roots. -/
namespace XXZ.Step42.Shape

open Step37 Step33 Step22 Arithmetic Arithmetic.Near

structure Columns {n H : ℕ} (r : Roots n H) (l : WordIndex n → List ℕ) where
  vector : Tag n H → Word n → ℕ → ℂ
  shape : ∀ u : Label (2*n) H, ∀ w, Entry r.q u.1 (r.x w) (vector (.inl u) w)
  error : ∀ v : Word n, ∀ w, Bound r.q (vector (.inr v) w) ((H+3:ℝ) * lengthR n^2)
  coeff : Word n → Tag n H → ℕ → ℂ
  bounded : ∀ k t, Bound r.q (coeff k t) 0
  span : ∀ᶠ i in atTop, ∀ w k,
    matrix l (r.q.q i) (r.τ i) w k = ∑ t, coeff k t i * vector t w i

def SpectralInput : Prop :=
  ∀ H : ℕ, ∀ᶠ n in atTop, ∀ l : WordIndex n → List ℕ, Allowed n l →
    ∃ r : Roots n H, Nonempty (Columns r l)

theorem SpectralInput.loss (h : SpectralInput) : Loss increment := by
  apply loss_of_input
  intro H
  filter_upwards [h H,eventually_ge_atTop 2] with n hd hn
  intro l hl
  obtain ⟨r,⟨e⟩⟩ := hd l hl
  refine ⟨r.q, r.τ, r.profile hn (r.a_le hn) (r.total_a hn), r.joint, ⟨⟨r.x,?_,
    e.vector,e.shape,e.error,e.coeff,e.bounded,e.span⟩⟩⟩
  intro w j
  exact (r.rootCost_eq hn (r.a_le hn) (r.total_a hn) w j).symm ▸ (r.scaled_x w j).bound

end XXZ.Step42.Shape
