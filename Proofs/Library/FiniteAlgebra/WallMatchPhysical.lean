import XXZ.PhaseThreeWallMatchAverages
import XXZ.Step37Transfer

/-! Step 42 (3)–(4), finite sums. Sum the two single-pass
inequalities over any permutation of the physical states. -/

noncomputable section
open Finset
namespace XXZ.Step42.WallMatch

open Filter
open scoped Topology

def meanWalls (L m : ℕ) : ℝ :=
  (∑ s : Sector L m, (domainWallCount s : ℝ)) / Fintype.card (Sector L m)

theorem meanWalls_eq {L m : ℕ} (hm : m ≤ L) (hl : 0 < L) :
    meanWalls L m / L = 2 * (m/(L:ℝ)) * (1-m/(L:ℝ)) := by
  have hs := congrArg (Nat.cast : ℕ → ℝ) (sum_walls L m)
  push_cast [Nat.cast_sub hm] at hs
  have hd : 0 < (Fintype.card (Sector L m):ℝ) := by
    rw [sector_card]
    exact_mod_cast Nat.choose_pos hm
  unfold meanWalls
  field_simp
  nlinarith only [hs]

def bound (h L m : ℕ) : ℝ :=
  (h * meanWalls L m - 2 * mean h L m - 4*h) / L

/-- A single path in the auxiliary space with either first spin. -/
def PathCost {L m : ℕ} (h : ℕ) (s : Sector L m) (c : ℕ) : Prop :=
  ∃ b : Bool, Pass h false (b :: walls (List.ofFn (spins L s.val))) c

theorem PathCost.lower {L m h c : ℕ} {s : Sector L m} (hp : PathCost h s c) :
    h * domainWallCount s ≤ c + 2 * B h s.val + 2*h := by
  obtain ⟨_,p⟩ := hp
  have he := p.auxiliary
  rw [walls_eq_domain] at he
  exact he

/-- The order per word for this pair of paths is (c+d)/2.
This permutation bound does not assume that the leading terms survive
cancellation when summing paths. -/
theorem permutation_sum {L m h : ℕ} (σ : Equiv.Perm (Sector L m))
    (c d : Sector L m → ℕ) (hc : ∀ s, PathCost h s (c s))
    (hd : ∀ s, PathCost h (σ s) (d s)) :
    2 * (h * ∑ s : Sector L m, domainWallCount s) ≤
      (∑ s, (c s + d s)) + 4 * ∑ s : Sector L m, B h s.val +
        Fintype.card (Sector L m) * (4*h) := by
  have he := sum_le_sum (s := univ) fun s _ => Nat.add_le_add (hc s).lower (hd s).lower
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,
    Equiv.sum_comp σ domainWallCount,Equiv.sum_comp σ (fun s => B h s.val)] at he
  rw [sum_add_distrib]
  linarith only [he]

/-- The right hand side of (3) divided by L. We can afford 2h rather
than 4h from the auxiliary edge and the unmatched endpoint together. -/
theorem bound_le {L m h : ℕ} (σ : Equiv.Perm (Sector L m))
    (c d : Sector L m → ℕ) (hc : ∀ s, PathCost h s (c s))
    (hd : ∀ s, PathCost h (σ s) (d s)) :
    bound h L m ≤ (∑ s, ((c s:ℝ) + d s)) / 2 / Fintype.card (Sector L m) / L := by
  have hs : 2 * ((h:ℝ) * ∑ s : Sector L m, (domainWallCount s : ℝ)) ≤
      (∑ s, ((c s:ℝ) + d s)) + 4 * ∑ s : Sector L m, (B h s.val:ℝ) +
        (Fintype.card (Sector L m):ℝ) * (4*h) := by
    exact_mod_cast permutation_sum σ c d hc hd
  unfold bound meanWalls mean
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hz : Fintype.card (Sector L m) = 0
  · simp [hz]
  have hp : 0 < (Fintype.card (Sector L m):ℝ) := by positivity
  field_simp
  linarith only [hs, mul_nonneg hp.le (Nat.cast_nonneg h : (0:ℝ) ≤ h)]

variable {L m : ℕ → ℕ}

theorem meanWalls_limit (ht : Tendsto L atTop atTop)
    (hm : ∀ᶠ i in atTop, m i ≤ L i)
    (hf : Tendsto (fun i => (m i:ℝ)/L i) atTop (𝓝 (1/2))) :
    Tendsto (fun i => meanWalls (L i) (m i) / L i) atTop (𝓝 (1/2)) := by
  have he := (hf.const_mul 2).mul (hf.const_sub 1)
  norm_num at he
  apply he.congr'
  filter_upwards [hm,ht.eventually (eventually_gt_atTop 0)] with i hi hl
  exact (meanWalls_eq hi hl).symm

theorem bound_limit (h : ℕ) (hh : 0 < h) (ht : Tendsto L atTop atTop)
    (hm : ∀ᶠ i in atTop, m i ≤ L i)
    (hf : Tendsto (fun i => (m i:ℝ)/L i) atTop (𝓝 (1/2))) :
    Tendsto (fun i => bound h (L i) (m i)) atTop (𝓝 (h/(h+1:ℝ))) := by
  have hl : Tendsto (fun i => (4*h:ℝ) / L i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  have he := (((meanWalls_limit ht hm hf).const_mul (h:ℝ)).sub
    ((mean_limit h hh ht hm hf).const_mul 2)).sub hl
  rw [show (h:ℝ)*(1/2)-2*μ h-0 = h/(h+1:ℝ) by unfold μ; field_simp; ring] at he
  apply he.congr'
  exact .of_forall fun i => by dsimp [bound]; ring

end XXZ.Step42.WallMatch

/-! Step 42 §1 for the actual single row. Step37.row is the ordered
product with the leftmost gate first. Thus the starting configuration
is the row index. Symmetry of each gate permits this orientation. -/

namespace XXZ.Step42.WallMatch

open Step37
variable {R : Type*} [CommRing R] {L m h : ℕ} {r t c : R}

theorem eq_not_bool {a b : Bool} (ha : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem toggle (start : Fin (L+1)) (j : Fin L) (hj : j.castSucc = start)
    (S : Conf L) (a b x : Bool) (hl : spins _ S start = (a != b))
    (hr : spins _ S j.succ = x) :
    ((j.castSucc ∈ S ↔ j.succ ∈ S) ↔ (a != x) = b) ∧
    ((a != x) ≠ b → spins _ (bondFlip j S) j.succ = (x != true)) := by
  have ht : (j.castSucc ∈ S ↔ j.succ ∈ S) ↔ spins _ S j.castSucc = spins _ S j.succ := by
    simp [spins]
  have hx : spins _ (bondFlip j S) j.succ = spins _ S j.castSucc := by
    simp [spins,mem_bondFlip]
  rw [ht,hx,hj,hl,hr]
  cases a <;> cases b <;> cases x <;> decide

theorem farther {k : ℕ} (e : Fin (k+1) → Fin L) (start : Fin (L+1))
    (he : ∀ i, (e i).val = start.val + i.val) (S : Conf L) (i : Fin k) :
    spins _ (bondFlip (e 0) S) (e i.succ).succ = spins _ S (e i.succ).succ := by
  have hj : (e i.succ).succ ≠ (e 0).castSucc := by
    intro eq
    have := congrArg Fin.val eq
    simp only [Fin.val_succ,Fin.val_castSucc,he,Fin.val_zero] at this
    omega
  have hk : (e i.succ).succ ≠ (e 0).succ := by
    intro eq
    have := congrArg Fin.val eq
    simp only [Fin.val_succ,he,Fin.val_zero] at this
    omega
  simp [spins,mem_bondFlip,Equiv.swap_apply_of_ne_of_ne hj hk]

/-- Read a contiguous suffix of gates. The current left spin is the
original spin a toggled by the incoming swap b. The vector x records
the original spins to its right, none of which has been visited yet. -/
theorem suffix_dvd (ht : r^2 ∣ t) (hc : r^h ∣ c) (u : R) (T : Conf L)
    {k : ℕ} (e : Fin k → Fin L) (start : Fin (L+1))
    (he : ∀ i, (e i).val = start.val + i.val)
    (S : Conf L) (a b : Bool) (x : Fin k → Bool)
    (hl : spins _ S start = (a != b)) (hr : ∀ i, spins _ S (e i).succ = x i)
    (d : ℕ) (hd : ∀ w, Pass h b (marks a (List.ofFn x)) w → d ≤ w) :
    r^d ∣ (List.ofFn (fun i => gate u t c (e i))).prod S T := by
  induction k generalizing start S a b d with
  | zero =>
    have hz := hd 0 (by simpa [marks] using Pass.nil (h := h) b)
    simp [Nat.eq_zero_of_le_zero hz]
  | succ k ih =>
    have hj : (e 0).castSucc = start := Fin.ext (by simp [he])
    obtain ⟨ha,hb⟩ := toggle start (e 0) hj S a b (x 0) hl (hr 0)
    rw [List.ofFn_succ,marks] at hd
    rw [List.ofFn_succ,List.prod_cons,Matrix.mul_apply]
    apply Finset.dvd_sum
    intro U _
    have hs : gate u t c (e 0) S U = gate u t c (e 0) U S :=
      congrFun (congrFun (gate_transpose u t c (e 0)) U) S
    rw [hs,tr_gate_apply]
    let y := fun i : Fin k => x i.succ
    let f := fun i : Fin k => e i.succ
    have he' (i : Fin k) : (f i).val = (e 0).succ.val + i.val := by
      simp [f,he]
      omega
    have step (z : Bool) (w : ℕ) (v : R) (hv : r^w ∣ v)
        (h₀ : spins _ U (e 0).succ = (x 0 != z))
        (h₁ : ∀ i, spins _ U (f i).succ = y i)
        (h₂ : ∀ j, Pass h z (marks (x 0) (List.ofFn y)) j → d ≤ w + j) :
        r^d ∣ v * (List.ofFn (fun i => gate u t c (f i))).prod U T := by
      have aux : r^(d-w) ∣ (List.ofFn (fun i => gate u t c (f i))).prod U T := by
        apply ih f (e 0).succ he' U (x 0) z y h₀ h₁ (d-w)
        intro j hp
        have := h₂ j hp
        omega
      exact (pow_dvd_pow r (show d ≤ w+(d-w) by omega)).trans
        (by rw [pow_add]; exact mul_dvd_mul hv aux)
    by_cases hU : U = S
    · subst U
      rw [ite_eq_left rfl]
      by_cases hp : (a != x 0) = b
      · rw [ite_eq_left (ha.mpr hp)]
        apply step false 0 u (by simp) (by simp [hr]) (fun i => hr i.succ)
        intro j p
        rw [hp] at hd
        simpa only [zero_add] using hd j (.equal b p)
      have hn : (a != x 0) = !b := eq_not_bool hp
      rw [ite_eq_right (mt ha.mp hp)]
      apply step false h c hc (by simp [hr]) (fun i => hr i.succ)
      intro j p
      rw [hn] at hd
      exact hd _ (.stay b p)
    rw [ite_eq_right hU]
    by_cases hf : U = bondFlip (e 0) S
    · rw [ite_eq_left hf]
      subst U
      have hp : (a != x 0) ≠ b := fun eq => hU ((bondFlip_eq_self _ _).mpr (ha.mpr eq))
      have hn : (a != x 0) = !b := eq_not_bool hp
      apply step true 2 t ht (hb hp) (fun i => (farther e start he S i).trans (hr i.succ))
      intro j p
      rw [hn] at hd
      exact hd _ (.swap b p)
    simp [hf]

/-- Single-pass order in the variable r, measured after setting q=r².
The subtraction is truncated because all gates have nonnegative order. -/
def single (h : ℕ) (s : Sector L m) : ℕ :=
  h * domainWallCount s - (2*B h s.val + 2*h)

theorem row_dvd (ht : r^2 ∣ t) (hc : r^h ∣ c) (u : R)
    (s : Sector L m) (S T : Conf L) (hs : ∀ i : Fin L, i.succ ∈ S ↔ i ∈ s.val) :
    r ^ single h s ∣ row u t c S T := by
  refine suffix_dvd ht hc u T (fun i => i) 0 (by simp) S (spins _ S 0) false
    (spins L s.val) (by simp) (fun i => by simp [spins,hs]) _ ?_
  intro k hk
  cases L with
  | zero => simp [single,domainWallCount]
  | succ n =>
    rw [List.ofFn_succ,marks] at hk
    have hp : PathCost h s k := by
      refine ⟨spins _ S 0 != spins _ s.val 0, ?_⟩
      rw [List.ofFn_succ,walls]
      exact hk
    have := hp.lower
    unfold single
    omega

end XXZ.Step42.WallMatch

/-! A uniform factor of the actual double-row determinant.
The proof takes place in any commutative ring, with q=r². -/

namespace XXZ.Step42.WallMatch

open Step37 Filter
open scoped Topology
variable {R : Type*} [CommRing R] {L m h : ℕ} {r t c : R}

theorem transfer_dvd (ht : r^2 ∣ t) (hc : r^h ∣ c) (u : R) (s s' : Sector L m) :
    r ^ (single h s + single h s') ∣ transfer u t c s s' := by
  have hd (S T : Conf L) (hs : ∀ i : Fin L, i.succ ∈ S ↔ i ∈ s.val)
      (ht' : ∀ i : Fin L, i.succ ∈ T ↔ i ∈ s'.val) :
      r ^ (single h s + single h s') ∣ doubleRow u t c S T := by
    rw [doubleRow,Matrix.mul_apply,pow_add]
    apply Finset.dvd_sum
    intro U _
    exact mul_dvd_mul (row_dvd ht hc u s S U hs) (row_dvd ht hc u s' T U ht')
  rw [tr_transfer_apply]
  exact dvd_add (hd _ _ (tr_succ_mem_lift s) (tr_succ_mem_lift s'))
    (hd _ _ (by simp [tr_succ_mem_lift]) (by simp [tr_succ_mem_lift]))

theorem det_single_dvd (L m : ℕ) (ht : r^2 ∣ t) (hc : r^h ∣ c) (u : R) :
    r ^ (2 * ∑ s : Sector L m, single h s) ∣ (transfer (L := L) (M := m) u t c).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have he : 2 * ∑ s : Sector L m, single h s =
      ∑ s, (single h (σ s) + single h s) := by
    rw [sum_add_distrib,Equiv.sum_comp σ (single h),two_mul]
  rw [he,← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun s _ => transfer_dvd ht hc u _ _

/-- Equation (3), after multiplying by the number of states and
truncating a negative right hand side to zero. -/
def orderBound (h L m : ℕ) : ℕ :=
  h * (∑ s : Sector L m, domainWallCount s) -
    (2 * (∑ s : Sector L m, B h s.val) + Fintype.card (Sector L m) * (4*h))

theorem orderBound_le (h L m : ℕ) :
    orderBound h L m ≤ ∑ s : Sector L m, single h s := by
  have he (s : Sector L m) : h * domainWallCount s ≤ single h s + 2*B h s.val + 4*h := by
    unfold single
    omega
  have hs := sum_le_sum (s := univ) fun s _ => he s
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at hs
  unfold orderBound
  omega

theorem det_dvd (L m : ℕ) (ht : r^2 ∣ t) (hc : r^h ∣ c) (u : R) :
    r ^ (2 * orderBound h L m) ∣ (transfer (L := L) (M := m) u t c).det :=
  (pow_dvd_pow r (Nat.mul_le_mul_left _ (orderBound_le h L m))).trans
    (det_single_dvd L m ht hc u)

private theorem cast_sub (a b : ℕ) :
    ((a-b:ℕ):ℝ) = max ((a:ℝ)-b) 0 := by
  rcases le_total a b with hab|hab
  · rw [Nat.sub_eq_zero_of_le hab,Nat.cast_zero,max_eq_right
      (sub_nonpos.mpr (Nat.cast_le.mpr hab))]
  rw [Nat.cast_sub hab,max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hab))]

theorem orderBound_eq (h : ℕ) (hm : m ≤ L) :
    orderBound h L m / ((Fintype.card (Sector L m):ℝ) * L) = max (bound h L m) 0 := by
  have hd : 0 < (Fintype.card (Sector L m):ℝ) := by
    rw [sector_card]
    exact_mod_cast Nat.choose_pos hm
  rw [orderBound,cast_sub,← max_div_div_right (by positivity),zero_div]
  push_cast
  congr 1
  unfold bound meanWalls mean
  rw [← div_div]
  congr 1
  field_simp
  ring

theorem orderBound_limit {len occ : ℕ → ℕ} (h : ℕ) (hh : 0 < h)
    (ht : Tendsto len atTop atTop) (hm : ∀ᶠ i in atTop, occ i ≤ len i)
    (hf : Tendsto (fun i => (occ i:ℝ)/len i) atTop (𝓝 (1/2))) :
    Tendsto (fun i => orderBound h (len i) (occ i) /
        ((Fintype.card (Sector (len i) (occ i)):ℝ) * len i)) atTop (𝓝 (h/(h+1:ℝ))) := by
  have he := (bound_limit h hh ht hm hf).max (tendsto_const_nhds (x := (0:ℝ)))
  rw [max_eq_left (by positivity : (0:ℝ) ≤ h/(h+1:ℝ))] at he
  apply he.congr'
  filter_upwards [hm] with i hi
  exact (orderBound_eq h hi).symm

end XXZ.Step42.WallMatch

/-! Recover the polynomial in q by the same contraction in c as in
Step37.transferPoly. Two formal square roots suffice to express the
gate weights, and divisibility descends by the first coordinate. -/

namespace XXZ.Step42.WallMatch

open Step37 Polynomial
universe v

section Reduced
variable {R : Type v} [CommRing R]

/-- Transfer at a specified t and w=c², at arbitrary filling. -/
def reduced (L m : ℕ) (t w : R) : Matrix (Sector L m) (Sector L m) R :=
  (transfer 1 (C t) (X : R[X])).map fun p => (contract 2 p).eval w

private theorem even_entry {L m : ℕ} (s s' : Sector L m) (t : R) :
    (transfer 1 (C t) (X : R[X]) s s').comp (-X) =
      transfer 1 (C t) (X : R[X]) s s' := by
  have he := transfer_map (L := L) (M := m) (compRingHom (-X : R[X])) 1 (C t) X
  rw [map_one,show compRingHom (-X : R[X]) (C t) = C t from C_comp,
    show compRingHom (-X : R[X]) X = -X from X_comp,transfer_neg] at he
  exact congrFun (congrFun he s) s'

theorem reduced_eval [NoZeroDivisors R] [CharZero R] {S : Type*} [CommRing S]
    (L m : ℕ) (t w : R) (f : R →+* S) (c : S) (hc : c^2 = f w) :
    (reduced L m t w).map f = transfer 1 (f t) c := by
  have he := transfer_map (L := L) (M := m) (eval₂RingHom f c) 1 (C t) X
  rw [map_one,show eval₂RingHom f c (C t) = f t from eval₂_C f c,
    show eval₂RingHom f c X = c from eval₂_X f c] at he
  rw [← he]
  ext i j
  rw [Matrix.map_apply,reduced,Matrix.map_apply,← eval₂_at_apply,← hc,
    tr_eval₂_contract_of_comp_neg _ _ (even_entry i j t)]
  rfl

/-- Adjoining a formal square root of z preserves and reflects
divisibility of elements from the base ring. -/
theorem descend (z : R) {x y : R}
    (h : ∀ (S : Type v) [CommRing S] (f : R →+* S) (r : S),
      r^2 = f z → f x ∣ f y) : x ∣ y := by
  let S := QuadraticAlgebra R z 0
  let f := algebraMap R S
  have he : (QuadraticAlgebra.omega : S)^2 = f z := by
    rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  obtain ⟨a,ha⟩ := h S f _ he
  refine ⟨a.re,?_⟩
  rw [show f x * a = x • a from (Algebra.smul_def x a).symm] at ha
  exact congrArg QuadraticAlgebra.re ha

/-- Physical t=qY and c²=(1−Y)(1−q²Y), in the ring of coefficients. -/
def atY (L m : ℕ) (q Y : R) := reduced L m (q*Y) ((1-Y)*(1-q^2*Y))

theorem atY_det_dvd [NoZeroDivisors R] [CharZero R] (L m h : ℕ) (q u : R) :
    q ^ orderBound h L m ∣ (atY L m q (1-u*q^h)).det := by
  let Y := 1-u*q^h
  apply descend q
  intro S _ f r hr
  apply descend (f (u * (1-q^2*Y)))
  intro T _ g v hv
  let φ := g.comp f
  let a := g r
  have ha : a^2 = φ q := by rw [show a = g r from rfl,← map_pow,hr]; rfl
  have hc : (a^h*v)^2 = φ ((1-Y)*(1-q^2*Y)) := by
    have hY : 1-Y = u*q^h := by unfold Y; ring
    rw [mul_pow,← pow_mul,mul_comm h 2,pow_mul,ha,hY,hv]
    change φ q ^ h * φ (u * (1-q^2*Y)) = _
    simp only [map_mul,map_pow]
    ring
  change φ (q ^ orderBound h L m) ∣ φ (atY L m q Y).det
  rw [map_pow,← ha,← pow_mul,RingHom.map_det,RingHom.mapMatrix_apply,atY,
    reduced_eval L m _ _ φ _ hc]
  exact det_dvd L m (r := a) (h := h)
    (by rw [map_mul,ha]; exact dvd_mul_right _ _) (dvd_mul_right _ _) 1

end Reduced

/-- Polynomial in q for a fixed u on the scale of Step 42 (2). -/
def atScale (h L m : ℕ) (u : ℂ) :=
  atY L m (X : ℂ[X]) (1-C u * X^h)

theorem atScale_dvd (h L m : ℕ) (u : ℂ) :
    X ^ orderBound h L m ∣ (atScale h L m u).det :=
  atY_det_dvd L m h X (C u)

theorem atScale_eval (h n : ℕ) (u q : ℂ) (hq : q ≠ 0) :
    (atScale h (2*n) n u).map (evalRingHom q) =
      (transferPoly n).map (tr_ev (q+q⁻¹) (q*(1-u*q^h))) := by
  let Y := 1-u*q^h
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq ((1-Y)*(1-q^2*Y)) (by decide : 0 < 2)
  have he : c^2 = 1 - (q+q⁻¹)*(q*Y) + (q*Y)^2 := by
    rw [hc]
    field_simp
    ring
  have hw : c^2 = evalRingHom q
      ((1-(1-C u*X^h))*(1-X^2*(1-C u*X^h))) := by
    simp only [coe_evalRingHom,eval_mul,eval_pow,eval_sub,eval_one,eval_X,eval_C]
    exact hc
  rw [tr_transferPoly_ev _ _ _ he,atScale,atY,reduced_eval _ _ _ _ _ _ hw]
  simp only [coe_evalRingHom,eval_mul,eval_pow,eval_sub,eval_one,eval_X,eval_C,Y]

/-- The actual half-filled determinant factors by the prescribed
power of q, as an identity valid for every nonzero complex q. -/
theorem half_factor (h n : ℕ) (u : ℂ) :
    ∃ p : ℂ[X], ∀ q : ℂ, q ≠ 0 →
      ((transferPoly n).map (tr_ev (q+q⁻¹) (q*(1-u*q^h)))).det =
        q ^ orderBound h (2*n) n * p.eval q := by
  obtain ⟨p,hp⟩ := atScale_dvd h (2*n) n u
  refine ⟨p,fun q hq => ?_⟩
  have he := RingHom.map_det (evalRingHom q) (atScale h (2*n) n u)
  rw [RingHom.mapMatrix_apply,atScale_eval h n u q hq,hp] at he
  rw [← he,coe_evalRingHom,eval_mul,eval_pow,eval_X]

private theorem transfer_identity (L m : ℕ) :
    transfer (L:=L) (M:=m) (1:ℂ) 0 1 = (2:ℂ) • 1 := by
  have hg (j : Fin L) : gate (1:ℂ) 0 1 j = 1 := by
    ext s t
    simp [tr_gate_apply,Matrix.one_apply]
  have hr : row (L:=L) (1:ℂ) 0 1 = 1 := by simp [row,hg]
  have hi : Function.Injective (fun s : Sector L m => insert 0 (lift s)) := by
    intro s t he
    apply tr_lift_injective
    simpa [tr_zero_notMem_lift] using congrArg (fun a : Conf L => a.erase 0) he
  ext s t
  simp only [tr_transfer_apply,doubleRow,hr,Matrix.transpose_one,one_mul,Matrix.one_apply,
    Matrix.smul_apply,smul_eq_mul,tr_lift_injective.eq_iff,hi.eq_iff,two_mul]

theorem half_factor_nonzero (h n : ℕ) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∀ q : ℂ, q ≠ 0 →
      ((transferPoly n).map (tr_ev (q+q⁻¹) (q*(1-q^h)))).det =
        q ^ orderBound h (2*n) n * p.eval q := by
  obtain ⟨p,hp⟩ := half_factor h n 1
  refine ⟨p,?_,fun q hq => by simpa only [one_mul] using hp q hq⟩
  have he := hp 1 one_ne_zero
  simp only [one_pow,one_mul,sub_self,inv_one] at he
  have hc : (1:ℂ)^2 = 1 - (1+1)*0 + 0^2 := by norm_num
  rw [tr_transferPoly_ev _ _ _ hc,transfer_identity,Matrix.det_smul,Matrix.det_one,mul_one] at he
  intro hz
  rw [hz,eval_zero] at he
  exact (pow_ne_zero _ (by norm_num) : (2:ℂ)^Fintype.card (Sector (2*n) n) ≠ 0) he

end XXZ.Step42.WallMatch
