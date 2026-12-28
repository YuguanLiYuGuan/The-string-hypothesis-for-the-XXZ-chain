import XXZ.PhaseFourSiteStripPaths

/-! The order of the sites is a permutation. Taking it to be
the identity and to be Fin.revPerm gives the two orientations in
the double row. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open Exchange
variable {M N n : ℕ}

def words (p : Equiv.Perm (Fin n)) : Equiv.Perm (Bits n) where
  toFun x := x ∘ p
  invFun x := x ∘ p.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem reversed (n : ℕ) : (List.ofFn (Fin.revPerm (n:=n))).reverse = List.ofFn id := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [List.getElem_reverse]
  apply Fin.ext
  simp at hi'
  simp [Fin.rev];omega

def row (M : ℕ) (η v : ℂ) (p : Equiv.Perm (Fin n)) (i j : Fin (M+1)) :
    Matrix (Bits n) (Bits n) ℂ :=
  Matrix.of fun x y => ordered (fun _ => L M η v) (List.ofFn p).reverse (i,x) (j,y)

theorem row_entry (η v : ℂ) (p : Equiv.Perm (Fin n)) (i j : Fin (M+1)) (x y : Bits n) :
    row M η v p i j x y = single M η v (words p x) (words p y) i j := by
  have hn : (List.ofFn p).reverse.Nodup :=
    List.nodup_reverse.mpr (List.nodup_ofFn.mpr p.injective)
  have ho : Outside (List.ofFn p).reverse x y := by
    intro l h
    exact (h (List.mem_reverse.mpr (List.mem_ofFn.mpr (p.surjective l)))).elim
  rw [row,Matrix.of_apply,ordered_entry _ _ hn,ite_eq_left ho,blocks,List.map_reverse,List.map_ofFn]
  rfl

theorem paired (η v : ℂ) (p : Equiv.Perm (Fin n)) (i j : Fin (M+1)) (k l : Fin (N+1))
    (x y : Bits n) :
    (row M η (v+η) p i j * row N η v p k l) x y =
      combined M N η v (words p x) (words p y) (i,k) (j,l) := by
  rw [Matrix.mul_apply,combined,Matrix.sum_apply]
  refine Fintype.sum_equiv (words p) _ _ ?_
  intro z
  rw [row_entry,row_entry]
  rfl

theorem paired_sum (η v : ℂ) (p : Equiv.Perm (Fin n)) (i j : Fin (M+1))
    (k l : Fin (M+3)) :
    (∑ x : Bits n, ∑ y : Bits n, ‖(row M η (v+η) p i j * row (M+2) η v p k l) x y‖^2) ≤
      physicalSum M η v n (Pi.single (j,l) 1) := by
  refine le_trans (le_of_eq ?_) (entry_sum_le M n η v (i,k) (j,l))
  refine Fintype.sum_equiv (words p) _ _ fun x => ?_
  refine Fintype.sum_equiv (words p) _ _ fun y => ?_
  rw [paired]

open MetricForm.Line
variable {b : Bool} {T : Type} [TopologicalSpace T] {α u v : T → ℝ}

theorem estimate (ha : Continuous α) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ z, Valid (M+1) b (α z) (v z)) (hx : ∀ z, u z ≠ 0) (s : T) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ᶠ z in 𝓝 s, ∀ n (p : Equiv.Perm (Fin n))
      (i j : Fin (M+1)) (k l : Fin (M+3)), let η := anisotropy (α z)
      let w := point (M+1) b (α z) (u z) (v z)
      (∑ x : Bits n, ∑ y : Bits n, ‖(row M η (w+η) p i j * row (M+2) η w p k l) x y‖^2) ≤
        C * r^(n/(3*(M+1))) * factor (M+1) η w^n := by
  obtain ⟨C,r,hC,hr,hr',he⟩ := physical_bound ha hu hv h hx s
  refine ⟨C,r,hC,hr,hr',he.mono fun z hz n p i j k l => ?_⟩
  refine (paired_sum _ _ p i j k l).trans ?_
  simpa [sqNorm,Pi.single_apply,apply_ite] using hz n (Pi.single (j,l) 1)

end XXZ.Step61.Site.Fusion.Spin.Pass
end

/-! Step 69 §6 (16). Commute one forward and one backward
pass at a single site. The scalar of the inverse cancels here. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open Exchange MetricForm
variable {M N : ℕ} {η v w : ℂ}

theorem auxA_prod (N : ℕ) (G H : EndSpace M) :
    auxA N (G*H) = auxA N G * auxA N H := by
  ext q r
  simp only [auxA,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases h : q.2=r.2 <;> simp [h]

theorem auxB_prod (M : ℕ) (G H : EndSpace N) :
    auxB M (G*H) = auxB M G * auxB M H := by
  ext q r
  symm
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  by_cases h : q.1=r.1 <;> simp [auxB,h,Matrix.mul_apply]

theorem auxA_auxB (G : EndSpace M) (H : EndSpace N) :
    auxA N G * auxB M H = pair G H := by
  ext q r
  simp [Matrix.mul_apply,Fintype.sum_prod_type,auxA,auxB,pair]

theorem auxB_auxA (G : EndSpace M) (H : EndSpace N) :
    auxB M H * auxA N G = pair G H := by
  ext q r
  simp [Matrix.mul_apply,Fintype.sum_prod_type,auxA,auxB,pair,mul_comm]

theorem aux_comm (G : EndSpace M) (H : EndSpace N) :
    auxA N G * auxB M H = auxB M H * auxA N G := by rw [auxA_auxB,auxB_auxA]

def crossed (M N : ℕ) (η v w : ℂ) := matrix M N η (v-reflected N η w)

theorem crossing (M N : ℕ) (hs : sinh η ≠ 0) (hi : η.re=0) (hw : w.re≠0) (v : ℂ) :
    liftB M (L N η w) * liftR (crossed M N η v w) * liftA N (L M η v) =
      liftA N (L M η v) * liftR (crossed M N η v w) * liftB M (L N η w) := by
  let u := reflected N η w
  have hu : u.re ≠ 0 := by simp [u,reflected,hi,hw]
  have he := lift_exchange M N (v:=v) hs hi hu
  have hg : liftB M (L N η w) * liftB M (L N η u) =
      (-(S η u N * sinh (u-η))) • (1:WideMatrix M N) := by
    have h := L_inverse N η u
    rw [show reflected N η u=w by unfold u reflected;ring] at h
    rw [liftB_mul,h,liftB_scalar]
  have hn : -(S η u N*sinh (u-η)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (sinh_off (shift_off hi hu N))
      (sinh_off (u:=u-η) (by simp [hi,hu])))
  exact reflected_exchange he hg hn

theorem crossing_block (M N : ℕ) (hs : sinh η ≠ 0) (hi : η.re=0) (hw : w.re≠0)
    (v : ℂ) (a b : Bool) :
    (∑ c : Bool, auxA N (block M η v a c) * crossed M N η v w * auxB M (block N η w c b)) =
      ∑ c : Bool, auxB M (block N η w a c) * crossed M N η v w * auxA N (block M η v c b) := by
  have he := congrArg (fun Z => part Z a b) (crossing M N hs hi hw v).symm
  simp only [part_mul _ (liftA _ _),part_mul _ (liftB _ _),part_mul_right] at he
  exact he

end XXZ.Step61.Site.Fusion.Spin.Pass
end

/-! Step 69 §6 (16), from one site to all sites. Only matrices
whose physical and auxiliary indices are both disjoint are commuted. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open Exchange MetricForm
variable {M N n : ℕ} {η v w : ℂ}

def backward (M : ℕ) (η v : ℂ) (x y : Bits n) : EndSpace M :=
  (List.ofFn fun i : Fin n => block M η v (x i) (y i)).prod

theorem backward_cons (M : ℕ) (η v : ℂ) (x y : Bits n) (a b : Bool) :
    backward M η v (Fin.cons a x : Bits (n+1)) (Fin.cons b y) =
      block M η v a b * backward M η v x y := by
  simp [backward,List.ofFn_succ]

theorem backward_entry (η v : ℂ) (i j : Fin (M+1)) (x y : Bits n) :
    row M η v Fin.revPerm i j x y = backward M η v x y i j := by
  have hn : (List.ofFn (id : Fin n → Fin n)).Nodup := List.nodup_ofFn.mpr Function.injective_id
  have ho : Outside (List.ofFn id) x y := by
    intro l h
    exact (h (List.mem_ofFn.mpr ⟨l,rfl⟩)).elim
  rw [row,Matrix.of_apply,reversed,ordered_entry _ _ hn,ite_eq_left ho,blocks,List.map_ofFn]
  rfl

theorem opposite_pass (M N : ℕ) (hs : sinh η ≠ 0) (hi : η.re=0) (hw : w.re≠0)
    (v : ℂ) (x y : Bits n) :
    (∑ z : Bits n, auxA N (single M η v x z) * crossed M N η v w * auxB M (backward N η w z y)) =
      ∑ z : Bits n, auxB M (backward N η w x z) * crossed M N η v w * auxA N (single M η v z y) := by
  induction n with
  | zero =>
    have ha : auxA N (1:EndSpace M) = 1 := by
      ext q r
      by_cases h : q.2=r.2 <;> simp [auxA,Matrix.one_apply,Prod.ext_iff,h]
    have hb : auxB M (1:EndSpace N) = 1 := by
      ext q r
      by_cases h : q.1=r.1 <;> simp [auxB,Matrix.one_apply,Prod.ext_iff,h]
    simp [single,backward,ha,hb]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    obtain ⟨⟨a,x⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨b,y⟩,rfl⟩ := e.surjective y
    rw [←Equiv.sum_comp e,Fintype.sum_prod_type,←Equiv.sum_comp e,Fintype.sum_prod_type]
    simp only [e,Fin.consEquiv_apply,single_cons,backward_cons,auxA_prod,auxB_prod]
    let R := crossed M N η v w
    rw [Finset.sum_comm]
    calc
      _ = ∑ z : Bits n, auxA N (single M η v x z) *
          (∑ c : Bool, auxA N (block M η v a c)*R*auxB M (block N η w c b)) *
            auxB M (backward N η w z y) := by
        simp only [R,Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc]
      _ = ∑ c : Bool, auxB M (block N η w a c) *
          (∑ z : Bits n, auxA N (single M η v x z)*R*auxB M (backward N η w z y)) *
            auxA N (block M η v c b) := by
        simp only [R,crossing_block M N hs hi hw v,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun c _ => sum_congr rfl fun z _ => ?_
        simp only [Matrix.mul_assoc]
        rw [←Matrix.mul_assoc,aux_comm,Matrix.mul_assoc,
          aux_comm (block M η v c b) (backward N η w z y)]
      _ = _ := by
        simp only [R,ih x y]
        simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc]

end XXZ.Step61.Site.Fusion.Spin.Pass
end

/-! The linear system after fixing the outside auxiliary indices
has coefficient matrix R transposed on the first auxiliary index. -/
noncomputable section
open Matrix Complex Finset
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open Exchange MetricForm
variable {M N n : ℕ} {η v w : ℂ}

theorem sandwich_left (A : EndSpace M) (B : EndSpace N) (R : PairMatrix M N)
    (i j : Fin (M+1)) (k l : Fin (N+1)) :
    (auxA N A * R * auxB M B) (i,k) (j,l) =
      ∑ p : DoubleIndex M N, R (p.1,k) (j,p.2) * (A i p.1 * B p.2 l) := by
  have he (p : DoubleIndex M N) : (auxA N A * R) (i,k) p =
      ∑ a : Fin (M+1), A i a * R (a,k) p := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,auxA]
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [he,auxB,Matrix.of_apply,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true,
    Finset.sum_mul]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem sandwich_right (A : EndSpace M) (B : EndSpace N) (R : PairMatrix M N)
    (i j : Fin (M+1)) (k l : Fin (N+1)) :
    (auxB M B * R * auxA N A) (i,k) (j,l) =
      ∑ p : DoubleIndex M N, R (i,p.2) (p.1,l) * (B k p.2 * A p.1 j) := by
  have he (p : DoubleIndex M N) : (auxB M B * R) (i,k) p =
      ∑ b : Fin (N+1), B k b * R (i,b) p := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
    simp [auxB]
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [he,auxA,Matrix.of_apply,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true,
    Finset.sum_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem row_up (η v : ℂ) (i j : Fin (M+1)) (x y : Bits n) :
    row M η v 1 i j x y = single M η v x y i j := by rw [row_entry]; rfl

theorem resolved_block (hs : sinh η ≠ 0) (hi : η.re=0) (hw : w.re≠0)
    (v : ℂ) (x y : Bits n) (i : Fin (M+1)) (l : Fin (N+1)) :
    let R := crossed M N η v w
    transposeA R *ᵥ (fun p =>
        (row M η v 1 i p.1 * row N η w Fin.revPerm p.2 l : Matrix (Bits n) (Bits n) ℂ) x y) =
      fun q => ∑ p : DoubleIndex M N, R (i,p.2) (p.1,l) *
        (row N η w Fin.revPerm q.2 p.2 * row M η v 1 p.1 q.1 : Matrix (Bits n) (Bits n) ℂ) x y := by
  dsimp only
  funext q
  have e := congrArg (fun Z : PairMatrix M N => Z (i,q.2) (q.1,l))
    (opposite_pass M N hs hi hw v x y)
  simp only [Matrix.sum_apply,sandwich_left,sandwich_right] at e
  rw [Finset.sum_comm] at e
  simp only [Matrix.mulVec,dotProduct,transposeA,Matrix.of_apply,Matrix.mul_apply,
    Finset.mul_sum,row_up,backward_entry]
  exact e.trans Finset.sum_comm

def coefficient (R : PairMatrix M N) (i : Fin (M+1)) (l : Fin (N+1))
    (u q p : DoubleIndex M N) : ℂ := (transposeA R)⁻¹ u q * R (i,p.2) (p.1,l)

theorem resolve (n : ℕ) (hs : sinh η ≠ 0) (hi : η.re=0) (hw : w.re≠0)
    (hx : (v-reflected N η w).re ≠ 0) (i : Fin (M+1)) (l : Fin (N+1)) (u : DoubleIndex M N) :
    (row M η v 1 i u.1 * row N η w Fin.revPerm u.2 l : Matrix (Bits n) (Bits n) ℂ) =
      ∑ q : DoubleIndex M N, ∑ p : DoubleIndex M N,
        coefficient (crossed M N η v w) i l u q p •
          (row N η w Fin.revPerm q.2 p.2 * row M η v 1 p.1 q.1) := by
  have hR : IsUnit (transposeA (crossed M N η v w)) := Exchange.transpose_unit M N hs hi hx
  ext x y
  have he := congrArg ((transposeA (crossed M N η v w))⁻¹ *ᵥ ·)
    (resolved_block hs hi hw v x y i l)
  rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR),
    one_mulVec] at he
  have he' := congrFun he u
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum] at he'
  rw [he']
  simp only [coefficient,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

end XXZ.Step61.Site.Fusion.Spin.Pass
end

