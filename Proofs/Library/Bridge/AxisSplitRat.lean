import Bridge.AxisSplitMean

/-!
The double pass at Δ = 1 ((3.7) and Lemma 3.1, 04_inversion.tex:27-54, for the rational weight).

* `rowF`, `passR_rows`: for every weight φ the pass of `localF φ M η u` is the product of the rows of L-operators at u + η + s/4
  and u - s/4, divided by the n-th power of its scalar.
* `localF_smooth`, `localF_count`, `graded_localF`: the local matrices are differentiable in s and conserve the magnetization.
* For φ = id, η = i and Re u ≠ 0 the pass at s = 0 is the map of `Product.Rational.action` on End(V) (`pass_act`), it acts on the
  scalar line as the identity (`laws_rat`), and its remaining part is a linear combination of the entries of
  `Product.Rational.entry` (`pass_split`).
* `pass_bound`, `res_decay`: Lemma 3.1 at Δ = 1 in these coordinates, the bound on compact sets of spectral parameters and the
  exponential decay of the residual part in the Gibbs state of the free chain.
* `rat_bulk`: the constants of `Bulk` for x ≠ 0 and |y| < 1 at u = (x + iy - (M+2)i)/2, every b and z.
-/

set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open AnnalsGibbs
open Matrix Finset Product StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion hiding Aux
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.Exchange (ordered ordered_entry blocks Outside)
open StringsIX.Resonance.Opp (chainK path line path_length path_join chainK_nil chainK_cons Aux)
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator

/-! ### The pass as a product of rows -/

section Rows
variable (φ : ℂ → ℂ) (M : ℕ) (η : ℂ) {n : ℕ}

/-- The product of the L-operators at v along n sites in the order σ, as an operator on the sites. -/
def rowF (v : ℂ) (σ : Equiv.Perm (Fin n)) (i j : Fin (M+1)) : Physical n :=
  Matrix.of fun x y => ordered (fun _ => locF φ M η v) (List.ofFn σ).reverse (i,x) (j,y)

def singleF (v : ℂ) (x y : Bits n) : EndSpace M := (List.ofFn (fun k => blockF φ M η v (x k) (y k))).reverse.prod

theorem rowF_sinh (v : ℂ) (σ : Equiv.Perm (Fin n)) (i j : Fin (M+1)) : rowF Complex.sinh M η v σ i j = Pass.row M η v σ i j := rfl

theorem rowF_entry (v : ℂ) (σ : Equiv.Perm (Fin n)) (i j : Fin (M+1)) (x y : Bits n) :
    rowF φ M η v σ i j x y = singleF φ M η v (words σ x) (words σ y) i j := by
  have hn : (List.ofFn σ).reverse.Nodup := List.nodup_reverse.mpr (List.nodup_ofFn.mpr σ.injective)
  have ho : Outside (List.ofFn σ).reverse x y := by
    intro l h
    exact (h (List.mem_reverse.mpr (List.mem_ofFn.mpr (σ.surjective l)))).elim
  rw [rowF,Matrix.of_apply,ordered_entry _ _ hn,ite_eq_left ho,blocks,List.map_reverse,List.map_ofFn]
  rfl

theorem singleF_cons (v : ℂ) (x y : Bits n) (a b : Bool) :
    singleF φ M η v (Fin.cons a x : Bits (n+1)) (Fin.cons b y) = singleF φ M η v x y * blockF φ M η v a b := by
  simp [singleF,List.ofFn_succ]

def twoF (v w : ℂ) (x y : Bits n) : Matrix (Aux M) (Aux M) ℂ :=
  ∑ c : Bits n, Pass.pair (singleF φ M η v x c) (singleF φ M η w c y)

theorem twoF_cons (v w : ℂ) (x y : Bits n) (a b : Bool) :
    twoF φ M η v w (Fin.cons a x : Bits (n+1)) (Fin.cons b y) =
      twoF φ M η v w x y * ∑ c : Bool, Pass.pair (blockF φ M η v a c) (blockF φ M η w c b) := by
  rw [twoF,← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),Fintype.sum_prod_type,twoF,Finset.mul_sum]
  simp only [Fin.consEquiv_apply,singleF_cons,pair_mul,Finset.sum_mul]

theorem twoF_chain (u s : ℂ) (x y : Bits n) :
    (scalarF φ M η u ^ n)⁻¹ • twoF φ M η (u+η+s/4) (u-s/4) x y = chainK (localF φ M η u) (line x y) s := by
  induction n with
  | zero => simp [twoF,singleF,Pass.pair_one,line,chainK_nil]
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    have hw : line (Fin.cons a x : Bits (n+1)) (Fin.cons b y) = (a,b)::line x y := by simp [line,List.ofFn_succ]
    rw [hw,chainK_cons,← ih,twoF_cons,pow_succ,mul_inv,localF,smul_mul_assoc,mul_smul_comm,smul_smul]

/-- **The pass as a product of two rows of L-operators** at u + η + s/4 and u - s/4. -/
theorem passR_rows (u s : ℂ) (r : Bool) (i j : Aux M) :
    passR (localF φ M η u) n r s i j = (scalarF φ M η u ^ n)⁻¹ •
      (rowF φ M η (u+η+s/4) (order r n) i.1 j.1 * rowF φ M η (u-s/4) (order r n) i.2 j.2) := by
  ext x y
  rw [Matrix.smul_apply,passR,Matrix.of_apply,path,← twoF_chain,Matrix.smul_apply]
  congr 1
  rw [Matrix.mul_apply,twoF,Matrix.sum_apply]
  refine (Fintype.sum_equiv (words (order r n)) _ _ ?_).symm
  intro c
  rw [rowF_entry,rowF_entry]
  rfl

end Rows

/-! ### Conservation of the magnetization -/

section Count
variable {φ : ℂ → ℂ} {M : ℕ} {η : ℂ}

theorem opposite_count (i : Fin (M+1)) (a : Bool) (h : depth (M:=M) (i,a) ≠ 0) :
    i.val + Model.down a = (opposite (M:=M) (i,a)).1.val + Model.down (opposite (M:=M) (i,a)).2 := by
  obtain ⟨k,hk⟩ := i
  cases a <;> simp only [Model.down,depth,opposite,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> omega

theorem blockF_count (h0 : φ 0 = 0) (v : ℂ) (a b : Bool) (i j : Fin (M+1)) (h : i.val + Model.down a ≠ j.val + Model.down b) :
    blockF φ M η v a b i j = 0 := by
  have hd : (i,a) ≠ (j,b) := fun he => h (congrArg (fun z : Fin (M+1) × Bool => z.1.val + Model.down z.2) he)
  simp only [blockF,locF,Matrix.of_apply,ite_eq_right hd,mul_zero,zero_add]
  by_cases hh : depth (M:=M) (i,a) = 0
  · rw [hh,Nat.cast_zero,zero_mul,h0,zero_mul]
  · rw [ite_eq_right,mul_zero]
    intro he
    have hn := opposite_count i a hh
    rw [he] at hn
    exact h hn

theorem localF_count (h0 : φ 0 = 0) (u s : ℂ) (a : Letter) (i j : Aux M)
    (h : i.1.val + i.2.val + Model.down a.1 ≠ j.1.val + j.2.val + Model.down a.2) : localF φ M η u a s i j = 0 := by
  rw [localF,Matrix.smul_apply,Matrix.sum_apply,Finset.sum_eq_zero,smul_zero]
  intro c _
  rw [Pass.pair,Matrix.of_apply]
  by_cases h1 : i.1.val + Model.down a.1 = j.1.val + Model.down c
  · rw [blockF_count h0 (u-s/4) c a.2 i.2 j.2 (by omega),mul_zero]
  · rw [blockF_count h0 _ _ _ _ _ h1,zero_mul]

/-- The local matrices conserve the magnetization of the chain and of the two auxiliary spaces. -/
theorem graded_localF (h0 : φ 0 = 0) (u : ℂ) :
    Graded (localF φ M η u) (lineF φ M η) (dualF φ M η) (fun i => i.1.val + i.2.val) M :=
  ⟨fun a s i j h => localF_count h0 u s a i j h,fun _ h => ite_eq_right h,fun _ h => ite_eq_right h⟩

end Count

/-! ### The pass at Δ = 1 -/

section Rational
open _root_.XXZ.AnnalsGibbs.Product.Rational (pairZ on_full wtZ wtZ_step pZ scaledL_zero)
open _root_.XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear (G G_zero)
open _root_.XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds (rowZ)
variable {M n : ℕ} {u : ℂ}

theorem rowZ_zero (M : ℕ) (v : ℂ) (σ : Equiv.Perm (Fin n)) (i j : Fin (M+1)) :
    rowZ M 0 v σ i j = rowF id M Complex.I v σ i j := by
  rw [rowZ,scaledL_zero]
  rfl

theorem pass_rat (M : ℕ) (u : ℂ) (r : Bool) (i j : Aux M) :
    passR (localF id M Complex.I u) n r 0 i j = pairZ M M M 0 u (order r n) i j := by
  rw [passR_rows,pairZ,rowZ_zero,rowZ_zero,zero_div,add_zero,sub_zero]
  congr 3
  simp [G,scalarF,Q.Generic.ABA.Limit.s_zero]

theorem amp_rat (M : ℕ) (k : ℕ) : ampF id M Complex.I k = wtZ M 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ampF,Finset.prod_range_succ,← ampF,ih,wtZ_step]
    simp only [pZ,Q.Generic.ABA.Limit.s_zero,id]
    ring

theorem amp_ne (M : ℕ) {k : ℕ} (hk : k ≤ M) : ampF id M Complex.I k ≠ 0 := by
  rw [amp_rat]
  exact Product.Rational.wtZ_ne (Product.Rational.regular_at_zero M) hk

theorem anti_iff {M : ℕ} (i : Aux M) : i.1.val + i.2.val = M ↔ i.1 = i.2.rev := by
  rw [Fin.ext_iff,Fin.val_rev]
  omega

theorem lineF_eq (φ : ℂ → ℂ) (M : ℕ) (η : ℂ) (i : Aux M) :
    lineF φ M η i = if i.1 = i.2.rev then ampF φ M η i.2.rev.val else 0 := by
  rw [lineF]
  by_cases h : i.1.val + i.2.val = M
  · rw [ite_eq_left h,ite_eq_left ((anti_iff i).1 h),← (anti_iff i).1 h]
  · rw [ite_eq_right h,ite_eq_right (mt (anti_iff i).2 h)]

theorem dualF_eq (φ : ℂ → ℂ) (M : ℕ) (η : ℂ) (i : Aux M) :
    dualF φ M η i = if i.1 = i.2.rev then (((M:ℂ)+1) * ampF φ M η i.2.rev.val)⁻¹ else 0 := by
  rw [dualF]
  by_cases h : i.1.val + i.2.val = M
  · rw [ite_eq_left h,ite_eq_left ((anti_iff i).1 h),← (anti_iff i).1 h]
  · rw [ite_eq_right h,ite_eq_right (mt (anti_iff i).2 h)]

/-- The action of the pass on End(V) in the coordinates of `Product.Rational.word`. -/
def actR (M : ℕ) (u : ℂ) (σ : Equiv.Perm (Fin n)) (x y : Bits n) : EndSpace (M+1) →ₗ[ℂ] EndSpace (M+1) :=
  ((Product.Rational.scalar (M+1) Complex.I u)^n)⁻¹ • Product.Rational.word (M+1) Complex.I u (words σ x) (words σ y)

theorem pass_act (hu : u.re ≠ 0) (r : Bool) (i j : Aux (M+1)) (x y : Bits n) :
    passR (localF id (M+1) Complex.I u) n r 0 i j x y =
      ampF id (M+1) Complex.I i.2.rev.val / ampF id (M+1) Complex.I j.2.rev.val *
        actR M u (order r n) x y (Matrix.single j.1 j.2.rev 1) i.1 i.2.rev := by
  rw [pass_rat,on_full hu,Matrix.smul_apply,amp_rat,amp_rat]
  rfl

/-- A sum over the pairs (k, l) with k = l.rev. -/
theorem sum_anti {M : ℕ} (F : Aux M → ℂ) :
    (∑ i, if i.1 = i.2.rev then F i else 0) = ∑ k : Fin (M+1), F (k,k.rev) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k.rev]
  · simp
  · intro l _ hl
    rw [ite_eq_right]
    intro h
    exact hl (by rw [show k = l.rev from h,Fin.rev_rev])
  · simp

theorem sum_unit (M : ℕ) : ∑ k : Fin (M+1), Matrix.single k k (1:ℂ) = 1 := by
  ext a b
  simp only [Matrix.sum_apply,Matrix.single_apply,Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun k _ => ite_eq_right (fun e => h (e.1.symm.trans e.2))

theorem pass_line (hu : u.re ≠ 0) (r : Bool) (i : Aux (M+1)) (x y : Bits n) :
    ∑ j, passR (localF id (M+1) Complex.I u) n r 0 i j x y * lineF id (M+1) Complex.I j =
      (1 : Physical n) x y * lineF id (M+1) Complex.I i := by
  have h1 (j : Aux (M+1)) : passR (localF id (M+1) Complex.I u) n r 0 i j x y * lineF id (M+1) Complex.I j =
      if j.1 = j.2.rev then ampF id (M+1) Complex.I i.2.rev.val *
        actR M u (order r n) x y (Matrix.single j.1 j.2.rev 1) i.1 i.2.rev else 0 := by
    rw [pass_act hu,lineF_eq]
    split_ifs
    · have h2 := amp_ne (M+1) (show j.2.rev.val ≤ M+1 by omega)
      field_simp
    · rw [mul_zero]
  have hs : Product.Rational.Shifts Complex.I u := by
    intro j he
    exact hu (by simpa [Product.Rational.S] using congrArg Complex.re he)
  have h3 : actR M u (order r n) x y 1 = (1 : Physical n) x y • (1 : EndSpace (M+1)) := by
    have h4 := Product.Rational.scalar_invariant (hs.scalar_ne (M+1)) (words (order r n) x) (words (order r n) y) 1
    simp only [one_smul,Matrix.one_apply,(words (order r n)).injective.eq_iff] at h4
    exact h4
  rw [sum_congr rfl fun j _ => h1 j,sum_anti (fun j => ampF id (M+1) Complex.I i.2.rev.val *
        actR M u (order r n) x y (Matrix.single j.1 j.2.rev 1) i.1 i.2.rev)]
  simp only [Fin.rev_rev]
  rw [← Finset.mul_sum,← Matrix.sum_apply,← map_sum,sum_unit,h3,lineF_eq,Matrix.smul_apply,Matrix.one_apply (i:=i.1)]
  split_ifs <;> simp [mul_comm]

theorem localF_smooth {φ : ℂ → ℂ} (hφ : ∀ v, AnalyticAt ℂ φ v) (M : ℕ) (η u : ℂ) :
    StringsIX.Returns.Smooth (localF φ M η u) := by
  intro a i j
  suffices AnalyticAt ℂ (fun z => localF φ M η u a z i j) 0 from this.differentiableAt
  simp only [localF,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ ?_)
  intro c _
  simp only [Pass.pair,blockF,locF,Matrix.of_apply]
  have h1 (k : ℂ) : AnalyticAt ℂ (fun s : ℂ => φ (u+η+s/4+k)) 0 :=
    (hφ _).comp (f:=fun s : ℂ => u+η+s/4+k) (by fun_prop)
  have h2 (k : ℂ) : AnalyticAt ℂ (fun s : ℂ => φ (u-s/4+k)) 0 :=
    (hφ _).comp (f:=fun s : ℂ => u-s/4+k) (by fun_prop)
  exact (((h1 _).mul analyticAt_const).add analyticAt_const).mul (((h2 _).mul analyticAt_const).add analyticAt_const)

theorem laws_rat (hu : u.re ≠ 0) (M : ℕ) :
    Laws (localF id (M+1) Complex.I u) (lineF id (M+1) Complex.I) (dualF id (M+1) Complex.I) := by
  refine ⟨localF_smooth (fun v => analyticAt_id) _ _ _,fun a => ?_,?_⟩
  · funext i
    have h := pass_line (n:=1) hu false i (fun _ => a.1) (fun _ => a.2)
    have hp : path false (fun _ : Fin 1 => a.1) (fun _ => a.2) = [a] := by
      simp [path,line,words]
    have h1 (j : Aux (M+1)) : passR (localF id (M+1) Complex.I u) 1 false 0 i j (fun _ => a.1) (fun _ => a.2) =
        localF id (M+1) Complex.I u a 0 i j := by
      rw [passR,Matrix.of_apply,hp,StringsIX.Resonance.Opp.chainK_singleton]
    simp only [h1] at h
    have h2 : (fun _ : Fin 1 => a.1) = (fun _ => a.2) ↔ a.1 = a.2 := ⟨fun h => congrFun h 0,fun h => by rw [h]⟩
    rw [Matrix.one_apply] at h
    simp only [h2] at h
    refine h.trans ?_
    split_ifs <;> simp
  · have h (i : Aux (M+1)) : dualF id (M+1) Complex.I i * lineF id (M+1) Complex.I i =
        if i.1 = i.2.rev then ((((M+1:ℕ):ℂ)+1))⁻¹ else 0 := by
      rw [dualF_eq,lineF_eq]
      split_ifs
      · have h2 := amp_ne (M+1) (show i.2.rev.val ≤ M+1 by omega)
        field_simp
      · rw [mul_zero]
    rw [sum_congr rfl fun i _ => h i,sum_anti (fun _ => ((((M+1:ℕ):ℂ)+1))⁻¹)]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h3 : (((M+1:ℕ):ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (M+1)
    push_cast at h3 ⊢
    field_simp

/-- The pass at s = 0 without the scalar part, in the coordinates of `Product.Rational.entry`. -/
def offR (M : ℕ) (u : ℂ) (n : ℕ) (r : Bool) (i j : Aux (M+1)) : Physical n :=
  ∑ l : ScalarQuotient.Coord (M+1), ∑ k : ScalarQuotient.Coord (M+1),
    (ampF id (M+1) Complex.I i.2.rev.val / ampF id (M+1) Complex.I j.2.rev.val * ScalarQuotient.unit l i.1 i.2.rev *
      ScalarQuotient.coords (M+1) (Matrix.single j.1 j.2.rev 1) k) • Product.Rational.entry (M+1) Complex.I u (order r n) l k

theorem coord_split {m : ℕ} (A : EndSpace m) (a b : Fin (m+1)) :
    A a b = (∑ l, ScalarQuotient.coords m A l * ScalarQuotient.unit l a b) + if a = b then A 0 0 else 0 := by
  have h := congrFun (congrFun (ScalarQuotient.lift_coords A) a) b
  simp only [ScalarQuotient.lift,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply,
    mul_ite,mul_one,mul_zero] at h
  rw [h,sub_add_cancel]

theorem coords_actR (u : ℂ) (σ : Equiv.Perm (Fin n)) (x y : Bits n) (G : EndSpace (M+1)) (l : ScalarQuotient.Coord (M+1)) :
    ScalarQuotient.coords (M+1) (actR M u σ x y G) l =
      ∑ k, Product.Rational.entry (M+1) Complex.I u σ l k x y * ScalarQuotient.coords (M+1) G k :=
  (congrFun (Product.Rational.entry_action (M+1) Complex.I u σ x y G) l).symm

/-- The coefficient of the scalar line in the pass at s = 0. -/
def tailR (M : ℕ) (u : ℂ) (n : ℕ) (r : Bool) (j : Aux (M+1)) : Physical n := Matrix.of fun x y =>
  (ampF id (M+1) Complex.I j.2.rev.val)⁻¹ * actR M u (order r n) x y (Matrix.single j.1 j.2.rev 1) 0 0

theorem offR_apply (u : ℂ) (r : Bool) (i j : Aux (M+1)) (x y : Bits n) : offR M u n r i j x y =
    ampF id (M+1) Complex.I i.2.rev.val / ampF id (M+1) Complex.I j.2.rev.val * ∑ l, ScalarQuotient.coords (M+1)
      (actR M u (order r n) x y (Matrix.single j.1 j.2.rev 1)) l * ScalarQuotient.unit l i.1 i.2.rev := by
  simp only [offR,coords_actR,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring

theorem pass_split (hu : u.re ≠ 0) (r : Bool) (i j : Aux (M+1)) : passR (localF id (M+1) Complex.I u) n r 0 i j =
    offR M u n r i j + lineF id (M+1) Complex.I i • tailR M u n r j := by
  ext x y
  rw [Matrix.add_apply,Matrix.smul_apply,offR_apply,pass_act hu,lineF_eq,
    coord_split (actR M u (order r n) x y (Matrix.single j.1 j.2.rev 1)) i.1 i.2.rev,mul_add]
  congr 1
  rw [tailR,Matrix.of_apply,smul_eq_mul]
  split_ifs <;> ring

theorem resR_split (hu : u.re ≠ 0) (i j : Aux (M+1)) :
    resR (localF id (M+1) Complex.I u) (lineF id (M+1) Complex.I) (dualF id (M+1) Complex.I) n i j =
      offR M u n false i j - lineF id (M+1) Complex.I i • ∑ k, dualF id (M+1) Complex.I k • offR M u n false k j := by
  have hd := (laws_rat hu M).dual
  simp only [resR,rowR,pass_split hu,smul_add,Finset.sum_add_distrib,
    smul_smul _ (lineF id (M+1) Complex.I _) (tailR M u n false j),← Finset.sum_smul,hd,one_smul]
  abel

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {x y : X → ℝ}

theorem pt_re (M : ℕ) (x y : ℝ) : (Product.Rational.pt M x y).re = x/2 := by
  simp [Product.Rational.pt]

/-- Lemma 3.1 at Δ = 1: the pass is bounded in norm, uniformly in the length and on compact sets of spectral parameters. -/
theorem pass_bound (M : ℕ) (hx : Continuous x) (hy : Continuous y) (h : ∀ s, |y s| < 1) (hne : ∀ s, x s ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ s n r i j,
      ‖passR (localF id (M+1) Complex.I (Product.Rational.pt (M+1) (x s) (y s))) n r 0 i j‖ ≤ R := by
  obtain ⟨B,hB,hb⟩ := Product.Rational.compact_operator (M:=M) hx hy h hne
  obtain ⟨C,hC⟩ := (Set.finite_range (fun p : Fin (M+2) × Fin (M+2) =>
    ‖wtZ (M+1) 0 p.1.val / wtZ (M+1) 0 p.2.val‖)).bddAbove
  have hc (i j : Fin (M+2)) : ‖wtZ (M+1) 0 i.val / wtZ (M+1) 0 j.val‖ ≤ |C| :=
    (hC (Set.mem_range_self (i,j))).trans (le_abs_self C)
  have o : ScalarQuotient.Coord (M+1) := ⟨(1,0),fun h => one_ne_zero (congrArg Prod.fst h)⟩
  refine ⟨|C| * B + 1,by positivity,fun s n r i j => ?_⟩
  have hu : (Product.Rational.pt (M+1) (x s) (y s)).re ≠ 0 := by
    rw [pt_re]
    exact div_ne_zero (hne s) two_ne_zero
  rw [pass_rat,on_full hu,norm_smul]
  exact (mul_le_mul (hc _ _) ((le_add_of_nonneg_right (norm_nonneg _)).trans (hb s n (order r n) j.1 j.2.rev i.1 i.2.rev o o))
    (norm_nonneg _) (abs_nonneg C)).trans (le_add_of_nonneg_right zero_le_one)

/-- Lemma 3.1 at Δ = 1: the residual part of the pass decays exponentially in the Gibbs state of the free chain, with constants
that are uniform near z. -/
theorem res_decay (M : ℕ) {x y : ℝ} (hx : x ≠ 0) (hy : |y| < 1) (b z Δ : ℝ) :
    ∃ W g : ℝ, 0 < W ∧ 0 < g ∧ ∀ᶠ w in 𝓝 z, ∀ n i j, StringsIX.Resonance.Opp.Both (rootAt b w Δ)
      (resR (localF id (M+1) Complex.I (Product.Rational.pt (M+1) x y)) (lineF id (M+1) Complex.I) (dualF id (M+1) Complex.I)
        n i j) (W * Real.exp (-g*n)) := by
  let Z := Set.Icc (z-1) (z+1)
  have hc : CompactSpace Z := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨C,hρ⟩ := Gibbs.Bond.free_actual (continuous_const (y:=b))
    (show Continuous (fun e : Z => (e:ℝ)) from continuous_subtype_val) (continuous_const (y:=Δ))
  obtain ⟨W,g,hW,hg,hw⟩ := Product.Rational.compact_decay (M:=M) (X:=Unit) (continuous_const (y:=x)) (continuous_const (y:=y))
    (fun _ => hy) (fun _ => hx) hρ
  have hu : (Product.Rational.pt (M+1) x y).re ≠ 0 := by
    rw [pt_re]
    exact div_ne_zero hx two_ne_zero
  have o : Nonempty (ScalarQuotient.Coord (M+1)) := ⟨⟨(1,0),fun h => one_ne_zero (congrArg Prod.fst h)⟩⟩
  let c (i j : Aux (M+1)) (l k : ScalarQuotient.Coord (M+1)) : ℂ :=
    ampF id (M+1) Complex.I i.2.rev.val / ampF id (M+1) Complex.I j.2.rev.val * ScalarQuotient.unit l i.1 i.2.rev *
      ScalarQuotient.coords (M+1) (Matrix.single j.1 j.2.rev 1) k
  obtain ⟨J,hJ⟩ := (Set.finite_range (fun p : (Aux (M+1) × Aux (M+1)) ×
    ScalarQuotient.Coord (M+1) × ScalarQuotient.Coord (M+1) => ‖c p.1.1 p.1.2 p.2.1 p.2.2‖)).bddAbove
  obtain ⟨E,hE⟩ := (Set.finite_range (fun i : Aux (M+1) => ‖lineF id (M+1) Complex.I i‖ + ‖dualF id (M+1) Complex.I i‖)).bddAbove
  have hc' (i j l k) : ‖c i j l k‖ ≤ |J| := (hJ (Set.mem_range_self ((i,j),l,k))).trans (le_abs_self J)
  have he (i : Aux (M+1)) : ‖lineF id (M+1) Complex.I i‖ ≤ |E| :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hE (Set.mem_range_self i))).trans (le_abs_self E)
  have hf (i : Aux (M+1)) : ‖dualF id (M+1) Complex.I i‖ ≤ |E| :=
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (hE (Set.mem_range_self i))).trans (le_abs_self E)
  let q : ℝ := Fintype.card (ScalarQuotient.Coord (M+1))
  let a : ℝ := Fintype.card (Aux (M+1))
  let V := q * (q * (|J| * W))
  refine ⟨V + |E| * (a * (|E| * V)) + 1,g,by positivity,hg,?_⟩
  filter_upwards [show Z ∈ 𝓝 z from Icc_mem_nhds (by linarith) (by linarith)] with w hw' n i j
  have h1 (i j : Aux (M+1)) : StringsIX.Resonance.Opp.Both (rootAt b w Δ)
      (offR M (Product.Rational.pt (M+1) x y) n false i j) (V * Real.exp (-g*n)) := by
    refine (StringsIX.Resonance.Opp.Both.sum fun l => StringsIX.Resonance.Opp.Both.sum fun k =>
      (StringsIX.Resonance.Opp.Both.of_add (hw () ⟨w,hw'⟩ n false l k)).scale (hc' i j l k)).le (le_of_eq ?_)
    simp only [V]
    ring
  rw [resR_split hu]
  refine ((h1 i j).minus ((StringsIX.Resonance.Opp.Both.sum fun k => (h1 k j).scale (hf k)).scale (he i))).le ?_
  have h2 : V * Real.exp (-g*n) + |E| * ((Fintype.card (Aux (M+1)):ℝ) * (|E| * (V * Real.exp (-g*n)))) =
      (V + |E| * (a * (|E| * V))) * Real.exp (-g*n) := by
    simp only [a]
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

/-- **The constants of the double pass at Δ = 1**, for every coupling, field and anisotropy of the Gibbs weight. -/
theorem rat_bulk (M : ℕ) {x y : ℝ} (hx : x ≠ 0) (hy : |y| < 1) (b z Δ : ℝ) :
    ∃ B K δ : ℝ, Bulk (localF id (M+1) Complex.I (Product.Rational.pt (M+1) x y)) (lineF id (M+1) Complex.I)
      (dualF id (M+1) Complex.I) b z Δ B K δ := by
  have hu : (Product.Rational.pt (M+1) x y).re ≠ 0 := by
    rw [pt_re]
    exact div_ne_zero hx two_ne_zero
  obtain ⟨R,hR,hr⟩ := pass_bound M (X:=Unit) (continuous_const (y:=x)) (continuous_const (y:=y)) (fun _ => hy) (fun _ => hx)
  obtain ⟨W,g,hW,hg,hw⟩ := res_decay M hx hy b z Δ
  obtain ⟨B,K,δ,hc⟩ := capsR_of_decay (laws_rat hu M) hR (fun n i j => hr () n false i j) hW hg hw
  exact ⟨B,K,δ,laws_rat hu M,respR_preserves (graded_localF rfl _),hc⟩

end Rational

#print axioms passR_rows
#print axioms laws_rat
#print axioms pass_bound
#print axioms res_decay
#print axioms rat_bulk
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end
