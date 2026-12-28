import XXZ.PhaseThreeRadiusInterior
/-! General marked endpoints from ../lean/XXZ/ (4.19). The reciprocal-root
    calculation is from ReciprocalRootMultiplicity and FusionPhysicalBaseRow.
    The formulas used at the first row are those of FusionWidePhysical and
    FusionPhysicalFirstUniform. Only InShell, Inner, radii and the definitions
    of the products are needed from FusionAnnularRemainder, FusionWideInterior
    and FusionWideEndpoint. -/
namespace XXZ

open Polynomial

private theorem reciprocal_factor_product (s : Multiset ℂ) (v : ℂ) (hv : v ≠ 0)
    (hs : ∀ a ∈ s, a ≠ 0) :
    v ^ s.card * (s.map (fun a => v⁻¹ - a)).prod =
      (s.map (fun a => -a)).prod * (s.map (fun a => v - a⁻¹)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have htail := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    have hf : v * (v⁻¹ - a) = (-a) * (v - a⁻¹) := by
      field_simp
      ring
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
    calc
      _ = (v * (v⁻¹ - a)) * (v ^ s.card * (s.map (fun b => v⁻¹ - b)).prod) := by ring
      _ = _ := by rw [hf, htail]; ring

private theorem eval_linear_factor_product (s : Multiset ℂ) (v : ℂ) :
    ((s.map (fun a => X - C a)).prod : Polynomial ℂ).eval v =
      (s.map (fun a => v - a)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]
end XXZ

noncomputable section
namespace XXZ.FusionAnnularRemainder
def InShell (z : ℂ) : Prop := 1/2≤‖z‖ ∧ ‖z‖≤2
end XXZ.FusionAnnularRemainder
namespace XXZ.FusionWideInterior
/-- R is the outer radius; these are the two inner comparison circles. -/
def Inner (R : ℝ) (Y : ℂ) : Prop := ‖Y‖=1/R ∨ ‖Y‖=2/R

theorem radii {R : ℝ} {Y : ℂ} (large : 8≤R) (hy : Inner R Y) :
    ‖Y‖≤1/4 ∧ ‖Y⁻¹‖≤R ∧ ‖Y‖*(R/2)≤1 := by
  have pos : 0<R := by linarith
  rw [norm_inv]
  rcases hy with h|h <;> rw [h] <;> constructor
  all_goals try (rw [div_le_iff₀ pos];linarith)
  all_goals constructor
  all_goals try (rw [inv_div];nlinarith)
  all_goals field_simp [pos.ne']
  all_goals norm_num
end XXZ.FusionWideInterior
namespace XXZ.FusionWideEndpoint
open FusionWideInterior (Inner)
open FusionAnnularRemainder (InShell)
/-- The ratio at the two arguments of the same normalized linear factor. -/
def factors (xs : List ℂ) (u v : ℂ) : ℂ :=
  (xs.map (fun a => (1-u*a)/(1-v*a))).prod
def shellFactor (Y z : ℂ) := (-z)*(1-Y/z)/(1-Y*z)
/-- At the step j, nums are reciprocals of J_{j-1} zeros; dens are the raw
coefficients of u, Pi, barPi and T from the previous normalized transfer row.
For j=1 the two lists instead contain the bare numerator and denominator. -/
def Previous (R : ℝ) (d : ℕ) (nums dens : List ℂ) (xo xi : ℂ) : Prop :=
  nums.length+dens.length≤6*d ∧ (∀ z∈nums, ‖z‖≤R/2) ∧
  (∀ z∈dens, ‖z‖≤R/2) ∧ ‖xo‖≤2 ∧ ‖xi⁻¹‖≤2

/-- Cancelling reciprocal denominators in the explicit row (1).
xs consists of the normalized roots at j-1,j+1, and tail contains the
strictly deeper q-shifted roots in both lists defining T_j. -/
def endpoint (d : ℕ) (nums dens xs tail : List ℂ) (q Y xo xi : ℂ) :=
  -Y^d * (xo/xi * (factors nums (q*Y⁻¹) (q*Y) * factors dens (q*Y) (q*Y⁻¹))) *
  ((xs.map (shellFactor Y)).prod * factors tail Y⁻¹ Y)
end XXZ.FusionWideEndpoint
open Polynomial Finset
namespace XXZ.FusionWidePhysical
open FusionWideEndpoint (factors shellFactor endpoint)
private def prodRoot (Y : ℂ) (xs : List ℂ) := (xs.map (fun x => Y-x)).prod

private theorem evaluation {A : ℂ[X]} (mon : A.Monic) (m : Mark) {c : ℂ}
    (mark : m.marks A c) (Y : ℂ) :
    A.eval (c*Y)=c^m.roots.length*prodRoot Y m.roots := by
  rw [(IsAlgClosed.splits A).eval_eq_prod_roots_of_monic mon,←mark]
  simp only [Multiset.map_coe,Multiset.prod_coe,List.map_map,Function.comp_def]
  simp_rw [←mul_sub, List.prod_map_mul]
  simp [prodRoot]

private def rootRat (Y : ℂ) (xs : List ℂ) := (xs.map (fun z => (Y-z)/(Y⁻¹-z))).prod

private theorem quotient {A : ℂ[X]} (mon : A.Monic) (m : Mark) {c : ℂ}
    (nc : c≠0) (mark : m.marks A c) (Y : ℂ) :
    A.eval (c*Y)/A.eval (c*Y⁻¹) = rootRat Y m.roots := by
  rw [evaluation mon m mark,evaluation mon m mark,mul_div_mul_left _ _ (pow_ne_zero _ nc)]
  generalize m.roots=xs
  induction xs with
  | nil => simp [prodRoot,rootRat]
  | cons a xs h =>
    change ((Y-a)*prodRoot Y xs)/((Y⁻¹-a)*prodRoot Y⁻¹ xs) = _*rootRat Y xs
    rw [mul_div_mul_comm,h]

private theorem deep_identity {Y z : ℂ} (nz : Y≠0) :
    (Y-z)/(Y⁻¹-z)=Y^2*((1-Y⁻¹*z)/(1-Y*z)) := by
  rw [show Y-z=Y*(1-Y⁻¹*z) by field_simp,
    show Y⁻¹-z=Y⁻¹*(1-Y*z) by field_simp, mul_div_mul_comm]
  simp [div_eq_mul_inv,pow_two]

private theorem mid_identity {Y z : ℂ} (ny : Y≠0) (nz : z≠0) :
    (Y-z)/(Y⁻¹-z)=Y*shellFactor Y z := by
  rw [show Y-z=(-z)*(1-Y/z) by field_simp;ring,
    show Y⁻¹-z=Y⁻¹*(1-Y*z) by field_simp, mul_div_mul_comm]
  simp only [shellFactor,div_eq_mul_inv,inv_inv]
  ring

private theorem shall_identity {Y q z : ℂ} (nq : q≠0) (nz : z≠0) :
    (Y-z)/(Y⁻¹-z) =
      (1-q*Y*(z⁻¹/q))/(1-q*Y⁻¹*(z⁻¹/q)) := by
  have f (v : ℂ) : v-z=(-z)*(1-q*v*(z⁻¹/q)) := by field_simp;ring
  rw [f Y,f Y⁻¹,mul_div_mul_left _ _ (neg_ne_zero.mpr nz)]

private theorem marked_ratio (m : Mark) {q Y : ℂ} (nq : q≠0) (ny : Y≠0)
    (rootNZ : ∀ z∈m.roots, z≠0) :
    rootRat Y m.roots =
    Y^(m.middle.length+2*m.deep.length) *
      ((m.middle.map (shellFactor Y)).prod * factors m.deep Y⁻¹ Y) *
      factors (m.shallow.map (fun z => z⁻¹/q)) (q*Y) (q*Y⁻¹) := by
  have deep (xs : List ℂ) : rootRat Y xs=Y^(2*xs.length)*factors xs Y⁻¹ Y := by
    induction xs with
    | nil => simp [rootRat,factors]
    | cons a xs ih =>
      change (Y-a)/(Y⁻¹-a)*rootRat Y xs=Y^(2*(xs.length+1))*(_*factors xs Y⁻¹ Y)
      rw [deep_identity ny,ih,show 2*(xs.length+1)=2+2*xs.length by omega,pow_add]
      ring
  have mid (xs : List ℂ) (ne : ∀ z∈xs, z≠0) :
      rootRat Y xs=Y^xs.length*(xs.map (shellFactor Y)).prod := by
    induction xs with
    | nil => simp [rootRat]
    | cons a xs ih =>
      change (Y-a)/(Y⁻¹-a)*rootRat Y xs=Y^(xs.length+1)*(shellFactor Y a*(xs.map (shellFactor Y)).prod)
      rw [mid_identity ny (ne a (by simp)),ih (fun z hz => ne z (by simp [hz])),pow_succ]
      ring
  have shall (xs : List ℂ) (ne : ∀ z∈xs, z≠0) :
      rootRat Y xs=factors (xs.map (fun z => z⁻¹/q)) (q*Y) (q*Y⁻¹) := by
    induction xs with
    | nil => simp [rootRat,factors]
    | cons a xs ih =>
      change (Y-a)/(Y⁻¹-a)*rootRat Y xs=(_/_)*factors (xs.map (fun z => z⁻¹/q)) (q*Y) (q*Y⁻¹)
      rw [shall_identity nq (ne a (by simp)),ih (fun z hz => ne z (by simp [hz]))]
  have app (xs ys : List ℂ) : rootRat Y (xs++ys)=rootRat Y xs*rootRat Y ys := by simp [rootRat]
  rw [Mark.roots,app,app,deep,mid m.middle (fun z h => rootNZ z (by simp [Mark.roots,h])),
    shall m.shallow (fun z h => rootNZ z (by simp [Mark.roots,h])),pow_add]
  ring
/-- For a genuine monic Baxter polynomial A, take any exhaustive three-way
marking of its roots at each of the two actual shifts. There is no hypothesis
involving V, W, G, a row factorization, or an eigenvalue identity. -/
theorem direct_endpoint (L : ℕ) (A : ℂ[X]) (mon : A.Monic) {q Y : ℂ} (nq : q≠0) (ny : Y≠0)
    (recip : ∀ z : ℂ, z≠0 → A.eval z=z^L*A.eval z⁻¹) (j : ℤ) (m n : Mark)
    (lm : m.marks A (q^(j-1))) (ln : n.marks A (q^(j+1)))
    (nm : ∀ z∈m.roots,z≠0) (nn : ∀ z∈n.roots,z≠0) :
    V L q A (-j) Y / V L q A j Y =
     endpoint (count m+count n) (List.replicate (2*L+1) (scaled q j))
       (negative q j (m.shallow++n.shallow)) (m.middle++n.middle)
       (m.deep++n.deep) q Y 1 1 := by
  rw [flip L nq ny A recip j,neg_div]
  have algebra (a b c x x' y y' z : ℂ) :
      (2*a/(c*x'*y'))/(2*b/(z*x*y)) = (a/b)*(z/c)*(x/x')*(y/y') := by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have rat : -(V L q A j Y⁻¹ / V L q A j Y) =
      -(((q^j*Y⁻¹-1)/(q^j*Y-1))^(2*L+1))*((q^j*Y+1)/(q^j*Y⁻¹+1))*
      (A.eval (q^(j-1)*Y)/A.eval (q^(j-1)*Y⁻¹))*
      (A.eval (q^(j+1)*Y)/A.eval (q^(j+1)*Y⁻¹)) := by
    unfold V
    rw [algebra,div_pow]
    ring
  rw [rat,quotient mon m (zpow_ne_zero _ nq) lm,quotient mon n (zpow_ne_zero _ nq) ln,
    marked_ratio m nq ny nm,marked_ratio n nq ny nn]
  have fliparg (x y : ℂ) : (x-1)/(y-1)=(1-x)/(1-y) := by
    rw [←neg_div_neg_eq];congr 1 <;> ring
  have qc (z : ℂ) : q*z*scaled q j=q^j*z := by unfold scaled;field_simp
  unfold endpoint negative
  simp only [factors,List.map_replicate,List.prod_replicate,List.map_cons,List.prod_cons,
    List.map_append,List.prod_append,mul_neg,sub_neg_eq_add,one_div,inv_one,one_mul,pow_add,count,
    List.map_map,Function.comp_def,qc,fliparg (q^j*Y⁻¹) (q^j*Y)]
  ring

theorem normalized_sum (L j : ℕ) (q Y : ℂ) (A : ℂ[X])
    (regular : V L q A (j+2:ℕ) Y≠0) :
    W L q A (j+2) Y / V L q A (j+2:ℕ) Y-1 =
      V L q A (-(j+2:ℕ):ℤ) Y / V L q A (j+2:ℕ) Y +
      W L q A j Y / V L q A (j+2:ℕ) Y := by
  rw [split,add_div,add_div,div_self regular]
  ring
end XXZ.FusionWidePhysical
end
noncomputable section
open Polynomial Filter Set
namespace XXZ.FusionPhysicalBaseRow
open FusionPhysicalShallowShift FusionPhysicalAnnulus FusionPhysicalRowComparison FusionWidePhysical
open WronskianFusionEndpoint (ClearedWronskian)
def flip (r : ℤ × ℂ) : ℤ × ℂ := (-r.1, r.2⁻¹)

theorem reciprocal_roots {L : ℕ} {A : ℂ[X]} (mon : A.Monic) (deg : A.natDegree=L)
    (a0 : A.eval 0=1) (recip : ∀ z : ℂ, z≠0 → A.eval z=z^L*A.eval z⁻¹) :
    A.roots.map Inv.inv = A.roots := by
  have ev := (IsAlgClosed.splits A).eval_eq_prod_roots_of_monic mon
  have len : L=A.roots.card := deg.symm.trans (by simpa using (IsAlgClosed.splits A).natDegree_eq_card_roots)
  have nz (v) (h : v∈A.roots) : v≠0 := by
    rintro rfl
    have bad : A.eval 0=0 := (mem_roots mon.ne_zero).mp h
    exact one_ne_zero (a0 ▸ bad)
  have prod : (A.roots.map (fun a => -a)).prod=1 := by simpa using (ev 0).symm.trans a0
  let S := A.roots.map Inv.inv
  let B : ℂ[X] := (S.map (fun a => X-C a)).prod
  have id : X*B=X*A := by
    apply Polynomial.funext
    intro v
    simp only [eval_mul,eval_X]
    by_cases h:v=0
    · simp [h]
    · apply congrArg (v*·)
      rw [recip _ h,len,ev,reciprocal_factor_product _ _ h nz,prod,one_mul]
      simpa [B,S,Multiset.map_map,Function.comp_def] using eval_linear_factor_product S v
  have roots := congrArg Polynomial.roots (mul_left_cancel₀ X_ne_zero id)
  exact (roots_multiset_prod_X_sub_C S).symm.trans roots

private def shellSet : Set (ℤ × ℂ) := {r | 1/2≤‖r.2‖ ∧ ‖r.2‖≤2}

private theorem injective_on_shell {q : ℂ} (nq : q≠0) (small : ‖q‖<1/4) :
    InjOn (actual q) shellSet := by
  have pos := norm_pos_iff.mpr nq
  have separate (a b : ℤ × ℂ) (ha : a∈shellSet) (hb : b∈shellSet) (lt : a.1<b.1) :
      actual q a ≠ actual q b := by
    intro eq
    have p : ‖q‖^(b.1-a.1)≤‖q‖ := by
      simpa using zpow_le_zpow_right_of_le_one₀ pos (by linarith : ‖q‖≤1) (by omega : 1≤b.1-a.1)
    have h : a.2=q^(b.1-a.1)*b.2 := by
      apply mul_left_cancel₀ (zpow_ne_zero a.1 nq)
      rwa [←mul_assoc,←zpow_add₀ nq,show a.1+(b.1-a.1)=b.1 by omega]
    have d := congrArg norm h
    rw [norm_mul,norm_zpow] at d
    have bnd := mul_le_mul p hb.2 (norm_nonneg _) pos.le
    linarith [ha.1]
  intro a ha b hb eq
  have same : a.1=b.1 := by
    rcases lt_trichotomy a.1 b.1 with h|h|h
    · exact (separate a b ha hb h eq).elim
    · exact h
    · exact (separate b a hb ha h eq.symm).elim
  apply Prod.ext same
  change q^a.1*a.2=q^b.1*b.2 at eq
  rw [same] at eq
  exact mul_left_cancel₀ (zpow_ne_zero _ nq) eq

/-- Separation of adjacent shells makes the reciprocal labeling intrinsic. -/
theorem reciprocal_marks {q : ℂ} (nq : q≠0) (small : ‖q‖<1/4) {A : ℂ[X]} {xs : Layers}
    (marks : Marks q xs A) (inv : A.roots.map Inv.inv=A.roots)
    (shell : ∀r∈xs, 1/2≤‖r.2‖ ∧ ‖r.2‖≤2) : (xs.map flip).Perm xs := by
  have sh (r) (hr:r∈xs) : flip r∈shellSet := by
    have h:=shell r hr
    have p : 0<‖r.2‖ := by linarith [h.1]
    change 1/2≤‖r.2⁻¹‖ ∧ ‖r.2⁻¹‖≤2
    rw [norm_inv,←one_div]
    exact ⟨one_div_le_one_div_of_le p h.2,by rw [div_le_iff₀ p];linarith [h.1]⟩
  have eq : ((xs.map flip).map (actual q)).Perm (xs.map (actual q)) := by
    apply Multiset.coe_eq_coe.mp
    have h := (congrArg (Multiset.map Inv.inv) marks).trans (inv.trans marks.symm)
    simpa [List.map_map,Multiset.map_coe,Function.comp_def,flip,actual,zpow_neg,mul_inv_rev,mul_comm] using h
  let g := Function.invFunOn (actual q) shellSet
  have left := (injective_on_shell nq small).leftInvOn_invFunOn
  have restore (ys : Layers) (h : ∀r∈ys,r∈shellSet) : (ys.map (actual q)).map g=ys := by
    simpa [List.map_map] using (List.map_congr_left (f:=g ∘ actual q) (g:=id) (l:=ys)
      (fun r hr=>left (h r hr)))
  have h := eq.map g
  rw [restore _ (by intro r hr; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr; exact sh a ha),
    restore xs shell] at h
  exact h
end XXZ.FusionPhysicalBaseRow
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalFirstUniform
open FusionPhysicalShallowShift (Layers Marks actual marked_nonzero)
open FusionPhysicalAnnulus (rootAt selected)
open FusionWidePhysical (Mark count V W scaled negative)
open FusionAnnularRemainder (InShell)
open FusionWideInterior (Inner)
open FusionPhysicalBaseRow (flip)

def markAt (q : ℂ) (e : ℤ) (xs : Layers) : Mark :=
  ⟨(xs.filter (fun r=>e<r.1)).map (rootAt q e),selected q e xs,
    (xs.filter (fun r=>r.1<e)).map (rootAt q e)⟩

theorem partition (e : ℤ) (xs : Layers) :
    ((xs.filter (fun r=>e<r.1))++(xs.filter (fun r=>r.1=e))++
      (xs.filter (fun r=>r.1<e))).Perm xs := by
  apply List.perm_iff_count.mpr
  intro a
  induction xs with
  | nil => simp
  | cons r xs ih =>
    rcases lt_trichotomy r.1 e with p|p|p
    · simp [p,p.asymm,p.ne,List.count_append,List.count_cons] at ih ⊢
      split_ifs <;> omega
    · simp [p,List.count_append,List.count_cons] at ih ⊢
      split_ifs <;> omega
    · simp [p,p.asymm,p.ne',List.count_append,List.count_cons] at ih ⊢
      exact ih

theorem perm_at (q : ℂ) (e : ℤ) (xs : Layers) :
    (markAt q e xs).roots.Perm (xs.map (rootAt q e)) := by
  simpa only [Mark.roots,markAt,selected,List.map_append] using (partition e xs).map (rootAt q e)

theorem lengths (q : ℂ) (e : ℤ) (xs : Layers) :
    (markAt q e xs).deep.length+(markAt q e xs).middle.length+
      (markAt q e xs).shallow.length=xs.length := by
  simpa only [Mark.roots,List.length_append,List.length_map] using (perm_at q e xs).length_eq

theorem marks_at {q : ℂ} (nq:q≠0) {xs : Layers} {A : ℂ[X]} (marks:Marks q xs A) (e:ℤ) :
    (markAt q e xs).marks A (q^e) := by
  have fac (r : ℤ × ℂ) : q^e*rootAt q e r=actual q r := by
    rw [rootAt,actual,←mul_assoc,←zpow_add₀ nq,show e+(r.1-e)=r.1 by omega]
  apply Eq.trans _ marks
  apply Multiset.coe_eq_coe.mpr
  simpa only [List.map_map,Function.comp_def,fac] using ((perm_at q e xs).map (fun z=>q^e*z))

theorem roots_nonzero {q : ℂ} (nq:q≠0) {xs:Layers} (nz:∀r∈xs,r.2≠0)
    (e:ℤ) (z:ℂ) (hz:z∈(markAt q e xs).roots) : z≠0 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ((perm_at q e xs).mem_iff.mp hz)
  exact mul_ne_zero (zpow_ne_zero _ nq) (nz _ hr)

theorem middle_bound {q : ℂ} {xs:Layers} (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2)
    (e:ℤ) (z:ℂ) (hz:z∈(markAt q e xs).middle) : InShell z := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  have ⟨mem,eq⟩ := List.mem_filter.mp hr
  simp only [decide_eq_true_eq] at eq
  simpa [rootAt,eq,InShell] using shell r mem

theorem deep_bound {q : ℂ} (nq:q≠0) (uq:‖q‖≤1) {xs:Layers}
    (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2)
    (e:ℤ) (z:ℂ) (hz:z∈(markAt q e xs).deep) : ‖z‖≤2*‖q‖ := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  have ⟨mem,eq⟩ := List.mem_filter.mp hr
  simp only [decide_eq_true_eq] at eq
  have power : ‖q‖^(r.1-e)≤‖q‖ := by
    simpa using zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr nq) uq (by omega : 1≤r.1-e)
  rw [rootAt,norm_mul,norm_zpow,mul_comm (2:ℝ)]
  exact mul_le_mul power (shell r mem).2 (norm_nonneg _) (norm_nonneg _)

theorem shallow_bound {q : ℂ} (nq:q≠0) (uq:‖q‖≤1) {xs:Layers}
    (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2) (e:ℤ) (z:ℂ)
    (hz:z∈(markAt q e xs).shallow) : ‖z⁻¹/q‖≤2 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  have ⟨mem,eq⟩ := List.mem_filter.mp hr
  simp only [decide_eq_true_eq] at eq
  have sh := (shell r mem).1
  have inv : ‖r.2⁻¹‖≤2 := by
    rw [norm_inv,inv_le_comm₀ (by linarith : 0<‖r.2‖) (by norm_num)]
    linarith
  have power : ‖q‖^(e-r.1-1)≤1 := by
    simpa using zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr nq) uq (by omega : 0≤e-r.1-1)
  have fac : (rootAt q e r)⁻¹/q=q^(e-r.1-1)*r.2⁻¹ := by
    rw [rootAt,mul_inv_rev,zpow_sub₀ nq (e-r.1) 1,zpow_one,
      show e-r.1= -(r.1-e) by omega,zpow_neg];ring
  rw [fac,norm_mul,norm_zpow]
  simpa using mul_le_mul power inv (norm_nonneg _) zero_le_one

theorem center_count {q:ℂ} {xs:Layers} (mirror:(xs.map flip).Perm xs) :
    count (markAt q 0 xs)=xs.length := by
  have h := (mirror.filter (fun r=>decide (r.1<0))).length_eq
  have same : (markAt q 0 xs).deep.length=(markAt q 0 xs).shallow.length := by
    simpa [markAt,List.filter_map,Function.comp_def,FusionPhysicalBaseRow.flip] using h
  have total := lengths q 0 xs
  unfold count
  omega

theorem length_marks {q : ℂ} {A : ℂ[X]} {L:ℕ} {xs:Layers}
    (deg:A.natDegree=L) (marks:Marks q xs A) : xs.length=L := by
  have eq : xs.length=A.roots.card := by simpa using congrArg Multiset.card marks
  exact eq.trans ((by simpa using ((IsAlgClosed.splits A).natDegree_eq_card_roots).symm :
    A.roots.card=A.natDegree).trans deg)
end XXZ.FusionPhysicalFirstUniform
