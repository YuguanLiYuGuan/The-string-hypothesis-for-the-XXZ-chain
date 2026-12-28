import XXZ.PhaseThreeRadiusStrict
import XXZ.Step36Infinity

/-! Coefficients on the compact scalar family. Adapted from
PolynomialAnnularFactorContinuity and FusionPhysicalHoleContinuity,
using the coefficient recursion of PhaseThreeRadiusWronskian and the
actual normalized numerator of PhaseThreeAtSignEndpoint. -/
noncomputable section
open Polynomial Metric Set Filter Topology
open scoped Classical
namespace XXZ.Arithmetic.Exterior.Window

theorem block_dvd (P : ℂ[X]) : block P ∣ P := by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (block_monic P).ne_zero
  rw [block_roots]
  exact Multiset.filter_le _ _

private theorem coeff_of_eval {Y : Type*} [TopologicalSpace Y] {m : ℕ} {K : Y → ℂ[X]}
    (deg : ∀ y, (K y).natDegree ≤ m) (ev : ∀ z, Continuous fun y => (K y).eval z) (i : ℕ) :
    Continuous fun y => (K y).coeff i := by
  let z (i : Fin (m+1)) := (i.val:ℂ)
  have hz : Function.Injective z := by
    intro j k h
    apply Fin.ext
    unfold z at h
    exact_mod_cast h
  have eq (y : Y) : K y = Lagrange.interpolate Finset.univ z (fun j => (K y).eval (z j)) := by
    apply Lagrange.eq_interpolate hz.injOn
    rw [Finset.card_univ,Fintype.card_fin]
    apply degree_le_natDegree.trans_lt
    exact_mod_cast (deg y).trans_lt (Nat.lt_succ_self _)
  have e (y : Y) : (K y).coeff i =
      ∑ j : Fin (m+1), (K y).eval (z j) * (Lagrange.basis Finset.univ z j).coeff i := by
    simpa only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul] using
      congrArg (fun P : ℂ[X] => P.coeff i) (eq y)
  simp_rw [e]
  exact continuous_finsetSum _ fun j _ => (ev _).mul continuous_const

/-- Continuity of the monic polynomial of the zeros in an annulus,
counted with multiplicity. The ambient polynomial may lose degree. -/
theorem coefficients {Y:Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (F K:Y→ℂ[X]) {n M:ℕ} {a b c d:ℝ} (ac:a<c) (db:d<b) (dp:0≤d)
    (probes:∀z,Continuous (fun y=>(F y).eval z))
    (cap:∀y,(F y).natDegree≤M) (nz:∀y,F y≠0) (mon:∀y,(K y).Monic)
    (deg:∀y,(K y).natDegree=n) (full:∀y,(K y).roots=shell (F y) a b)
    (narrow:∀y,∀z∈(K y).roots,c≤‖z‖ ∧ ‖z‖≤d) (t:ℕ) :
    Continuous (fun y=>(K y).coeff t) := by
  classical
  let V:Set ℂ:={z|c≤‖z‖ ∧ ‖z‖≤d}
  have vc:IsCompact V:=(isCompact_closedBall (0:ℂ) d).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun z hz=>mem_closedBall_zero_iff.mpr hz.2)
  let _ : CompactSpace V:=isCompact_iff_compactSpace.mp vc
  let poly (v:Fin n→V):ℂ[X]:=∏i,(X-C (v i:ℂ))
  have m (v:Fin n→V):(poly v).Monic:=monic_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)
  have r (v:Fin n→V):(poly v).roots=Finset.univ.val.map (fun i=>(v i:ℂ)):=roots_tuple _
  have cv (w:ℂ):Continuous (fun p:Y × (Fin n→V)=>(poly p.2).eval w):=by
    simp only [poly,eval_prod,eval_sub,eval_X,eval_C]
    exact continuous_finsetProd _ fun i _=>continuous_const.sub
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  let z (i:Fin (M+1)):ℂ:=((d+1+i.val:ℝ):ℂ)
  have inj:Function.Injective z:=by
    intro i j eq
    have e:=congrArg Complex.re eq
    simp only [z,Complex.ofReal_re] at e
    exact Fin.ext (by exact_mod_cast (by linarith : (i.val:ℝ)=j.val))
  have off (v:Fin n→V) (i:Fin (M+1)):(poly v).eval (z i)≠0:=by
    simp only [poly,eval_prod,eval_sub,eval_X,eval_C]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply sub_ne_zero.mpr
    intro eq
    have le:‖z i‖≤d:=eq ▸ (v j).property.2
    simp only [z,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤d+1+i.val)] at le
    linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  let Q (p:Y × (Fin n→V)):=∑i:Fin (M+1), C ((F p.1).eval (z i)/(poly p.2).eval (z i))*Lagrange.basis Finset.univ z i
  let G:Set (Y × (Fin n→V)):={p|F p.1=poly p.2*Q p}
  have closed:IsClosed G:=by
    rw [show G=⋂w:ℂ,{p:Y × (Fin n→V)|(F p.1).eval w=(poly p.2).eval w*(Q p).eval w} by
      ext p;simp only [G,mem_ofPred_eq,mem_iInter];exact ⟨fun h w=>by rw [h,eval_mul],
        fun h=>Polynomial.funext (by simpa only [eval_mul] using h)⟩]
    apply isClosed_iInter
    intro w
    apply isClosed_eq ((probes w).comp continuous_fst)
    apply (cv w).mul
    simp only [Q,eval_finsetSum,eval_mul,eval_C]
    exact continuous_finsetSum _ fun i _=>(((probes (z i)).comp continuous_fst).div (cv (z i))
      (fun p=>off p.2 i)).mul continuous_const
  let _ : CompactSpace G:=isCompact_iff_compactSpace.mp closed.isCompact
  let π (p:G):Y:=p.val.1
  have continuousπ:Continuous π:=continuous_fst.comp continuous_subtype_val
  have onto:Function.Surjective π:=by
    intro x
    obtain ⟨values,vr⟩ := enumerate_roots (deg x)
    let v (i:Fin n):V:=⟨values i,narrow x _ (vr ▸ Multiset.mem_map.mpr ⟨i,Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩)⟩
    have kv:K x=poly v:=by
      have eq:=(IsAlgClosed.splits _).eq_prod_roots_of_monic (mon x)
      rw [←vr] at eq
      simpa only [v,poly,Multiset.map_map,Function.comp_def,Finset.prod_eq_multiset_prod] using eq
    have divides:K x∣F x:=(IsAlgClosed.splits _).dvd_of_roots_le_roots (mon x).ne_zero
      (by rw [full];exact Multiset.filter_le _ _)
    obtain ⟨h,fh⟩:=divides
    have hn:h≠0:=by intro e;exact nz x (by simp [fh,e])
    have dh:h.natDegree≤M:=by
      have deg' :=cap x
      rw [fh,natDegree_mul (mon x).ne_zero hn] at deg'
      omega
    have lt:h.degree<(Finset.univ:Finset (Fin (M+1))).card:=by
      simp only [Finset.card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le dh)
    have qeq:Q (x,v)=h:=by
      dsimp only [Q]
      simp only [fh,kv,eval_mul,mul_div_cancel_left₀ _ (off v _)]
      simpa only [Lagrange.interpolate_apply] using
        (Lagrange.eq_interpolate inj.injOn lt).symm
    exact ⟨⟨(x,v),by change F x=poly v*Q (x,v);rw [qeq,←kv,←fh]⟩,rfl⟩
  have uniqueness (p:G):K (π p)=poly p.val.2:=by
    let h:=poly p.val.2
    have dv:h∣F (π p):=⟨Q p.val,p.property⟩
    have le:h.roots≤(F (π p)).roots:=Polynomial.roots.le_of_dvd (nz _) dv
    have inr (v:ℂ) (hv:v∈h.roots):a<‖v‖ ∧ ‖v‖<b:=by
      rw [show h=poly p.val.2 from rfl,r] at hv
      obtain ⟨i,_,rfl⟩:=Multiset.mem_map.mp hv
      exact ⟨ac.trans_le (p.val.2 i).property.1,(p.val.2 i).property.2.trans_lt db⟩
    have sub:h∣K (π p):=(IsAlgClosed.splits _).dvd_of_roots_le_roots (m _).ne_zero (by
      rw [full,shell,←Multiset.filter_eq_self.mpr inr]
      exact Multiset.filter_le_filter _ le)
    apply eq_of_monic_of_dvd_of_natDegree_le (m _) (mon _) sub
    rw [deg]
    have dh:=(IsAlgClosed.splits h).natDegree_eq_card_roots
    simp only [show h=poly p.val.2 from rfl,r,Multiset.card_map,Finset.card_val,
      Finset.card_univ,Fintype.card_fin] at dh
    exact dh.ge
  have quotient:IsQuotientMap π:=IsQuotientMap.of_surjective_continuous onto continuousπ
  have evals (w:ℂ):Continuous (fun x=>(K x).eval w):=by
    apply quotient.continuous_iff.mpr
    exact ((cv w).comp continuous_subtype_val).congr (fun p=>by
      change (poly p.val.2).eval w=(K (π p)).eval w;rw [uniqueness])
  exact coeff_of_eval (fun y => (deg y).le) evals t

open Wronskian WronskianFusionEndpoint
open Step61.Fixed.Comparison.Fused.AtSign (D U N den num degree_U degree_D degree_N)
open FusionPhysicalAnnulus (shiftP edge idx)
variable {Y : Type} [TopologicalSpace Y] {n : ℕ} {q : Y → ℂ} {A B : Y → ℂ[X]}

private theorem continuous_scalar (L : ℕ) (cq : Continuous q)
    (nq : ∀ t, q t ≠ 0) (sm : ∀ t, ‖q t‖ < 1)
    (ca : ∀ i : ℕ, Continuous fun t => (A t).coeff i) (k : ℕ) :
    Continuous fun t => coefficient L (q t) (A t).coeff k := by
  have inv := cq.inv₀ nq
  have d (i j : ℕ) : Continuous fun t => difference (q t) i j :=
    ((inv.pow _).mul (cq.pow _)).sub ((cq.pow _).mul (inv.pow _))
  have p (i : ℕ) : Continuous fun t => pair (q t) (A t).coeff i :=
    continuous_finsetSum _ fun j _ => ((inv.pow _).mul (cq.pow _)).smul ((ca _).mul (ca _))
  have tar (i : ℕ) : Continuous fun t => target L (q t) (A t).coeff i := by
    unfold target
    split
    · exact continuous_const.sub ((continuous_const (y:=(2:ℂ))).smul (continuous_const.sub (p i)))
    · exact continuous_const.sub ((continuous_const (y:=(2:ℂ))).smul ((p _).sub (p i)))
  have tr (i j : ℕ) : Continuous fun t => term (q t) (A t).coeff i j := by
    unfold term
    split
    · exact ((d _ _).smul (ca _)).add continuous_const
    · exact ((d _ _).smul (ca _)).add ((d _ _).smul (ca _))
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp only [coefficient];exact continuous_const
    | succ k =>
      simp only [coefficient]
      exact ((d _ _).inv₀ fun t => pivot_ne (nq t) (sm t) (Nat.succ_pos k)).smul
        ((tar _).sub (continuous_finsetSum _ fun i _ => (ih _ i.isLt).mul (tr _ _)))

private theorem normalized {L : ℕ} {q : ℂ} {A B : ℂ[X]} (nq : q ≠ 0) (sm : ‖q‖ < 1)
    (org : A.eval 0 = 1) (zero : B.eval 0 = 0) (eq : ClearedWronskian L q A B) (k : ℕ) :
    coefficient L q A.coeff k = B.coeff k :=
  recovered nq sm (by rwa [coeff_zero_eq_eval_zero]) (by rwa [coeff_zero_eq_eval_zero])
    ((scalar_wronskian_iff_rows ..).mp eq) k

theorem continuous_companion (cq : Continuous q) (nq : ∀ t, q t ≠ 0) (sm : ∀ t, ‖q t‖ < 1)
    (ca : ∀ i : ℕ, Continuous fun t => (A t).coeff i)
    (eq : ∀ t, Equations (2*n) (q t) (A t) (B t)) (k : ℕ) :
    Continuous fun t => (B t).coeff k :=
  (continuous_scalar (2*n) cq nq sm ca k).congr fun t =>
    normalized (nq t) (sm t) (eq t).origin (eq t).gauge (eq t).wronskian k

theorem numerator_eq {q : ℂ} {A B S : ℂ[X]} (nq : q ≠ 0) (sm : ‖q‖ < 1)
    (e : Equations (2*n) q A B) (s : ClearedWronskian (2*n) q A S) (r : ℕ) :
    numerator n q A B r = numerator n q A S r := by
  let B' := S - C (S.eval 0) * A
  have wr : ClearedWronskian (2*n) q A B' := by
    intro y
    simp only [B',eval_sub,eval_mul,eval_C]
    linear_combination s y
  have he : B = B' := by
    ext k
    rw [←normalized nq sm e.origin e.gauge e.wronskian]
    exact normalized nq sm e.origin (by simp [B',e.origin]) wr k
  rw [he]
  simp only [numerator,shiftP,B',sub_comp,mul_comp,C_comp]
  ring

theorem degree (r : ℕ) {q : ℂ} {A B : ℂ[X]} (e : Equations (2*n) q A B) :
    (numerator n q A B r).natDegree ≤ (2+((r+1)+1))+(2*n+2*n) := by
  have ha (i : ℤ) : (shiftP q i A).natDegree ≤ 2*n :=
    (FusionPhysicalFrozenFusionDegree.shift q i _).trans e.degree
  have hb (i : ℤ) : (shiftP q i B).natDegree ≤ 2*n :=
    (FusionPhysicalFrozenFusionDegree.shift q i _).trans e.bound
  unfold numerator
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_add_le ..).trans
  apply max_le
  · exact natDegree_mul_le_of_le
      ((natDegree_mul_le_of_le (degree_D _ _) (degree_U _)).trans (by omega))
      ((natDegree_sub_le ..).trans (max_le (natDegree_mul_le_of_le (hb _) (ha _))
        (natDegree_mul_le_of_le (hb _) (ha _))))
  · exact natDegree_mul_le_of_le (degree_N _ _) (natDegree_mul_le_of_le (ha _) (ha _))

theorem probes (r : ℕ) (cq : Continuous q) (nq : ∀ t, q t ≠ 0) (sm : ∀ t, ‖q t‖ < 1)
    (ca : ∀ i : ℕ, Continuous fun t => (A t).coeff i)
    (eq : ∀ t, Equations (2*n) (q t) (A t) (B t)) (z : ℂ) :
    Continuous fun t => (numerator n (q t) (A t) (B t) r).eval z := by
  have power (e : ℤ) : Continuous fun t => (q t)^e :=
    continuous_iff_continuousAt.mpr fun t => cq.continuousAt.zpow₀ _ (Or.inl (nq t))
  have shifted (P : Y → ℂ[X]) (cp : ∀ i, Continuous fun t => (P t).coeff i)
      (bd : ∀ t, (P t).natDegree ≤ 2*n) (e : ℤ) :
      Continuous fun t => (shiftP (q t) e (P t)).eval z := by
    have id (t : Y) : (shiftP (q t) e (P t)).eval z =
        ∑ i ∈ Finset.range (2*n+1), (P t).coeff i * ((q t)^e*z)^i := by
      rw [shiftP,eval_comp,eval_mul,eval_C,eval_X,eval_eq_sum_range' (Nat.lt_succ_of_le (bd _))]
    simp_rw [id]
    exact continuous_finsetSum _ fun i _ => (cp i).mul (((power e).mul continuous_const).pow i)
  have x := shifted A ca (fun t => (eq t).degree)
  have y := shifted B (continuous_companion cq nq sm ca eq) (fun t => (eq t).bound)
  have de (e : ℤ) : Continuous fun t => (den (q t) e).eval z := by
    unfold den
    split_ifs <;> simp only [eval_add,eval_mul,eval_C,eval_X,eval_one] <;>
      first | exact continuous_const | exact continuous_const.add (power _) |
        exact ((power _).mul continuous_const).add continuous_const
  have nu (e : ℤ) : Continuous fun t => (num (q t) (r+1) e).eval z := by
    unfold num
    split_ifs <;> simp only [eval_mul,eval_sub,eval_C,eval_X,eval_one] <;>
      first | exact continuous_const |
        exact continuous_const.mul (continuous_const.mul (continuous_const.sub (power _))) |
        exact continuous_const.mul (continuous_const.mul
          (((power _).mul continuous_const).sub continuous_const))
  simp only [numerator,eval_add,eval_mul,eval_C,eval_sub,D,N,eval_finsetSum,eval_prod]
  exact (continuous_const.mul (cq.pow _)).mul
    ((((continuous_finsetProd _ fun i _ => de _).mul continuous_const).mul
      (((y _).mul (x _)).sub ((y _).mul (x _)))).add
        ((continuous_finsetSum _ fun i _ =>
          (nu _).mul (continuous_finsetProd _ fun _ _ => de _)).mul ((x _).mul (x _))))

section
/-! FusionPhysicalAnnulus.rational_inversion and ReciprocalRootMultiplicity.
The polynomial may vanish at zero. Multiplication by an auxiliary power of X
before reversing leaves every nonzero root multiplicity unchanged. -/
open FusionWidePhysical (V W)
open FusionPhysicalAnnulus (bare rat)
open Finset

theorem reflected_W {L:ℕ} {q y:ℂ} (nq:q≠0) (ny:y≠0) (A:ℂ[X])
    (recip:∀ z:ℂ,z≠0 → A.eval z=z^L*A.eval z⁻¹) (j:ℕ) :
    W L q A j y= -W L q A j y⁻¹ := by
  unfold FusionWidePhysical.W
  rw [←sum_range_reflect _ (j+1),←sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have it:=mem_range.mp hi
  rw [show 2*(((j+1-1-i:ℕ):ℤ))-(j:ℤ)= -(2*(i:ℤ)-j) by omega,
    FusionWidePhysical.flip L nq ny A recip]

private theorem ev_ordinary {q:ℂ} (nq:q≠0) (A:ℂ[X]) (nz:A≠0) (j:ℕ) :
    ∀ᶠ y:ℂ in cofinite, FusionPhysicalAnnulus.Ordinary q A j y := by
  have shift (e:ℤ) : Function.Injective (fun y:ℂ=>q^e*y) := fun _ _ h=>mul_left_cancel₀ (zpow_ne_zero _ nq) h
  have barefree (i:ℕ) : ∀ᶠ y:ℂ in cofinite,q^(idx j i)*y+1≠0 := by
    filter_upwards [(shift (idx j i)).tendsto_cofinite (eventually_cofinite_ne (-1:ℂ))] with y hy
    intro zero
    apply hy
    linear_combination zero
  have afree (i:ℕ) : ∀ᶠ y:ℂ in cofinite,A.eval (q^(idx j i-1)*y)≠0 :=
    (shift _).tendsto_cofinite (finite_setOfPred_isRoot nz).compl_mem_cofinite
  exact ((range (j+1)).eventually_all.mpr (fun i _ => barefree i)).and
    ((range (j+2)).eventually_all.mpr (fun i _ => afree i))

private def delta (j : ℕ) :=
  ∑ i ∈ range (j+1), if idx j i = 0 then 0 else (1:ℕ)

private theorem den_flip (j : ℕ) (q : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (D q j).eval z = z^(delta j) * (D q j).eval z⁻¹ := by
  simp only [D,eval_prod,delta]
  rw [←Finset.prod_pow_eq_pow_sum]
  conv_lhs => rw [← prod_range_reflect _ (j+1)]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have it := mem_range.mp hi
  rw [show idx j (j+1-1-i) = -idx j i by unfold idx;omega]
  generalize idx j i = e
  rcases lt_trichotomy e 0 with a|a|a
  · simp [den,a,a.ne,not_lt.mpr a.le]
    field_simp
    ring
  · simp [den,a]
  · simp [den,a,a.ne',not_lt.mpr a.le]
    field_simp
    ring

private theorem cancellation (a b c d x y s v : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    v * (x*y*(c*b-d*a) + x*(y*s)*(a*b)) =
      v * (x*y*(a*b)*(c/a-d/b+s)) := by
  field_simp

private theorem core_eval {q z : ℂ} {A B : ℂ[X]} (nq : q ≠ 0)
    (eq : Equations (2*n) q A B) (r : ℕ) (ho : FusionPhysicalAnnulus.Ordinary q A (r+1) z) :
    let j := r+1
    (numerator n q A B r).eval z =
      (-2:ℂ)⁻¹ * q^((j+1)*(2*n)) *
        ((D q j).eval z * (U j).eval z *
          (A.eval (q^(-(edge j))*z) * A.eval (q^(edge j)*z)) * W (2*n) q A j z) := by
  let j := r+1
  have l := ho.2 0 (mem_range.mpr (by omega))
  have u := ho.2 (j+1) (mem_range.mpr (by omega))
  rw [show idx (r+1) 0 - 1 = -(edge (r+1)) by unfold idx edge;push_cast;ring] at l
  rw [show idx (r+1) (j+1) - 1 = edge (r+1) by unfold j idx edge;push_cast;ring] at u
  dsimp only
  rw [FusionPhysicalAnnulus.telescope nq eq.wronskian _ _ ho]
  simp only [numerator,rat,eval_mul,eval_add,eval_sub,eval_C,
    Step61.Fixed.Comparison.Fused.AtSign.N_eval nq ho.1,shiftP,eval_comp,eval_X]
  exact cancellation _ _ _ _ _ _ _ _ l u

/-- At zero every summand of W is −2. The normalization of D used
here retains a nonzero (possibly very small) constant coefficient. -/
theorem numerator_zero_ne {q : ℂ} {A B : ℂ[X]} (nq : q ≠ 0)
    (eq : Equations (2*n) q A B) (r : ℕ) :
    (numerator n q A B r).eval 0 ≠ 0 := by
  have ok : FusionPhysicalAnnulus.Ordinary q A (r+1) 0 := by
    simp [FusionPhysicalAnnulus.Ordinary,eq.origin]
  have hd : (D q (r+1)).eval 0 ≠ 0 := by
    rw [D,eval_prod]
    exact prod_ne_zero_iff.mpr fun i hi =>
      Step61.Fixed.Comparison.Fused.AtSign.den_ne nq (ok.1 i hi)
  have hu : (U (r+1)).eval 0 = 1 := by unfold U;split <;> simp
  have hw : W (2*n) q A (r+1) 0 ≠ 0 := by
    simp [W,V,eq.origin,pow_succ,pow_mul]
    exact_mod_cast (by omega : r + 1 + 1 ≠ 0)
  rw [core_eval nq eq r ok]
  simp only [mul_zero,eq.origin,hu,mul_one]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nq)) (mul_ne_zero hd hw)

theorem numerator_ne {q : ℂ} {A B : ℂ[X]} (nq : q ≠ 0)
    (eq : Equations (2*n) q A B) (r : ℕ) : numerator n q A B r ≠ 0 := by
  intro h
  exact numerator_zero_ne nq eq r (by rw [h,eval_zero])

private theorem anti {q : ℂ} {A B : ℂ[X]} (nq : q ≠ 0)
    (eq : Equations (2*n) q A B) (r : ℕ) :
    let P := numerator n q A B r
    ∃ d : ℕ, ∀ᶠ z : ℂ in cofinite, P.eval z = -(z^d) * P.eval z⁻¹ := by
  let j := r+1
  let m := if Even j then 1 else (0:ℕ)
  have ok := ev_ordinary nq A eq.monic.ne_zero j
  refine ⟨delta j + m + (2*n+2*n),?_⟩
  filter_upwards [ok,(@inv_injective ℂ _).tendsto_cofinite ok,eventually_cofinite_ne 0] with z h h' nz
  have u : (U j).eval z = z^m * (U j).eval z⁻¹ := by
    by_cases ev : Even j
    · simp [m,U,ev];field_simp;ring
    · simp [m,U,ev]
  have e : A.eval (q^(-(edge j))*z) * A.eval (q^(edge j)*z) =
      z^(2*n+2*n) * (A.eval (q^(-(edge j))*z⁻¹) * A.eval (q^(edge j)*z⁻¹)) := by
    rw [eq.reciprocal _ (mul_ne_zero (zpow_ne_zero (-(edge j)) nq) nz),
      eq.reciprocal _ (mul_ne_zero (zpow_ne_zero (edge j) nq) nz)]
    simp only [mul_inv,zpow_neg,inv_inv,pow_add,mul_pow,inv_pow]
    field_simp [zpow_ne_zero (edge j) nq]
  rw [core_eval nq eq r h,core_eval nq eq r h']
  dsimp only [j] at e u ⊢
  rw [den_flip _ _ nz,u,e,reflected_W nq nz _ eq.reciprocal,pow_add _ (delta (r+1)+m),
    pow_add _ (delta (r+1)) m]
  ring

private theorem inverse_dvd {P : ℂ[X]} {d m : ℕ} {t : ℂ} (nt : t ≠ 0)
    (anti : ∀ᶠ z : ℂ in cofinite, P.eval z = -(z^d) * P.eval z⁻¹)
    (h : (X-C t)^m ∣ P) : (X-C t⁻¹)^m ∣ P := by
  obtain ⟨S,hs⟩ := h
  have e : X^(m+S.natDegree) * P =
      (X-C t⁻¹)^m * (-X^d * C ((-t)^m) * S.reverse) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_iff_frequently_cofinite.mpr
    apply Filter.Eventually.frequently
    filter_upwards [anti,eventually_cofinite_ne 0] with z hz nz
    simp only [eval_mul,eval_pow,eval_X,eval_sub,eval_C,eval_neg,Pencil.rev_eval S nz,hz]
    rw [hs,eval_mul,eval_pow,eval_sub,eval_X,eval_C,pow_add]
    have a : z*(z⁻¹-t) = -t*(z-t⁻¹) := by field_simp;ring
    have p := congrArg (·^m) a
    rw [mul_pow,mul_pow] at p
    linear_combination -(z^S.natDegree*z^d*S.eval z⁻¹) * p
  have cp : IsCoprime (X-C t⁻¹) (X : ℂ[X]) := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    by_cases h : z = 0
    · subst z;exact Or.inl (by simp [nt])
    · exact Or.inr (by simpa using h)
  exact cp.pow_left.pow_right.dvd_of_dvd_mul_left ⟨_,e⟩

private theorem inverse_shell {P : ℂ[X]} {d : ℕ} (nz : P ≠ 0)
    (anti : ∀ᶠ z : ℂ in cofinite, P.eval z = -(z^d) * P.eval z⁻¹) :
    (block P).roots.map Inv.inv = (block P).roots := by
  apply Multiset.eq_of_le_of_card_le _ (by simp)
  apply Multiset.le_iff_count.mpr
  intro z
  obtain ⟨t,rfl⟩ := inv_surjective z
  rw [Multiset.count_map_eq_count' Inv.inv _ inv_injective,block_roots,shell]
  by_cases ins : (1:ℝ)/256 < ‖t‖ ∧ ‖t‖ < 256
  · have pos : 0 < ‖t‖ := lt_trans (by norm_num) ins.1
    have inn : (1:ℝ)/256 < ‖t⁻¹‖ ∧ ‖t⁻¹‖ < 256 := by
      rw [norm_inv,one_div]
      exact ⟨(inv_lt_inv₀ (by norm_num) pos).mpr ins.2,
        (inv_lt_comm₀ pos (by norm_num)).mpr (by simpa only [one_div] using ins.1)⟩
    rw [Multiset.count_filter,Multiset.count_filter,ite_eq_left ins,ite_eq_left inn,
      count_roots,count_roots,le_rootMultiplicity_iff nz]
    exact inverse_dvd (norm_pos_iff.mp pos) anti (pow_rootMultiplicity_dvd _ _)
  · rw [Multiset.count_filter,ite_eq_right ins];exact Nat.zero_le _

private theorem reciprocal {q : ℂ} {A B : ℂ[X]} (nq : q ≠ 0)
    (eq : Equations (2*n) q A B) (r : ℕ) (nz : numerator n q A B r ≠ 0) :
    let K := block (numerator n q A B r)
    let H := K /ₘ (X-C 1)
    K = (X-C 1)*H ∧ H.roots.map Inv.inv = H.roots := by
  let P := numerator n q A B r
  let K := block P
  let H := K /ₘ (X-C 1)
  obtain ⟨d,h⟩ := anti nq eq r
  have e : X^P.natDegree * P = -X^d * P.reverse := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_iff_frequently_cofinite.mpr
    apply Filter.Eventually.frequently
    filter_upwards [h,eventually_cofinite_ne 0] with z hz nt
    change P.eval z = -(z^d)*P.eval z⁻¹ at hz
    simp only [eval_mul,eval_pow,eval_X,eval_neg,Pencil.rev_eval P nt,hz]
    ring
  have ev := congrArg (eval (1:ℂ)) e
  simp only [eval_mul,eval_pow,eval_X,eval_neg,one_pow,Pencil.rev_eval P one_ne_zero,inv_one] at ev
  have hp : P.eval 1 = 0 := by linear_combination ev / 2
  have rt : K.IsRoot 1 := by
    rw [←mem_roots (block_monic P).ne_zero,block_roots,shell,Multiset.mem_filter]
    exact ⟨(mem_roots nz).mpr hp,by norm_num⟩
  have fact : (X-C 1)*H = K := mul_divByMonic_eq_iff_isRoot.mpr rt
  refine ⟨fact.symm,?_⟩
  have inv := inverse_shell nz h
  have split : (block P).roots = {1} + H.roots := by
    rw [show block P = (X-C 1)*H from fact.symm,roots_mul (fact.trans_ne (block_monic _).ne_zero),
      roots_X_sub_C]
  rw [split,Multiset.map_add,Multiset.map_singleton,inv_one] at inv
  exact add_left_cancel inv

end

open Complex FusionPhysicalFrozenShift
open FusionPhysicalFrozenGrid (rowSize)

theorem continuous_ordinary {K H : Y → ℂ[X]}
    (factor : ∀ t, K t = (X-C 1)*H t)
    (cc : ∀ i : ℕ, Continuous fun t => (K t).coeff i) (i : ℕ) :
    Continuous fun t => (H t).coeff i := by
  suffices ∀ j, Continuous fun t => (H t).coeff j by exact this i
  intro j
  induction j with
  | zero =>
    exact (cc 0).neg.congr (fun t => by simp [factor t,coeff_zero_eq_eval_zero])
  | succ j ih =>
    apply (ih.sub (cc (j+1))).congr
    intro t
    simp [factor t,sub_mul,coeff_X_mul]

/-- A compact preconnected family from the actual scalar equations.
The radial estimate will supply the last field. -/
structure Path (n : ℕ) (f : Fin (2*n) → ℤ) (Y : Type) [TopologicalSpace Y] where
  η : Y → ℂ
  A : Y → ℂ[X]
  B : Y → ℂ[X]
  ce : Continuous η
  ca : ∀ i, Continuous fun t => (A t).coeff i
  small : ∀ t, ‖exp (-η t)‖ ≤ 1/4294967296
  eq : ∀ t, Equations (2*n) (exp (-η t)) (A t) (B t)
  shell : ∀ t, Seed (exp (-η t)) (A t) f

variable {f : Fin (2*n) → ℤ}

def Path.row (s : Path n f Y) (r : ℕ) (t : Y) :=
  numerator n (exp (-s.η t)) (s.A t) (s.B t) r
def Path.K (s : Path n f Y) (r : ℕ) (t : Y) := block (s.row r t)
def Path.H (s : Path n f Y) (r : ℕ) (t : Y) := s.K r t /ₘ (X-C 1)
def Path.E (s : Path n f Y) (r : ℕ) (t : Y) := sample (exp (-s.η t)) (s.A t) r
def Path.At (s : Path n f Y) (a : ℝ) (x : Y) : Prop :=
  s.η x = a ∧ ∀ z : ℝ, (((s.A x).eval (z:ℂ)).re:ℂ) = (s.A x).eval (z:ℂ)

theorem path {a : ℝ} {A B A' B' : ℂ[X]} (h : PairAt n f a A B A' B')
    (strict : RadialEstimate n) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
        (_ : PreconnectedSpace Y) (s : Path n f Y) (x y : Y),
      s.At a x ∧ s.At a y ∧ ∀ r, s.row r x = numerator n (exp (-(a:ℂ))) A B r ∧
        s.row r y = numerator n (exp (-(a:ℂ))) A' B' r ∧
        s.E r x = sample (exp (-(a:ℂ))) A r ∧ s.E r y = sample (exp (-(a:ℂ))) A' r := by
  obtain ⟨Y,_,_,_,_,e,M,N,x,y,ce,ca,tiny,eqs,ex,ey,ax,ay⟩ := h.across
  have cl := strict.clopen f (fun t => exp (-e t)) M N eqs
    (continuous_exp.comp ce.neg) (fun _ => exp_ne_zero _) tiny ca
  have full := cl.eq_univ ⟨x,by simpa only [mem_ofPred_eq,ex,ax] using h.seed⟩
  let s : Path n f Y := ⟨e,M,N,ce,ca,tiny,eqs,fun t => full.ge (mem_univ t)⟩
  refine ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,s,x,y,
    ⟨ex,by simpa only [s,ax] using h.left_real⟩,⟨ey,by simpa only [s,ay] using h.right_real⟩,?_⟩
  intro r
  have u := eqs x
  have v := eqs y
  rw [ex,ax] at u
  rw [ey,ay] at v
  have lt : ‖exp (-(a:ℂ))‖ < 1 := h.tiny.trans_lt (by norm_num)
  simp only [Path.row,Path.E,s,ex,ey,ax,ay]
  exact ⟨numerator_eq (exp_ne_zero _) lt u h.left r,numerator_eq (exp_ne_zero _) lt v h.right r,
    trivial,trivial⟩

/-- The fixed compact annulus from the comparison of two circles lies
strictly inside the open annulus. This gives continuity of all coefficients. -/
theorem family [T2Space Y] [CompactSpace Y]
    (s : Path n f Y) (r : ℕ) (hr : 0 < height f (r+1)) :
    (∀ t, (s.K r t).natDegree = countHoles f r) ∧
    (∀ t, ∀ z ∈ (s.K r t).roots, 1/128 ≤ ‖z‖ ∧ ‖z‖ ≤ 128) ∧
    (∀ i, Continuous fun t => (s.K r t).coeff i) := by
  have w (t) := degree_and_location f r hr (s.eq t) (exp_ne_zero _) (s.small t) (s.shell t)
  have bd (t) (z : ℂ) (hz : z ∈ (s.K r t).roots) : 1/128 ≤ ‖z‖ ∧ ‖z‖ ≤ 128 :=
    ⟨((w t).2 z hz).1.le,((w t).2 z hz).2.le⟩
  refine ⟨fun t => (w t).1,bd,?_⟩
  exact coefficients (s.row r) (s.K r) (by norm_num : (1:ℝ)/256 < 1/128)
    (by norm_num : (128:ℝ) < 256) (by norm_num)
    (probes r (continuous_exp.comp s.ce.neg) (fun _ => exp_ne_zero _)
      (fun t => (s.small t).trans_lt (by norm_num)) s.ca s.eq)
    (fun t => degree r (s.eq t)) (fun t => numerator_ne (exp_ne_zero _) (s.eq t) r)
    (fun t => block_monic _)
    (fun t => (w t).1) (fun t => block_roots _) bd

open scoped ComplexConjugate

private theorem eval_star (P : ℂ[X]) (z : ℂ) :
    (P.map (starRingEnd ℂ)).eval (conj z) = conj (P.eval z) := by
  rw [eval_map,eval₂_at_apply]

private theorem conj_two : conj (2:ℂ)=2 := by
  rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]

private theorem companion_real {q : ℂ} {A B : ℂ[X]} (e : Equations (2*n) q A B)
    (nq : q ≠ 0) (sm : ‖q‖ < 1) (qr : conj q = q) (ar : A.map (starRingEnd ℂ) = A) :
    B.map (starRingEnd ℂ) = B := by
  have z : (B.map (starRingEnd ℂ)).eval 0 = 0 := by
    rw [←coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero,e.gauge,map_zero]
  have wr : ClearedWronskian (2*n) q A (B.map (starRingEnd ℂ)) := by
    intro y
    have h := congrArg conj (e.wronskian (conj y))
    simp only [map_mul,map_sub,map_add,map_pow] at h
    simp only [←eval_star,ar,map_mul,map_inv₀,qr,conj_conj] at h
    simpa [conj_two] using h
  ext i
  exact (normalized nq sm e.origin z wr i).symm.trans
    (normalized nq sm e.origin e.gauge e.wronskian i)

private theorem row_real {q : ℂ} {A B : ℂ[X]} (a : A.map (starRingEnd ℂ) = A)
    (b : B.map (starRingEnd ℂ) = B) (qr : conj q = q) (n r : ℕ) :
    (numerator n q A B r).map (starRingEnd ℂ) = numerator n q A B r := by
  have u : (U (r+1)).map (starRingEnd ℂ) = U (r+1) := by unfold U;split <;> simp
  have bd (e : ℤ) : (den q e).map (starRingEnd ℂ) = den q e := by
    unfold den;split_ifs <;> simp [qr]
  have bn (e : ℤ) : (num q (r+1) e).map (starRingEnd ℂ) = num q (r+1) e := by
    unfold num;split_ifs <;> simp [qr,u]
  simp [conj_two,numerator,shiftP,map_comp,a,b,qr,u,N,D,Polynomial.map_sum,Polynomial.map_prod,bd,bn]

private theorem block_real {P : ℂ[X]} (real : P.map (starRingEnd ℂ) = P) :
    (block P).map (starRingEnd ℂ) = block P := by
  have same : P.roots.map conj = P.roots := by
    rw [←(IsAlgClosed.splits P).roots_map (starRingEnd ℂ),real]
  have h : ((block P).map (starRingEnd ℂ)).roots = (block P).roots := by
    rw [(IsAlgClosed.splits _).roots_map,block_roots]
    have e := congrArg (fun m : Multiset ℂ =>
      m.filter (fun z => (1:ℝ)/256 < ‖z‖ ∧ ‖z‖ < 256)) same
    simpa [shell,Multiset.filter_map,Function.comp_def] using e
  exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((block_monic P).map _)).trans
    (by rw [h];exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic (block_monic P)).symm)

theorem Path.At.real {s : Path n f Y} {a : ℝ} {x : Y} (h : s.At a x) (r : ℕ) :
    (s.H r x).map (starRingEnd ℂ) = s.H r x := by
  have ar : (s.A x).map (starRingEnd ℂ) = s.A x := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨z,rfl⟩
    have v := eval_star (s.A x) z
    rw [conj_ofReal,conj_eq_iff_re.mpr (h.2 z)] at v
    exact v
  have qr : conj (exp (-s.η x)) = exp (-s.η x) := by simp [h.1,←exp_conj]
  have br := companion_real (s.eq x) (exp_ne_zero _) ((s.small x).trans_lt (by norm_num)) qr ar
  have he : (s.row r x).map (starRingEnd ℂ) = s.row r x := row_real ar br qr _ _
  rw [Path.H,Path.K,map_divByMonic _ (monic_X_sub_C _),block_real he]
  simp

/-- Quantitative inputs still required for Step 11. For the angular
estimate only the local assignment of each root to a closed cell is
required. The multiplicities are compared by Moving.pair. For the
even rows, F denotes the quotient used in EvenFamily. -/
structure Estimates (n : ℕ) : Prop where
  angular : ∀ (f : Fin (2*n) → ℤ) (r : ℕ), 0 < height f (r+1) →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
      (s : Path n f Y) (a : ℝ) (x y : Y), s.At a x → s.At a y → 0 < a →
      ‖exp (-(a:ℂ))‖ ≤ 1/2^200 → ‖exp (-(a:ℂ))‖ < δ →
    ∃ (I : Type) (_ : Finite I) (C : I → Y → ℂ → Prop) (u : I → ℂ),
      (∀ i, IsClosed {p : {p : Y × ℂ | (s.K r p.1).IsRoot p.2} | C i p.val.1 p.val.2}) ∧
      (∀ t z, (s.K r t).IsRoot z → ∃! i, C i t z) ∧
      (∀ i z, (s.K r x).IsRoot z → C i x z → ‖z-u i‖ ≤ ε/2) ∧
      (∀ i z, (s.K r y).IsRoot z → C i y z → ‖z-u i‖ ≤ ε/2)
  endpoint : ∀ (f : Fin (2*n) → ℤ) (r : ℕ), Even (r+1) → 0 < height f (r+1) →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
      (s : Path n f Y) (a : ℝ) (x y : Y), s.At a x → s.At a y → 0 < a →
      ‖exp (-(a:ℂ))‖ ≤ 1/2^200 → ‖exp (-(a:ℂ))‖ < δ →
      Clear (cells f r) (s.row r x) → s.E r y ≠ 0 →
    ∃ F : Y → ℂ, Continuous F ∧ (∀ t, ∀ z ∈ (s.H r t).roots, z.im ≠ 0) ∧
      (∀ t, ((F t)^2 / ((-exp (-s.η t))^(rowSize f ((r:ℤ)+1)) *
        (s.H r t).eval (-1))).re ≠ 0) ∧
      (∃ c : ℝ, 0 < c ∧ F x = ((c*s.E r x:ℝ):ℂ)) ∧
      (∃ d : ℝ, 0 < d ∧ F y = ((d*s.E r y:ℝ):ℂ))

theorem Estimates.continuation (e : Estimates n) : Continuation n := by
  refine ⟨strict n,?_,?_⟩
  · intro f r hr ε he
    obtain ⟨δ,hd,hδ⟩ := e.angular f r hr ε he
    refine ⟨δ,hd,?_⟩
    intro a A B A' B' h sm
    obtain ⟨Y,_,_,_,_,s,x,y,hx,hy,all⟩ := path h (strict n)
    obtain ⟨I,_,C,u,closed,unique,cx,cy⟩ := hδ s a x y hx hy h.positive h.tiny sm
    obtain ⟨dx,dy,_⟩ := all r
    obtain ⟨deg,bound,cc⟩ := family s r hr
    rw [←dx,←dy]
    exact ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,s.K r,I,inferInstance,
      C,u,x,y,fun t => block_monic _,deg,cc,closed,unique,block_dvd _,block_dvd _,
      fun _ h => bound x _ ((mem_roots (block_monic _).ne_zero).mpr h),cx,cy⟩
  · intro f r ev hr
    obtain ⟨δ,hd,hδ⟩ := e.endpoint f r ev hr
    refine ⟨δ,hd,?_⟩
    intro a A B A' B' h sm clear ny
    obtain ⟨Y,_,_,_,_,s,x,y,hx,hy,all⟩ := path h (strict n)
    obtain ⟨dx,dy,ex,ey⟩ := all r
    rw [←dx] at clear
    rw [←ey] at ny
    obtain ⟨F,cf,nr,g,c,d⟩ := hδ s a x y hx hy h.positive h.tiny sm clear ny
    obtain ⟨deg,_,cc⟩ := family s r hr
    have w (t) := reciprocal (exp_ne_zero _) (s.eq t) r
      (numerator_ne (exp_ne_zero _) (s.eq t) r)
    have fac (t) : s.K r t = (X-C 1)*s.H r t := (w t).1
    have mon (t) : (s.H r t).Monic := (monic_X_sub_C (1:ℂ)).of_mul_monic_left
      (by rw [←fac];exact block_monic _)
    have dh (t) : (s.H r t).natDegree = 2*height f (r+1) := by
      have z := deg t
      rw [fac,natDegree_mul (X_sub_C_ne_zero _) (mon t).ne_zero,natDegree_X_sub_C,
        countHoles,ite_eq_left ev] at z
      omega
    have dv (t) : (X-C 1)*s.H r t ∣ s.row r t := by rw [←fac];exact block_dvd _
    rw [←dx,←dy,←ex,←ey]
    exact ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,s.H r,s.η,F,x,y,s.ce,
      cf,hx.1,hy.1,mon,dh,continuous_ordinary fac cc,fun t => (w t).2,nr,g,
      hx.real _,hy.real _,dv x,dv y,c,d⟩

theorem radiusBound_of_estimates (h : ∀ n : ℕ, 2 ≤ n → Estimates n) :
    RadiusBound :=
  radiusBound_of_continuation fun n hn => (h n hn).continuation

end XXZ.Arithmetic.Exterior.Window
