import XXZ.PhaseFourDetCritical

/-! Step 60, norm (1). Use q=exp(-η) first. Only the positive
ray is needed for these polynomial identities. Every denominator
in this section is checked there before passing to meromorphic
continuation. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Ray
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}

def frac (f : ℂ → ℂ) : Prop :=
  ∃ A B : ℂ[X], ∀ t : ℝ, 0 < t →
    B.eval (exp (-(t:ℂ))) ≠ 0 ∧ f t = A.eval (exp (-(t:ℂ))) / B.eval (exp (-(t:ℂ)))

namespace frac
variable {f g : ℂ → ℂ}
theorem const (a : ℂ) : frac (fun _ => a) := ⟨C a,1,fun _ _ => by simp⟩

theorem eval (A : ℂ[X]) : frac (fun z => A.eval (exp (-z))) :=
  ⟨A,1,fun _ _ => by simp⟩

theorem q : frac (fun z => exp (-z)) := by simpa using eval X

theorem add (h : frac f) (k : frac g) : frac (fun z => f z+g z) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,k⟩ := k
  refine ⟨a*d+b*c,b*d,fun t ht => ?_⟩
  obtain ⟨hb,hf⟩ := h t ht
  obtain ⟨hd,hg⟩ := k t ht
  simp only [eval_mul,eval_add,hf,hg]
  exact ⟨mul_ne_zero hb hd,by field_simp⟩

theorem mul (h : frac f) (k : frac g) : frac (fun z => f z*g z) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,k⟩ := k
  refine ⟨a*c,b*d,fun t ht => ?_⟩
  obtain ⟨hb,hf⟩ := h t ht
  obtain ⟨hd,hg⟩ := k t ht
  simp only [eval_mul,hf,hg]
  exact ⟨mul_ne_zero hb hd,div_mul_div_comm ..⟩

theorem sub (h : frac f) (k : frac g) : frac (fun z => f z-g z) := by
  simpa [sub_eq_add_neg] using h.add ((const (-1)).mul k)

theorem inv (h : frac f) (k : ∀ t : ℝ, 0 < t → f t ≠ 0) :
    frac (fun z => (f z)⁻¹) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨b,a,fun t ht => ?_⟩
  dsimp only
  rw [(h t ht).2,inv_div]
  have hh := k t ht
  rw [(h t ht).2] at hh
  exact ⟨fun ha => hh (by rw [ha,zero_div]),rfl⟩

theorem sum {ι : Type} (s : Finset ι) {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, frac (F i)) : frac (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem prod {ι : Type} (s : Finset ι) {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, frac (F i)) : frac (fun z => ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem det {ι : Type} [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ}
    (h : ∀ i j, frac (fun z => A z i j)) : frac (fun z => (A z).det) := by
  simp only [Matrix.det_apply']
  exact sum _ fun σ _ => (const _).mul (prod _ fun j _ => h _ _)

theorem exp_nat (k : ℕ) : frac (fun z => exp (-(k:ℂ)*z)) := by
  simpa only [eval_pow,eval_X,neg_mul,←exp_nat_mul,mul_neg] using eval (X^k)

theorem exp_pos_nat (k : ℕ) : frac (fun z => exp ((k:ℂ)*z)) := by
  simpa only [neg_mul,exp_neg,inv_inv] using (exp_nat k).inv (fun _ _ => exp_ne_zero _)

theorem ch : frac Complex.cosh := by
  change frac (fun z => cosh z)
  simpa only [Nat.cast_one,one_mul,←div_eq_mul_inv,cosh] using
    ((exp_pos_nat 1).add q).mul (const (2⁻¹))

theorem sh (k : ℕ) : frac (fun z => sinh ((k:ℂ)*z)) := by
  simpa only [neg_mul,←div_eq_mul_inv,sinh] using
    ((exp_pos_nat k).sub (exp_nat k)).mul (const (2⁻¹))

end frac
end XXZ.Step65.Ray
end

/-! Rational matrix representatives of scalar functions on the
physical joint eigenlines, following the calculations in Det.EvalAt. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Ray
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}

def represented (f : Line n → ℂ) : Prop :=
  ∃ M : ℂ → FcMat n, RealAction f M ∧ ∀ i j, frac (fun z => M z i j)

namespace represented
variable {f g : Line n → ℂ}
theorem scalar {a : ℂ → ℂ} (h : Meromorphic a) (k : frac a) :
    represented (n:=n) (fun p => a p.η) := by
  refine ⟨fun z => a z • 1,⟨fun i j => h.mul (Meromorphic.const _),?_⟩,?_⟩
  · intro p;rw [smul_mulVec,one_mulVec]
  exact fun i j => k.mul (frac.const _)

theorem const (a : ℂ) : represented (n:=n) (fun _ => a) := scalar (Meromorphic.const _) (frac.const _)

theorem add (h : represented f) (k : represented g) :
    represented (fun p => f p + g p) := by
  obtain ⟨M,hm,ha⟩ := h
  obtain ⟨N,hn,hb⟩ := k
  refine ⟨fun z => M z+N z,⟨fun i j => (hm.1 i j).add (hn.1 i j),?_⟩,
    fun i j => (ha i j).add (hb i j)⟩
  intro p;rw [add_mulVec,hm.2,hn.2,add_smul]

theorem sub (h : represented f) (k : represented g) :
    represented (fun p => f p - g p) := by
  obtain ⟨M,hm,ha⟩ := h
  obtain ⟨N,hn,hb⟩ := k
  refine ⟨fun z => M z-N z,⟨fun i j => (hm.1 i j).sub (hn.1 i j),?_⟩,
    fun i j => (ha i j).sub (hb i j)⟩
  intro p;rw [sub_mulVec,hm.2,hn.2,sub_smul]

theorem mul (h : represented f) (k : represented g) :
    represented (fun p => f p * g p) := by
  obtain ⟨M,hm,ha⟩ := h
  obtain ⟨N,hn,hb⟩ := k
  refine ⟨fun z => M z*N z,⟨?_,?_⟩,fun i j => ?_⟩
  · intro i j x
    simp only [Matrix.mul_apply]
    exact MeromorphicAt.fun_sum (fun k _ => ((hm.1 i k).mul (hn.1 k j)) x)
  · intro p;rw [←mulVec_mulVec,hn.2,mulVec_smul,hm.2,smul_smul,mul_comm]
  simp only [Matrix.mul_apply]
  exact frac.sum _ fun k _ => (ha i k).mul (hb k j)

theorem sum {ι : Type} (s : Finset ι) {F : ι → Line n → ℂ}
    (h : ∀ i ∈ s, represented (F i)) : represented (fun p => ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (n:=n) 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem prod {ι : Type} (s : Finset ι) {F : ι → Line n → ℂ}
    (h : ∀ i ∈ s, represented (F i)) : represented (fun p => ∏ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (n:=n) 1
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem det {ι : Type} [Fintype ι] [DecidableEq ι] {M : Line n → Matrix ι ι ℂ}
    (h : ∀ i j, represented (fun p => M p i j)) :
    represented (fun p => (M p).det) := by
  simp only [Matrix.det_apply']
  exact sum _ fun σ _ => (const _).mul (prod _ fun i _ => h (σ i) i)

end represented
end XXZ.Step65.Ray
end

/-! Step 60 norm (1), the entries of the Wronskian equation
viewed as functions of the joint eigenlines. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Ray
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}

namespace represented

theorem coeff {P : Line n → ℂ[X]} {N : ℕ}
    (hp : ∀ p, (P p).natDegree ≤ N)
    (he : ∀ x : ℂ, represented (fun p => (P p).eval x)) (i : ℕ) :
    represented (fun p => (P p).coeff i) := by
  let y (j : Fin (N+1)) := (j.val:ℂ)
  have hy : Function.Injective y := fun j k e =>
    Fin.ext (by exact_mod_cast (show (j.val:ℂ) = k.val from e))
  have h (B : ℂ[X]) (hb : B.natDegree ≤ N) :
      B.coeff i = ∑ j, B.eval (y j) * (Lagrange.basis univ y j).coeff i := by
    have e : B = Lagrange.interpolate univ y (fun j => B.eval (y j)) := by
      apply Lagrange.eq_interpolate hy.injOn
      refine degree_le_natDegree.trans_lt ?_
      rw [card_univ,Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le hb
    conv_lhs => rw [e]
    simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul]
  simp only [fun p => h (P p) (hp p)]
  exact sum _ (fun i _ => (he (y i)).mul (const _))

theorem args (n : ℕ) (x : ℂ) :
    represented (n:=n) (fun p => (argSum (cosh p.η)).eval x) ∧
    represented (n:=n) (fun p => (argProd (cosh p.η)).eval x) := by
  have hc : represented (n:=n) (fun p => cosh p.η) :=
    scalar (fun _ => analyticAt_cosh.meromorphicAt) frac.ch
  have hv := (const x).sub ((hc.sub (const 1)).mul (const (2⁻¹)))
  simp only [argSum,argProd,eval_add,eval_mul,eval_C,eval_X,eval_sub,
    div_eq_mul_inv,sq]
  exact ⟨(((const _).mul hc).mul (const x)).add (hc.sub (const 1)),hv.mul hv⟩

theorem eval_reduce {N : ℕ} {b : Line n → Fin N → ℂ}
    (h : ∀ j, represented (fun p => b p j)) (u x : ℂ) :
    represented (fun p => (reduce (cosh p.η) N u (b p)).1.eval x) ∧
    represented (fun p => (reduce (cosh p.η) N u (b p)).2.eval x) := by
  induction N with
  | zero => simp only [reduce,eval_zero,eval_C]; exact ⟨const _,const _⟩
  | succ N ih =>
    obtain ⟨hh,hb⟩ := ih (b:=fun p j => b p j.succ) (fun j => h j.succ)
    obtain ⟨hs,hp⟩ := args n x
    simp only [reduce,eval_add,eval_mul,eval_sub,eval_C]
    exact ⟨(hs.mul hh).add hb,(h 0).sub (hp.mul hh)⟩

theorem eval_site {b : Line n → Index n → ℂ}
    (h : ∀ j, represented (fun p => b p j)) (x : ℂ) :
    represented (fun p => (site n (cosh p.η) (b p)).eval x) := by
  obtain ⟨h1,h2⟩ := eval_reduce (b:=fun p => b p ∘ Sum.inl) (fun j => h (.inl j)) 1 x
  obtain ⟨h3,h4⟩ := eval_reduce (b:=fun p => b p ∘ Sum.inr) (fun j => h (.inr j)) 0 x
  obtain ⟨hs,hp⟩ := args n x
  simp only [site,product,divided,eval_add,eval_mul,eval_sub,sq]
  exact (((hp.mul (h1.mul h1)).add ((hs.mul h1).mul h2)).add (h2.mul h2)).add
    ((const _).mul ((h3.mul h2).sub (h4.mul h1)))

theorem site_coeff {b : Line n → Index n → ℂ}
    (h : ∀ j, represented (fun p => b p j)) (i : ℕ) :
    represented (fun p => (site n (cosh p.η) (b p)).coeff i) :=
  coeff (N:=n+n) (fun p => (site_leading n (cosh p.η) (b p)).2.le)
    (eval_site h) i

end represented
end XXZ.Step65.Ray
end

/-! The physical Q and T coefficients on the positive ray are
entries of operators rational in q, with no denominator zero for
0<q<1. The construction parallels Det.Pivots. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Ray
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}
open Det

theorem numeric_frac (p : ℤ[X]) : frac (fun z => numericC (exp (-z)) p) := by
  change frac (fun z => p.eval₂ (Int.castRingHom ℂ) (exp (-z)))
  simp_rw [←eval_map]
  exact frac.eval _

theorem pivot_frac (j : Fin n) : frac (fun z => (Step61.Site.pivot j z)⁻¹) := by
  have he (z : ℂ) : (Step61.Site.pivot j z)⁻¹ =
      (2*sinh z) / (-(2*sinh (((n-j.val:ℕ):ℂ)*z))) := by
    rw [Step61.Site.pivot,inv_div,two_sinh,two_sinh,exp_neg,exp_neg,exp_nat_mul,neg_sub]
  simp_rw [he,div_eq_mul_inv]
  have hf : frac (fun z => sinh z) := by simpa using frac.sh 1
  have hg := (frac.const 2).mul (frac.sh (n-j.val))
  have hh : frac (fun z => -(2*sinh (((n-j.val:ℕ):ℂ)*z))) := by
    simpa using (frac.const (-1)).mul hg
  apply ((frac.const 2).mul hf).mul
  apply hh.inv
  intro t ht
  have h := Pivots.positive_re n (α:=(t:ℂ)) ht
  exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero (h.nonzero _ (by omega) (by omega)))

theorem reciprocal (y : ℂ) : represented (n:=n) (fun p => p.baxter y) := by
  have h := Pivots.positive_re n (α:=1) (by simp)
  refine ⟨_,(h.rec_action y).1,?_⟩
  intro i j
  simp only [Pivots.reciprocal,normalizedBaxter,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply frac.sum
  intro k _
  have hk : min k.val (2*n-k.val) ≤ n := by omega
  exact (frac.const _).mul (((numeric_frac (denominator n _)).inv fun t ht =>
    (Pivots.positive_re n (α:=(t:ℂ)) ht).denominator_ne hk).mul (numeric_frac (cleared n _ i j)))

theorem q_eval (x : ℂ) : represented (n:=n) (fun p => (Q n p.w).eval x) := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((1+2*x)^2-1) (by decide : 0<2)
  let y := 1+2*x+w
  have hy : (y-1)^2 = x*(4*y) := by unfold y; linear_combination hw
  have hn : y ≠ 0 := by intro h; rw [h] at hy; norm_num at hy
  have hx : (y-1)^2/(4*y) = x := (div_eq_iff (mul_ne_zero (by norm_num) hn)).mpr hy
  have hh := (represented.const (((4*y)^n)⁻¹)).mul (reciprocal (n:=n) y)
  simp only [Line.baxter,A_eval n _ hn,hx,inv_mul_cancel_left₀
    (pow_ne_zero n (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hn))] at hh
  exact hh

theorem q_coeff (j : Fin n) : represented (n:=n) (fun p => p.w (.inl j)) := by
  have hh := represented.coeff (n:=n) (N:=n) (P:=fun p => Q n p.w)
    (fun p => (Q_leading n p.w).2.le) (q_eval (n:=n)) j.val
  simp only [Q,input_low] at hh
  exact hh

theorem t_coeff (j : Fin n) : represented (n:=n) (fun p => p.w (.inr j)) := by
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    have hu : ∀ k, represented (fun p : Line n => above j p.w k) := by
      rintro (k|k)
      · exact q_coeff k
      by_cases hk : j < k
      · simpa only [above,Sum.elim_inr,ite_eq_left hk] using ih k hk
      · simp only [above,Sum.elim_inr,ite_eq_right hk]
        exact represented.const _
    have he := represented.site_coeff (b:=fun p => above j p.w) hu (n+j.val)
    have hb := (represented.scalar (pivot_inv j) (pivot_frac j)).mul
      ((represented.const (((X:ℂ[X])^(2*n)).coeff (n+j.val))).sub he)
    simpa only [t_coeff_real] using hb

theorem coordinates (j : Index n) : represented (n:=n) (fun p => p.w j) := by
  rcases j with j|j
  · exact q_coeff _
  exact t_coeff _

theorem jacobian (n : ℕ) : represented (n:=n) jdet := by
  apply represented.det (M:=fun p => J (cosh p.η) p.w)
  intro i j
  simp only [centered_J]
  have hp := represented.site_coeff (b:=fun p => p.w + direction j)
    (fun k => (coordinates k).add (represented.const _)) i.val
  have hm := represented.site_coeff (b:=fun p => p.w - direction j)
    (fun k => (coordinates k).sub (represented.const _)) i.val
  exact (hp.sub hm).mul (represented.const _)

end XXZ.Step65.Ray
end
