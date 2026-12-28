import XXZ.PhaseThreeShapeAlgebra

/-! Congruence of row functions modulo the additional ideal. The
witnesses record membership in the subalgebra of row functions. -/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.Step42.Shape

namespace Rect.Block
variable {I J : Type} [Fintype J] {a d T : ℕ} {q : Sequence} {D : Block q I a d T}

def Same (D : Block q I a d T) (f g : Rows I) : Prop :=
  ∃ x y : D.A, x.val=f ∧ y.val=g ∧ D.proj x=D.proj y

namespace Same
variable {f g f' g' : Rows I}

theorem refl (hf : f ∈ D.A) : D.Same f f := ⟨⟨_,hf⟩,⟨_,hf⟩,rfl,rfl,rfl⟩

theorem zero (D : Block q I a d T) : D.Same 0 0 := refl D.A.zero_mem
theorem one (D : Block q I a d T) : D.Same 1 1 := refl D.A.one_mem
theorem scalar (D : Block q I a d T) (c : ℂ) :
    D.Same (algebraMap ℂ _ c) (algebraMap ℂ _ c) := refl (D.A.algebraMap_mem c)
theorem of_kill (u : D.A) (hu : u ∈ controls D.C D.E D.B D.W T) :
    D.Same u.val 0 := ⟨u,0,rfl,rfl,(D.kill _ hu).trans (map_zero _).symm⟩

theorem symm (h : D.Same f g) : D.Same g f := by
  obtain ⟨x,y,rfl,rfl,h⟩ := h
  exact ⟨y,x,rfl,rfl,h.symm⟩

theorem trans (h : D.Same f g) (h' : D.Same g g') : D.Same f g' := by
  obtain ⟨x,y,rfl,rfl,h⟩ := h
  obtain ⟨z,w,he,rfl,h'⟩ := h'
  have hz := Subtype.ext he
  subst z
  exact ⟨x,w,rfl,rfl,h.trans h'⟩

theorem mem (h : D.Same f g) : f ∈ D.A := by
  obtain ⟨x,_,rfl,_⟩ := h
  exact x.property

theorem proj {x y : D.A} (h : D.Same x.val y.val) : D.proj x = D.proj y := by
  obtain ⟨u,v,hx,hy,he⟩ := h
  rwa [← show u=x from Subtype.ext hx,← show v=y from Subtype.ext hy]

set_option synthInstance.maxHeartbeats 80000 in
theorem add (h : D.Same f g) (h' : D.Same f' g') : D.Same (f+f') (g+g') := by
  obtain ⟨x,y,rfl,rfl,h⟩ := h
  obtain ⟨u,v,rfl,rfl,h'⟩ := h'
  exact ⟨x+u,y+v,rfl,rfl,by rw [map_add,map_add,h,h']⟩

theorem sub (h : D.Same f g) (h' : D.Same f' g') : D.Same (f-f') (g-g') := by
  obtain ⟨x,y,rfl,rfl,h⟩ := h
  obtain ⟨u,v,rfl,rfl,h'⟩ := h'
  exact ⟨x-u,y-v,rfl,rfl,by rw [map_sub,map_sub,h,h']⟩

theorem mul (h : D.Same f g) (h' : D.Same f' g') : D.Same (f*f') (g*g') := by
  obtain ⟨x,y,rfl,rfl,h⟩ := h
  obtain ⟨u,v,rfl,rfl,h'⟩ := h'
  exact ⟨x*u,y*v,rfl,rfl,by rw [map_mul,map_mul,h,h']⟩

theorem pow (h : D.Same f g) (k : ℕ) : D.Same (f^k) (g^k) := by
  obtain ⟨x,y,rfl,rfl,h⟩ := h
  exact ⟨x^k,y^k,rfl,rfl,by rw [map_pow,map_pow,h]⟩

theorem sum {K : Type} (s : Finset K) (u v : K → Rows I) (h : ∀ j ∈ s, D.Same (u j) (v j)) :
    D.Same (∑ j ∈ s, u j) (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero D
  | insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem small (h : D.Same f g) : Small q 1 (f-g) := by
  obtain ⟨x,y,rfl,rfl,h⟩ := h
  exact D.low (f:=x-y) (by rw [map_sub,h,sub_self])

theorem high (D : Block q I a d T) (hf : Small q T f) : D.Same f 0 :=
  of_kill (D:=D) ⟨f,D.high_mem hf⟩ (.inl hf)

theorem common (D : Block q I a d T) {c : ℕ → ℂ} (hc : Bound q c 1) :
    D.Same (flat c) 0 := by
  have h := hc.mono zero_le_one
  exact of_kill (D:=D) ⟨_,D.flat_mem h⟩
    (.inr (.inl ⟨⟨c,h,rfl⟩,fun i => by rw [Nat.cast_one]; exact hc⟩))

theorem of_common [Nonempty I] (h : D.Same f g) (hs : Small q 1 g)
    (he : ∀ i j, f i =ᶠ[atTop] f j) : D.Same g 0 := by
  let i := Classical.arbitrary I
  have hf := h.small.add hs
  rw [sub_add_cancel] at hf
  have hc := hf i
  rw [Nat.cast_one] at hc
  have hz : Small q T (f-flat (f i)) := by
    intro j
    apply (Bound.zero _ _).congr
    filter_upwards [he j i] with t ht
    exact (sub_eq_zero.mpr ht).symm
  have hb := (high D hz).add (common D hc)
  rw [sub_add_cancel,add_zero] at hb
  exact h.symm.trans hb

end Same

/-- Test against all powers of the endpoint pair sums. -/
def Weighted (D : Block q I a d T) (s t F G : J → Rows I) : Prop :=
  ∀ k : ℕ, D.Same (∑ j, s j^k * F j) (∑ j, t j^k * G j)

def Acts (D : Block q I a d T) (s t X Y : J → Rows I) : Prop :=
  ∀ F G, D.Weighted s t F G → D.Weighted s t (X*F) (Y*G)

namespace Acts
variable {s t X Y X' Y' : J → Rows I}

theorem sum (h : D.Acts s t X Y) (hp : ∀ k, D.Same (power s k) (power t k)) :
    D.Same (∑ j, X j) (∑ j, Y j) := by
  have he : D.Weighted s t 1 1 := fun k => by simpa [power] using hp k
  simpa using h 1 1 he 0

theorem const {u v : Rows I} (h : D.Same u v) :
    D.Acts s t (fun _ => u) (fun _ => v) := by
  intro F G hg k
  simpa only [Pi.mul_apply,mul_sum,mul_left_comm] using h.mul (hg k)

theorem var (D : Block q I a d T) (s t : J → Rows I) : D.Acts s t s t := by
  intro F G hg k
  simpa only [Pi.mul_apply,pow_succ,mul_assoc] using hg (k+1)

theorem add (h : D.Acts s t X Y) (h' : D.Acts s t X' Y') :
    D.Acts s t (X+X') (Y+Y') := by
  intro F G hg k
  simpa only [Pi.mul_apply,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
    using (h F G hg k).add (h' F G hg k)

theorem sub (h : D.Acts s t X Y) (h' : D.Acts s t X' Y') :
    D.Acts s t (X-X') (Y-Y') := by
  intro F G hg k
  simpa only [Pi.mul_apply,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
    using (h F G hg k).sub (h' F G hg k)

theorem mul (h : D.Acts s t X Y) (h' : D.Acts s t X' Y') :
    D.Acts s t (X*X') (Y*Y') := by
  intro F G hg
  rw [mul_assoc,mul_assoc]
  exact h _ _ (h' F G hg)

theorem pow (h : D.Acts s t X Y) (m : ℕ) :
    D.Acts s t (X^m) (Y^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero]; exact const (Same.one D)
  | succ m ih => rw [pow_succ,pow_succ]; exact ih.mul h

end Acts

def moments (q : Rows I) (s : J → Rows I) (m : ℕ) : J → Rows I :=
  fun j i r => Roots.moment (q i r) (s j i r) m

def beta (q : Rows I) : Rows I := fun i r => Roots.beta (q i r)

theorem same_beta : D.Same (beta (par q)) (beta 0) := by
  have hv := ((Same.one D).add ((Same.common D (q_small q)).pow 2)).mul (Same.scalar D (1/2))
  have h (z : Rows I) : (1+z^2)*algebraMap ℂ (Rows I) (1/2) = beta z := by
    funext i j
    change (1+z i j^2)*(1/2:ℂ)=Roots.beta _
    rw [Roots.beta]
    ring
  rw [show (flat q.q : Rows I) = par q from rfl,h,h] at hv
  exact hv

theorem acts_moment (D : Block q I a d T) (s t : J → Rows I) (k : ℕ) :
    D.Acts s t (moments (par q) s k) (moments 0 t k) := by
  have hq : D.Acts s t (fun _ => par q) (fun _ => 0) := Acts.const (Same.common D (q_small q))
  have hb : D.Acts s t (fun _ => beta (par q)) (fun _ => beta 0) := Acts.const same_beta
  have hs := Acts.var D s t
  have h₂ : D.Acts s t (fun _ => (2 : Rows I)) (fun _ => 2) :=
    Acts.const (Same.refl (show (2:Rows I) ∈ D.A by simp))
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact h₂
    | 1 => exact hs.sub (h₂.mul hb)
    | k+2 =>
      exact ((hs.sub (h₂.mul hb)).mul (ih (k+1) (by omega))).sub
        ((((hq.pow 2).sub (hb.mul hs)).add (hb.pow 2)).mul (ih k (by omega)))

def quadratic (q : Rows I) (s : J → Rows I) : J → Rows I :=
  fun j => s j*(s j-1-q^2)

def scalar (I : Type) (z : ℂ) : Rows I := algebraMap ℂ _ z

theorem moment_shift (D : Block q I a d T) (s t : J → Rows I)
    (hp : ∀ k, D.Same (power s k) (power t k))
    (k : ℕ) : D.Same (∑ j, moments (par q) s (2*k) j)
      (∑ j, ((quadratic (par q) s j + scalar I (1/4))^k + scalar I ((1/4)^k))) := by
  have hq : D.Acts s t (fun _ => par q) (fun _ => 0) := Acts.const (Same.common D (q_small q))
  have hs := Acts.var D s t
  have he := ((hs.mul ((hs.sub (Acts.const (Same.one D))).sub (hq.pow 2))).add
    (Acts.const (Same.scalar D (1/4))))
  have ht := ((he.pow k).add (Acts.const (Same.scalar D ((1/4)^k)))).sum hp
  apply ((acts_moment D s t (2*k)).sum hp).trans
  apply Same.symm
  refine Eq.mp (congrArg (D.Same (∑ j, ((quadratic (par q) s j + scalar I (1/4))^k +
    scalar I ((1/4)^k)))) ?_) ht
  apply sum_congr rfl
  intro j _
  funext i r
  change (t j i r * (t j i r - 1 - (0:ℂ)^2) + (1/4))^k + (1/4)^k =
    Roots.moment 0 (t j i r) (2*k)
  rw [Roots.moment_origin,pow_mul]
  ring_nf

theorem moment_center {s : Rows I} (hs : D.Same s (scalar I (1/2))) (k : ℕ) :
    D.Same (fun i r => Roots.moment (q.q r) (s i r) (2*k))
      (scalar I (Roots.moment 0 (1/2) (2*k))) := by
  let v := fun (_ : Unit) => s
  let w := fun (_ : Unit) => scalar I (1/2)
  have h (m : ℕ) : D.Same (power v m) (power w m) := by
    simpa only [power,Fintype.sum_unique,v,w] using hs.pow m
  have ht := (acts_moment D v w (2*k)).sum h
  rw [Fintype.sum_unique,Fintype.sum_unique] at ht
  exact ht

end Rect.Block
end XXZ.Step42.Shape

/-! The merged power sums are common scalars in the quotient, by
step 40 (3) and the triangular translation by 1/4. Since they have
positive order, the common scalar is zero there. -/

namespace XXZ.Step42.Shape

namespace Rect.Block
variable {I J : Type} [Fintype J] {a d T : ℕ} {q : Sequence} {D : Block q I a d T}

def common (D : Block q I a d T) : Subalgebra ℂ (Rows I) where
  carrier := {g | ∃ f, D.Same f g ∧ ∀ i j, f i =ᶠ[atTop] f j}
  zero_mem' := ⟨0,Same.zero D,fun _ _ => .refl _ _⟩
  one_mem' := ⟨1,Same.one D,fun _ _ => .refl _ _⟩
  add_mem' := by
    rintro _ _ ⟨f,h,hf⟩ ⟨g,h',hg⟩
    exact ⟨f+g,h.add h',fun i j => (hf i j).add (hg i j)⟩
  mul_mem' := by
    rintro _ _ ⟨f,h,hf⟩ ⟨g,h',hg⟩
    exact ⟨f*g,h.mul h',fun i j => (hf i j).mul (hg i j)⟩
  algebraMap_mem' c := ⟨_,Same.scalar D c,fun _ _ => .refl _ _⟩

theorem shift_common (v : J → Rows I) (u : Rows I)
    (hu : u ∈ D.common) (m : ℕ)
    (hp : ∀ k ≤ m, power (fun j => v j + u) k ∈ D.common) :
    ∀ k ≤ m, power v k ∈ D.common := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have he := hp k hk
    rw [power_shift,sum_range_succ,Nat.sub_self,pow_zero,Nat.choose_self,
      Nat.cast_one,mul_one,mul_one] at he
    have hs : ∑ i ∈ range k, power v i * u^(k-i) * k.choose i ∈ D.common := by
      apply sum_mem
      intro i hi
      exact D.common.mul_mem (D.common.mul_mem (ih i (mem_range.mp hi) (by
        have := mem_range.mp hi; omega)) (D.common.pow_mem hu _)) (D.common.natCast_mem _)
    simpa only [add_sub_cancel_left] using D.common.sub_mem he hs

def total (q : Sequence) (s : J → Rows I) (c : Rows I) (k : ℕ) : Rows I :=
  (∑ j, moments (par q) s (2*k) j) + fun i r => Roots.moment (q.q r) (c i r) (2*k)

theorem common_powers {s : J → Rows I} {c : Rows I} {m : ℕ} (hs : D.Powers s)
    (hc : D.Same c (scalar I (1/2)))
    (he : ∀ k ≤ m, ∀ i j, total q s c k i =ᶠ[atTop] total q s c k j) :
    ∀ k ≤ m, power (quadratic (par q) s) k ∈ D.common := by
  apply shift_common _ (scalar I (1/4)) (D.common.algebraMap_mem _)
  intro k hk
  have h := (moment_shift D s s (fun j => Same.refl (hs j)) k).add (moment_center hc k)
  rw [sum_add_distrib] at h
  let v := power (fun j => quadratic (par q) s j + scalar I (1/4)) k
  let t := ∑ _ : J, scalar I ((1/4)^k)
  let b := scalar I (Roots.moment 0 (1/2) (2*k))
  have ht : t ∈ D.common := sum_mem fun _ _ => D.common.algebraMap_mem _
  have hb : b ∈ D.common := D.common.algebraMap_mem _
  have hv : v + t + b ∈ D.common := ⟨_,h,he k hk⟩
  simpa only [add_sub_cancel_right] using D.common.sub_mem (D.common.sub_mem hv hb) ht

theorem null_power [Nonempty I] {v : J → Rows I} (hv : ∀ j, Small q 1 (v j))
    {k : ℕ} (hk : 0 < k) (hc : power v k ∈ D.common) : D.Same (power v k) 0 := by
  obtain ⟨_,h,he⟩ := hc
  exact h.of_common (Small.sum _ _ fun j _ => ((hv j).pow k).mono hk) he

def elementary (v : J → Rows I) (k : ℕ) : Rows I :=
  MvPolynomial.aeval v (MvPolynomial.esymm J ℂ k)

theorem elementary_zero (v : J → Rows I) : elementary v 0 = 1 := by
  rw [elementary,MvPolynomial.esymm_zero,map_one]

theorem newton (v : J → Rows I) (k : ℕ) (hk : 0 < k) :
    elementary v k = scalar I ((k:ℂ)⁻¹) * ((-1)^(k+1) *
      ∑ p ∈ antidiagonal k with p.1 < k, (-1)^p.1 * elementary v p.1 * power v p.2) := by
  have h := congrArg (MvPolynomial.aeval v) (MvPolynomial.mul_esymm_eq_sum J ℂ k)
  simp only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,MvPolynomial.psum,
    MvPolynomial.aeval_X] at h
  unfold power elementary
  rw [← h,← mul_assoc]
  have he : scalar I ((k:ℂ)⁻¹) * (k : Rows I) = 1 := by
    rw [scalar,← map_natCast (algebraMap ℂ (Rows I)),← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hk.ne'),map_one]
  rw [he,one_mul]

theorem elementary_in {C : Subalgebra ℂ (Rows I)} {v : J → Rows I}
    (hv : ∀ k, power v k ∈ C) (k : ℕ) : elementary v k ∈ C := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [elementary_zero]; exact C.one_mem
    rw [newton v k hk]
    refine C.mul_mem (C.algebraMap_mem _) (C.mul_mem (C.pow_mem (C.neg_mem C.one_mem) _)
      (sum_mem fun p hp => C.mul_mem (C.mul_mem (C.pow_mem (C.neg_mem C.one_mem) _)
        (ih p.1 (mem_filter.mp hp).2)) (hv _)))

theorem null_elementary {v : J → Rows I} (k : ℕ) (hk : 0 < k)
    (hh : D.Powers v)
    (hz : ∀ i, 0 < i → i ≤ k → D.Same (power v i) 0) : D.Same (elementary v k) 0 := by
  rw [newton v k hk]
  let S := (antidiagonal k).filter fun p => p.1 < k
  have ha : ∀ i : ℕ, D.Same ((-1)^i) ((-1)^i) :=
    fun i => Same.refl (D.A.pow_mem (D.A.neg_mem D.A.one_mem) _)
  have ht := Same.sum (D:=D) S
    (fun p => (-1)^p.1 * elementary v p.1 * power v p.2) (fun _ => 0) (by
      intro p hp
      have hl : p.1 < k := (mem_filter.mp hp).2
      have he : p.1 + p.2 = k := mem_antidiagonal.mp (mem_filter.mp hp).1
      have hg := ((ha p.1).mul (Same.refl (elementary_in hh p.1))).mul
        (hz p.2 (by omega) (by omega))
      rwa [mul_zero] at hg)
  have h := (Same.scalar D ((k:ℂ)⁻¹)).mul ((ha (k+1)).mul ht)
  simpa only [sum_const_zero,mul_zero,S,scalar] using h

end Rect.Block
end XXZ.Step42.Shape

/-! The two elementary generating series are inverse in the quotient,
because the power sums of the merged endpoints vanish there. -/
namespace XXZ.Step42.Shape

namespace Rect.Block
variable {I J : Type} [Fintype J] {a d T : ℕ} {q : Sequence} {D : Block q I a d T}

omit [Fintype J] in
theorem atRow (v : J → Rows I) (p : MvPolynomial J ℂ) (i : I) (r : ℕ) :
    MvPolynomial.aeval v p i r = MvPolynomial.eval (fun j => v j i r) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C,MvPolynomial.eval_C]; rfl
  | add u w hu hw => rw [map_add,map_add,Pi.add_apply,Pi.add_apply,hu,hw]
  | mul_X u j hu =>
    rw [map_mul,map_mul,Pi.mul_apply,Pi.mul_apply,hu,MvPolynomial.aeval_X,MvPolynomial.eval_X]

theorem atElementary (v : J → Rows I) (k : ℕ) (i : I) (r : ℕ) :
    elementary v k i r = (generating (fun j => v j i r)).coeff k := by
  rw [elementary,atRow,coeff_generating]

variable (D : Block q I a d T)

def merged := Sum.elim D.x D.z

theorem merged_small (j) : Small q 1 (D.merged j) := by
  cases j with
  | inl i => exact D.hx i
  | inr i => exact D.hz i

theorem merged_powers : D.Powers D.merged := by
  intro k
  rw [power,Fintype.sum_sum_type]
  change power D.x k + power D.z k ∈ D.A
  rw [← eval_power,← eval_power]
  exact D.A.add_mem (D.X _).property (D.Z _).property

theorem merged_elementary (k : ℕ) :
    elementary D.merged k =
      ∑ p ∈ antidiagonal k, elementary D.x p.1 * elementary D.z p.2 := by
  funext i r
  simp only [Finset.sum_apply,Pi.mul_apply,atElementary]
  have he : generating (fun j => D.merged j i r) =
      generating (fun j => D.x j i r) * generating (fun j => D.z j i r) := by
    unfold generating
    rw [Fintype.prod_sum_type]
    rfl
  rw [he,Polynomial.coeff_mul]

def mergedCoeff (k : ℕ) : D.A :=
  ∑ p ∈ antidiagonal k, D.X (minusE a p.1) * D.Z (minusE d p.2)

theorem mergedCoeff_val (k : ℕ) :
    (D.mergedCoeff k).val = (-1)^k * elementary D.merged k := by
  let v := D.A.val
  change v _ = _
  rw [mergedCoeff,map_sum,merged_elementary,mul_sum]
  apply sum_congr rfl
  intro p hp
  have he : p.1+p.2=k := mem_antidiagonal.mp hp
  rw [minusE,minusE,map_mul,map_mul,map_mul,map_pow,map_neg,map_one,map_pow,map_neg,map_one]
  simp only [map_mul,map_pow,map_neg,map_one]
  change ((-1)^p.1 * elementary D.x p.1) * ((-1)^p.2 * elementary D.z p.2) = _
  rw [mul_mul_mul_comm,← pow_add,he]

set_option maxHeartbeats 500000 in
theorem inv_of_common [Nonempty I]
    (hc : ∀ k ≤ a+d, power D.merged k ∈ D.common) :
    Inverse (R:=D.Q) (a:=a) (d:=d) (D.proj.comp D.X) (D.proj.comp D.Z) := by
  intro k
  have h : D.proj (D.mergedCoeff k) = if k=0 then 1 else 0 := by
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · have he : D.mergedCoeff 0 = 1 := Subtype.ext (by
        rw [D.mergedCoeff_val,elementary_zero,pow_zero,one_mul]; rfl)
      rw [he,map_one,ite_eq_left rfl]
    rw [ite_eq_right hk.ne',← map_zero D.proj]
    apply Same.proj
    rw [D.mergedCoeff_val,Subalgebra.coe_zero]
    have hz : D.Same (elementary D.merged k) 0 := by
      by_cases hd : k ≤ a+d
      · exact null_elementary k hk D.merged_powers fun i hi hik =>
          null_power D.merged_small hi (hc i (hik.trans hd))
      · have hv : MvPolynomial.esymm (Fin a ⊕ Fin d) ℂ k = 0 := by
          rw [MvPolynomial.esymm_eq_multiset_esymm]
          exact Multiset.esymm_of_card_lt (by simpa using lt_of_not_ge hd)
        rw [elementary,hv,map_zero]
        exact Same.zero D
    simpa only [mul_zero] using
      (Same.refl (D.A.pow_mem (D.A.neg_mem D.A.one_mem) k)).mul hz
  simpa only [mergedCoeff,map_sum,map_mul,AlgHom.comp_apply] using h

end Rect.Block
end XXZ.Step42.Shape
