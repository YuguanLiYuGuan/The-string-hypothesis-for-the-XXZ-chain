import XXZ.PhaseThreeShapePhysical
import XXZ.PhaseThreePrimitiveWindows

/-! Factor the actual transfer eigenvalues and detect every nonconstant
factor by the determinant with Y=1+Z. The spectral parameter q is the
coefficient variable. No choice of analytic eigenvectors is involved. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.Step42.Shape

open Polynomial Step33 Step37 Step61.Fixed.Comparison

variable {n : ℕ} {q : ℂ} {τ : Word n → ℕ → ℂ}

theorem scalar_zero (hn : 2 ≤ n) (h : Joint q τ) (w : Word n) :
    scalar τ w 0 = 2 := by
  obtain ⟨v,hv⟩ := h
  have he := hv w 0
  have ho : opC n 0 q = (2:ℂ) • (1 : Sq n ℂ) := by
    ext s t
    simp only [opC,transferCoeff_zero n (by omega),Matrix.map_apply,Matrix.smul_apply,
      Matrix.one_apply,smul_eq_mul,map_mul,map_ofNat]
    split <;> simp
  rw [ho,Matrix.smul_mulVec,Matrix.one_mulVec] at he
  rw [scalar,sum_eq_single 0]
  · rw [pow_zero,one_mul]
    exact (smul_left_injective ℂ (v.ne_zero w)) he.symm
  · intro k _ hk
    simp [zero_pow hk]
  · simp

-- Same finite numbering as in PhaseThreePrimitiveRoots, with zero padding.
private theorem enumerate {d : ℕ} (m : Multiset ℂ) (h : m.card = d) :
    ∃ v : Fin d → ℂ, Finset.univ.val.map v = m := by
  subst d
  induction m using Quotient.inductionOn with
  | _ l =>
    change ∃ v : Fin l.length → ℂ, Finset.univ.val.map v = (l : Multiset ℂ)
    exact ⟨l.get, by rw [Fin.univ_val_map,List.ofFn_get]⟩

theorem factor_constant {d : ℕ} (p : ℂ[X]) (hd : p.natDegree ≤ d) (h : p.eval 0 = 2) :
    ∃ y : Fin d → ℂ, ∀ z, p.eval z = 2 * ∏ j, (1 - y j*z) := by
  let m := p.roots.map Inv.inv + Multiset.replicate (d-p.natDegree) (0:ℂ)
  have cm : m.card = d := by
    unfold m
    rw [Multiset.card_add,Multiset.card_map,Multiset.card_replicate,
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    omega
  obtain ⟨y,hy⟩ := enumerate m cm
  refine ⟨y,fun z => ?_⟩
  have hn : p ≠ 0 := by intro hz; simp [hz] at h
  have he := (IsAlgClosed.splits p).eval_eq_prod_roots
  rw [Finset.prod_eq_multiset_prod]
  change _ = _ * (univ.val.map ((fun a : ℂ => 1-a*z) ∘ y)).prod
  rw [← Multiset.map_map,hy]
  simp only [m,Multiset.map_add,Multiset.prod_add,Multiset.map_replicate,
    zero_mul,sub_zero,Multiset.prod_replicate,one_pow,mul_one,Multiset.map_map,Function.comp_def]
  rw [← h,he z,he 0,mul_assoc,← Multiset.prod_map_mul]
  congr 1
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl fun a ha => ?_
  have hne : a ≠ (0:ℂ) := by
    rintro rfl
    have hz := (mem_roots hn).mp ha
    exact two_ne_zero (h.symm.trans hz)
  field_simp
  ring

theorem Joint.factor (hn : 2 ≤ n) (h : Joint q τ) (w : Word n) :
    ∃ y : Fin (2*(2*n)) → ℂ, ∀ z, scalar τ w (q*z) = 2 * ∏ j, (1 - y j*z) := by
  let P : ℂ[X] := ∑ k ∈ range (2*(2*n)+1), C (q^k * τ w k) * X^k
  have he (z : ℂ) : P.eval z = scalar τ w (q*z) := by
    simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,scalar,mul_pow]
    exact sum_congr rfl fun _ _ => by ring
  have hd : P.natDegree ≤ 2*(2*n) := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => natDegree_mul_le.trans ?_
    rw [natDegree_C,natDegree_X_pow,zero_add]
    exact Nat.lt_succ_iff.mp (mem_range.mp hk)
  obtain ⟨y,hy⟩ := factor_constant P hd (by rw [he,mul_zero,scalar_zero hn h])
  exact ⟨y,fun z => (he z).symm.trans (hy z)⟩

def shifted (n : ℕ) : ℂ[X][X] :=
  (WallMatch.atY (2*n) n (C (X : ℂ[X])) (1+X)).det

private theorem shifted_gate (n : ℕ) (q Z c : ℂ)
    (hc : c^2 = (1-(1+Z))*(1-q^2*(1+Z))) :
    ((shifted n).map (evalRingHom q)).eval Z =
    (transfer (L:=2*n) (M:=n) 1 (q*(1+Z)) c).det := by
  let f := eval₂RingHom (evalRingHom q) Z
  have hx : f X = Z := eval₂_X _ _
  have hq : f (C X) = q := by
    change eval₂ _ _ (C X) = _
    rw [eval₂_C,coe_evalRingHom,eval_X]
  rw [eval_map]
  change f (shifted n) = _
  rw [shifted,RingHom.map_det,RingHom.mapMatrix_apply,WallMatch.atY,
    WallMatch.reduced_eval _ _ _ _ f c (by
      simp only [map_mul,map_sub,map_one,map_add,map_pow,hq,hx,hc])]
  rw [map_mul,hq,map_add,map_one,hx]

theorem shifted_eval (n : ℕ) (hq : q ≠ 0) (Z : ℂ) :
    ((shifted n).map (evalRingHom q)).eval Z =
      ((transferPoly n).map (tr_ev (q+q⁻¹) (q*(1+Z)))).det := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq ((1-(1+Z))*(1-q^2*(1+Z))) (by decide : 0 < 2)
  have he : c^2 = 1 - (q+q⁻¹)*(q*(1+Z)) + (q*(1+Z))^2 := by
    rw [hc]
    field_simp
    ring
  rw [shifted_gate n q Z c hc,tr_transferPoly_ev _ _ _ he]

theorem shifted_origin (hn : 2 ≤ n) :
    ((shifted n).map (evalRingHom 0)).eval (-1) ≠ 0 := by
  rw [shifted_gate n 0 (-1) 1 (by norm_num),zero_mul,
    transfer_zero n (by omega),Matrix.det_diagonal]
  exact prod_ne_zero_iff.mpr fun i _ => by norm_num

theorem shifted_ne (hn : 2 ≤ n) : shifted n ≠ 0 := by
  intro he
  have h := shifted_origin hn
  simp [he] at h

theorem Joint.detects (hq : q ≠ 0) (h : Joint q τ) (w : Word n) (z : ℂ)
    (hz : scalar τ w (q*z) = 0) :
    ((shifted n).map (evalRingHom q)).eval (z-1) = 0 := by
  rw [shifted_eval n hq,add_sub_cancel,h.det]
  exact prod_eq_zero (mem_univ w) hz

theorem bivar_limit (F : ℂ[X][X]) {q z : ℕ → ℂ} {b : ℂ}
    (hq : Tendsto q atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 b)) :
    Tendsto (fun i => (F.map (evalRingHom (q i))).eval (z i)) atTop
      (𝓝 ((F.map (evalRingHom 0)).eval b)) := by
  rw [F.as_sum_range_C_mul_X_pow]
  simp only [Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,coe_evalRingHom]
  exact tendsto_finsetSum _ (fun k _ => (((F.coeff k).continuous.tendsto 0).comp hq).mul (hz.pow k))

end XXZ.Step42.Shape

/-! A finite set of Newton slopes and compactness suffice to extract the
leading terms. This adapts PhaseThreePrimitiveLayers.common_layers to
ordinary transfer roots, with positive real q and a real exponent. -/
namespace XXZ.Step42.Shape

open Polynomial

def Sequence.subseq (q : Sequence) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Sequence :=
  ⟨q.q ∘ φ,fun i => q.ne (φ i),q.limit.comp hφ.tendsto_atTop⟩

theorem Scaled.subseq {q : Sequence} {f : ℕ → ℂ} {a : ℝ} {b : ℂ} (h : Scaled q f a b)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Scaled (q.subseq hφ) (f ∘ φ) a b := h.comp hφ.tendsto_atTop

theorem root_scales {I : Type} [Fintype I] (q : Sequence) (hq : q.Positive)
    (F : ℂ[X][X]) (hF : F ≠ 0) (v : ℕ → I → ℂ)
    (hv : ∀ i r, v i r ≠ 0)
    (hr : ∀ i r, (F.map (evalRingHom (q.q i))).eval (v i r) = 0) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), ∀ r : I, ∃ a : ℝ, ∃ c : ℂ, c ≠ 0 ∧
      Scaled (q.subseq hφ) (fun i => v (φ i) r) a c := by
  classical
  obtain ⟨D,pD,E,K,pK,wins⟩ := FusionPolynomialRootScales.windows F hF
  let u := q.unitPower ((D:ℝ)⁻¹)
  have nu (i : ℕ) : u i ≠ 0 := q.unitPower_ne _ _
  have lim : Tendsto u atTop (𝓝 0) := q.unitPower_lim (by positivity)
  have pow (i : ℕ) (e : ℤ) : u i ^ e = q.unitPower ((D:ℝ)⁻¹ * e) i := by
    unfold u
    rw [Sequence.unitPower,Sequence.unitPower,
      Real.rpow_mul_intCast (norm_nonneg _),Complex.ofReal_zpow]
  have coord (i : ℕ) : u i ^ D = q.q i := by
    have h := pow i D
    rw [zpow_natCast,Int.cast_natCast,inv_mul_cancel₀ (by positivity : (D:ℝ) ≠ 0),
      Sequence.unitPower,Real.rpow_one,hq] at h
    exact h
  let Fits (i : ℕ) (f : I → ℤ) := ∀ r : I, f r ∈ E ∧ K⁻¹ ≤ ‖v i r / u i ^ f r‖ ∧
    ‖v i r / u i ^ f r‖ ≤ K
  have ok : ∀ᶠ i in atTop, ∃ f : I → ℤ, Fits i f := by
    filter_upwards [lim.eventually wins] with i hi
    have test (r : I) : ∃ e ∈ E, K⁻¹ ≤ ‖v i r / u i ^ e‖ ∧ ‖v i r / u i ^ e‖ ≤ K := by
      apply hi (nu i) _ (hv i r)
      rw [coord]
      exact hr i r
    choose f he hb using test
    exact ⟨f,fun r => ⟨he r,hb r⟩⟩
  let ex (i : ℕ) : I → ℤ := if h : ∃ f : I → ℤ, Fits i f then h.choose else fun _ => 0
  let x (i : ℕ) (r : I) : ℤ × ℂ := (ex i r,v i r / u i ^ ex i r)
  let ann := {z : ℂ | K⁻¹ ≤ ‖z‖} ∩ Metric.closedBall (0:ℂ) K
  have ca : IsCompact ann :=
    (isCompact_closedBall (0:ℂ) K).inter_left (isClosed_le continuous_const continuous_norm)
  let box : Set (I → ℤ × ℂ) := Set.univ.pi fun _ => (E : Set ℤ) ×ˢ ann
  have cp : IsCompact box :=
    isCompact_univ_pi fun _ : I => E.finite_toSet.isCompact.prod ca
  have inside : ∀ᶠ i in atTop, x i ∈ box := by
    filter_upwards [ok] with i hi
    intro r _
    have h : Fits i (ex i) := by simpa only [ex,dite_eq_left hi] using hi.choose_spec
    exact ⟨(h r).1,(h r).2.1,mem_closedBall_zero_iff.mpr (h r).2.2⟩
  obtain ⟨y,hy,φ,hφ,hlim⟩ := cp.tendsto_subseq' inside.frequently
  refine ⟨φ,hφ,fun r => ⟨(D:ℝ)⁻¹ * (y r).1,(y r).2,
    norm_pos_iff.mp ((inv_pos.mpr pK).trans_le (hy r (Set.mem_univ _)).2.1),?_⟩⟩
  have h : Tendsto (fun i => ex (φ i) r) atTop (𝓝 (y r).1) :=
    (continuous_fst.tendsto (y r)).comp (tendsto_pi_nhds.mp hlim r)
  have fixed := h.eventually (show ∀ᶠ z in 𝓝 (y r).1, z = (y r).1 by simp [nhds_discrete])
  unfold Scaled
  apply ((continuous_snd.tendsto (y r)).comp (tendsto_pi_nhds.mp hlim r)).congr'
  filter_upwards [fixed] with i hi
  change v (φ i) r / u (φ i) ^ ex (φ i) r = _
  rw [hi,pow]
  rfl

end XXZ.Step42.Shape

/-! Separate the roots tending to one. The exceptional values 0 and 1 are
stabilized by finite subselection, to allow padded and identically zero factors. -/
namespace XXZ.Step42.Shape

open Polynomial Step33

def Close (q : Sequence) (H : ℕ) (y : ℕ → ℂ) : Prop :=
  ∃ (a : ℝ) (c : ℂ), a ∈ Set.Ioc (0:ℝ) (H+1) ∧ Scaled q (fun i => 1-y i) a c ∧
    (a < H+1 → c ≠ 0)

def Away (y : ℕ → ℂ) : Prop := ∃ z : ℂ, z ≠ 1 ∧ Tendsto y atTop (𝓝 z)

private theorem classify {n : ℕ} (hn : 2 ≤ n) (q : Sequence) (H : ℕ)
    {y : ℕ → ℂ} (hy : ∀ i, y i ≠ 0)
    (hz : ∀ i, ((shifted n).map (evalRingHom (q.q i))).eval ((y i)⁻¹-1) = 0)
    {a : ℝ} {c : ℂ} (hc : c ≠ 0)
    (hl : Scaled q (fun i => (y i)⁻¹-1) a c) : Close q H y ∨ Away y := by
  have limit {d : ℂ} (h : Tendsto (fun i => (y i)⁻¹-1) atTop (𝓝 d))
      (hd : d+1 ≠ 0) : Tendsto y atTop (𝓝 (d+1)⁻¹) := by
    simpa only [sub_add_cancel,inv_inv] using (h.add_const 1).inv₀ hd
  rcases lt_trichotomy a 0 with ha|ha|ha
  · right
    refine ⟨0,zero_ne_one,?_⟩
    have h : Tendsto (fun i => (y i)⁻¹ / q.unitPower a i) atTop (𝓝 c) := by
      have h₁ : Scaled q (fun _ => 1) 0 1 := Scaled.zero q tendsto_const_nhds
      simpa only [Scaled,sub_add_cancel,add_zero] using hl.add (h₁.lower ha)
    have hz' := (q.unitPower_lim (neg_pos.mpr ha)).div h hc
    rw [zero_div] at hz'
    apply hz'.congr'
    filter_upwards with i
    have hp := q.unitPower_add (-a) a i
    rw [neg_add_cancel,show q.unitPower 0 i = 1 by simp [Sequence.unitPower]] at hp
    change q.unitPower (-a) i / ((y i)⁻¹ / q.unitPower a i) = y i
    rw [div_div_eq_mul_div,← hp,div_inv_eq_mul,one_mul]
  · right
    subst a
    have h : Tendsto (fun i => (y i)⁻¹-1) atTop (𝓝 c) := by
      simpa [Scaled,Sequence.unitPower] using hl
    have hd : c+1 ≠ 0 := by
      intro he
      have hc' : c = -1 := eq_neg_of_add_eq_zero_left he
      subst c
      exact shifted_origin hn (tendsto_nhds_unique_of_forall
        (bivar_limit (shifted n) q.limit h) tendsto_const_nhds hz)
    refine ⟨_,?_,limit h hd⟩
    intro he
    apply hc
    simpa using inv_eq_one.mp he
  · left
    have h : Tendsto y atTop (𝓝 1) := by simpa using limit (hl.lim_zero ha) (by norm_num)
    have hv : Scaled q (fun i => 1-y i) a c := by
      have h' := hl.mul (Scaled.zero q h)
      rw [add_zero,mul_one] at h'
      apply h'.congr
      filter_upwards with i
      rw [sub_mul,inv_mul_cancel₀ (hy i),one_mul]
    rcases le_or_gt a (H+1:ℝ) with hle|hlt
    · exact ⟨a,c,⟨ha,hle⟩,hv,fun _ => hc⟩
    exact ⟨H+1,0,⟨by positivity,le_rfl⟩,hv.lower hlt,fun h => (lt_irrefl _ h).elim⟩

set_option maxHeartbeats 500000 in
theorem dichotomy {n : ℕ} (hn : 2 ≤ n) (q : Sequence) (hq : q.Positive) (H : ℕ)
    {I : Type} [Fintype I] (y : ℕ → I → ℂ)
    (hz : ∀ i r, y i r ≠ 0 →
      ((shifted n).map (evalRingHom (q.q i))).eval ((y i r)⁻¹-1) = 0) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), ∀ r,
      Close (q.subseq hφ) H (fun i => y (φ i) r) ∨ Away (fun i => y (φ i) r) := by
  classical
  let v (i : ℕ) (r : I) := if y i r = 0 ∨ y i r = 1 then 1 else (y i r)⁻¹-1
  have hv (i) (r) : v i r ≠ 0 := by
    unfold v
    split
    · exact one_ne_zero
    · rename_i h
      exact sub_ne_zero.mpr fun he => h (.inr (inv_eq_one.mp he))
  let F := shifted n * (X-1)
  have hF : F ≠ 0 := mul_ne_zero (shifted_ne hn) (by simpa using X_sub_C_ne_zero (1:ℂ[X]))
  have hr (i) (r) : (F.map (evalRingHom (q.q i))).eval (v i r) = 0 := by
    simp only [F,Polynomial.map_mul,Polynomial.map_sub,map_X,Polynomial.map_one,
      eval_mul,eval_sub,eval_X,eval_one]
    unfold v
    split
    · simp
    · rename_i h
      rw [hz i r (fun he => h (.inl he)),zero_mul]
  obtain ⟨φ,hφ,h⟩ := root_scales q hq F hF v hv hr
  let flag (i : ℕ) (r : I) := (decide (y (φ i) r = 0),decide (y (φ i) r = 1))
  have hh : ∃ f, ∃ᶠ i in atTop, flag i = f := by
    apply frequently_exists.mp
    exact Eventually.frequently (.of_forall fun i => ⟨flag i,rfl⟩)
  obtain ⟨f,hf⟩ := hh
  obtain ⟨ψ,hψ,hf'⟩ := extraction_of_frequently_atTop hf
  refine ⟨φ ∘ ψ,hφ.comp hψ,fun r => ?_⟩
  have h₀ (i : ℕ) : y (φ (ψ i)) r = 0 ↔ (f r).1 = true := by
    rw [← hf' i]; simp [flag]
  have h₁ (i : ℕ) : y (φ (ψ i)) r = 1 ↔ (f r).2 = true := by
    rw [← hf' i]; simp [flag]
  by_cases e : (f r).1 = true
  · right
    exact ⟨0,zero_ne_one,tendsto_const_nhds.congr fun i => ((h₀ i).mpr e).symm⟩
  by_cases e' : (f r).2 = true
  · left
    refine ⟨H+1,0,⟨by positivity,le_rfl⟩,?_,fun h => (lt_irrefl _ h).elim⟩
    unfold Scaled
    exact tendsto_const_nhds.congr fun i => by
      simp only [Function.comp_apply,(h₁ i).mpr e',sub_self,zero_div]
  have ne (i : ℕ) : y (φ (ψ i)) r ≠ 0 := fun hi => e ((h₀ i).mp hi)
  obtain ⟨a,c,hc,hs⟩ := h r
  apply classify hn (q.subseq (hφ.comp hψ)) H (y := fun i => y (φ (ψ i)) r) ne (fun i => hz _ _ (ne i)) (a := a) hc
  apply (hs.subseq hψ).congr
  filter_upwards with i
  exact ite_eq_right (show ¬ (y (φ (ψ i)) r = 0 ∨ y (φ (ψ i)) r = 1) from
    fun h => h.elim (ne i) (fun hi => e' ((h₁ i).mp hi)))

end XXZ.Step42.Shape

/-! Existence of the data on the actual joint spectrum, simultaneously
for all rows of one basis, and reduction of Loss to (6) alone. -/
namespace XXZ.Step42.Shape

open Step33 Step37 Arithmetic Arithmetic.Near Polynomial

private theorem split_factors {n H : ℕ} (q : Sequence) (w : Word n) (D : ℕ)
    (u : ℕ → Word n → Fin D → ℂ)
    (h : ∀ j, Close q H (fun i => u i w j) ∨ Away (fun i => u i w j)) :
    ∃ (a b : ℕ) (y : Fin a → ℕ → ℂ) (z : Fin b → ℕ → ℂ),
      a+b = D ∧ (∀ j, Close q H (y j)) ∧ (∀ j, Away (z j)) ∧
      ∀ i Y, (∏ j, (1-u i w j*Y)) = (∏ j, (1-z j i*Y)) * ∏ j, (1-y j i*Y) := by
  classical
  let p (j) := Close q H (fun i => u i w j)
  let A := {j // p j}
  let B := {j // ¬p j}
  let e := (Fintype.equivFin A).symm
  let f := (Fintype.equivFin B).symm
  refine ⟨Fintype.card A,Fintype.card B,fun j i => u i w (e j),fun j i => u i w (f j),
    ?_,fun j => (e j).property,fun j => (h _).resolve_left (f j).property,fun i Y => ?_⟩
  · unfold A B
    rw [Fintype.card_subtype_compl,Nat.add_sub_of_le (Fintype.card_subtype_le p),
      Fintype.card_fin]
  rw [mul_comm,← Fintype.prod_subtype_mul_prod_subtype p]
  exact congrArg₂ (· * ·)
    (Equiv.prod_comp e (fun j : A => 1-u i w j*Y)).symm
    (Equiv.prod_comp f (fun j : B => 1-u i w j*Y)).symm

theorem realize {n : ℕ} (hn : 2 ≤ n) (H : ℕ)
    (q : Sequence) (hq : q.Positive) (τ : ℕ → Word n → ℕ → ℂ)
    (ht : ∀ i, Joint (q.q i) (τ i)) :
    ∃ (r : Roots n H) (φ : ℕ → ℕ), StrictMono φ ∧ r.q.q = q.q ∘ φ ∧ r.τ = τ ∘ φ ∧
      ∀ w, r.a w + r.b w = 2*(2*n) := by
  classical
  choose u hu using fun i w => (ht i).factor hn w
  let I := Word n × Fin (2*(2*n))
  let y (i : ℕ) (r : I) := u i r.1 r.2
  have hr (i : ℕ) (r : I) (he : y i r ≠ 0) :
      ((shifted n).map (evalRingHom (q.q i))).eval ((y i r)⁻¹-1) = 0 := by
    apply (ht i).detects (q.ne i) r.1
    rw [hu,mul_eq_zero]
    right
    apply prod_eq_zero (mem_univ r.2)
    exact sub_eq_zero.mpr (mul_inv_cancel₀ he).symm
  obtain ⟨φ,hφ,hs⟩ := dichotomy hn q hq H y hr
  choose a b s z hcard hc ha hd using fun w => split_factors (q.subseq hφ) w (2*(2*n))
    (u ∘ φ) (H := H) (fun j => hs (w,j))
  choose v c hv hl hne using fun w j => hc w j
  choose z₀ hz₀ hz using fun w j => ha w j
  refine ⟨⟨q.subseq hφ,fun i => hq (φ i),τ ∘ φ,fun i => ht (φ i),a,b,s,z,?_,
    z₀,hz₀,hz,v,hv,c,hl,hne⟩,φ,hφ,rfl,rfl,?_⟩
  · intro w i Y
    rw [mul_assoc,← hd w i Y]
    exact hu (φ i) w Y
  · exact hcard

theorem actual (n H : ℕ) (hn : 2 ≤ n) :
    ∃ r : Roots n H, (∀ i, ‖r.q.q i‖ < 1) ∧ ∀ w, r.a w + r.b w = 2*(2*n) := by
  let η (i : ℕ) := (i:ℝ)+1
  have hη (i : ℕ) : 0 < η i := by unfold η; positivity
  let z (i : ℕ) := Complex.exp (-(η i:ℂ))
  have hl : Tendsto η atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hz : Tendsto z atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [z,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hl)
  let q : Sequence := ⟨z,fun _ => Complex.exp_ne_zero _,hz⟩
  have hq : q.Positive := by
    intro i
    change (‖z i‖ : ℂ) = z i
    simp [z,Complex.norm_exp]
  choose τ ht using fun i => joint_exists n (hη i)
  obtain ⟨r,φ,_,he,_,hr⟩ := realize hn H q hq τ ht
  refine ⟨r,fun i => ?_,hr⟩
  rw [he]
  change ‖z (φ i)‖ < 1
  simpa only [z,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,
    Real.exp_lt_one_iff,neg_lt_zero] using hη (φ i)

def ColumnInput : Prop :=
  ∀ H : ℕ, ∀ᶠ n in atTop, ∀ r : Roots n H,
    (∀ i, ‖r.q.q i‖ < 1) → (∀ w, r.a w + r.b w = 2*(2*n)) →
    ∀ l : WordIndex n → List ℕ, Allowed n l → Nonempty (Columns r l)

theorem ColumnInput.loss (h : ColumnInput) : Loss increment := by
  apply SpectralInput.loss
  intro H
  filter_upwards [h H,eventually_ge_atTop 2] with n he hn
  obtain ⟨r,hq,hr⟩ := actual n H hn
  exact fun l hl => ⟨r,he r hq hr l hl⟩

end XXZ.Step42.Shape
