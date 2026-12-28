import XXZ.PhaseThreeRadiusAnnulus
/-! From ../lean/XXZ/ (4.19), FusionPhysicalRowComparison through origin,
    FusionPhysicalInnerComparison through xi_eq and regular_denominator.
    Later parts use the count of zeros in concentric disks. -/
noncomputable section
open Polynomial Filter Set
open scoped Topology
namespace XXZ.FusionPhysicalRowComparison
open FusionPhysicalShallowShift (Layers Marks actual)
open FusionPhysicalAnnulus
open FusionWidePhysical (W V)
open WronskianFusionEndpoint (ClearedWronskian)
def linear (zs : List ℂ) : ℂ[X] := (zs.map (fun a => 1-C a*X)).prod
def shifted (q : ℂ) (e : ℤ) (xs : Layers) := xs.map (rootAt q e)
def high (q : ℂ) (j : ℕ) (xs : Layers) := tails q j xs ++ selected q (edge j) xs
def low (q : ℂ) (j : ℕ) (xs : Layers) :=
  shifted q ((j:ℤ)-1) (xs.filter (fun r => r.1≤(j:ℤ)-1)) ++
  shifted q (edge j) (xs.filter (fun r => r.1<edge j))
def mainNum (L j : ℕ) (q : ℂ) (xs : Layers) : ℂ[X] :=
  U j*(1-C (q^j)*X)^(2*L+1)*linear (high q j xs)
def mainDen (j : ℕ) (q : ℂ) (xs : Layers) : ℂ[X] :=
  (1+C (q^j)*X)*linear ((low q j xs).map Inv.inv)

theorem lin_eval (zs : List ℂ) (y : ℂ) :
    (linear zs).eval y=(zs.map (fun z=>1-z*y)).prod := by
  induction zs with
  | nil => simp [linear]
  | cons a zs ih => simpa [linear] using congrArg ((1-a*y)*·) ih

theorem lin_append (u v : List ℂ) : linear (u++v)=linear u*linear v := by
  simp [linear]

theorem regroup {q : ℂ} (j : ℕ) (xs : Layers) :
    ((shifted q ((j:ℤ)-1) xs ++ shifted q (edge j) xs)).Perm
      (high q j xs++low q j xs) := by
  apply List.perm_iff_count.mpr
  intro a
  have pieces (f : ℤ × ℂ → ℂ) (p : (ℤ × ℂ) → Bool) (ys : Layers) :
      (ys.map f).count a=((ys.filter p).map f).count a+((ys.filter (fun r => !p r)).map f).count a := by
    simpa only [List.map_append,List.count_append] using (((List.filter_append_perm p ys).map f).count_eq a).symm
  have first := pieces (rootAt q ((j:ℤ)-1)) (fun r=>decide ((j:ℤ)-1<r.1)) xs
  have second := pieces (rootAt q (edge j)) (fun r=>decide (r.1<edge j)) xs
  have third := pieces (rootAt q (edge j)) (fun r=>decide (r.1=edge j))
    (xs.filter (fun r => !decide (r.1<edge j)))
  have eq₁ : (fun r : ℤ × ℂ=> !decide ((j:ℤ)-1<r.1)) = (fun r=>decide (r.1≤(j:ℤ)-1)) := by
    funext r;by_cases h : (j:ℤ)-1<r.1 <;> simp [h,not_le_of_gt,le_of_not_gt]
  have eq₂ : (fun r : ℤ × ℂ=> decide (r.1=edge j) && !decide (r.1<edge j)) = (fun r=>decide (r.1=edge j)) := by
    funext r;by_cases h:r.1=edge j <;> simp [h]
  have eq₃ : (fun r : ℤ × ℂ=> !decide (r.1=edge j) && !decide (r.1<edge j)) = (fun r=>decide (edge j<r.1)) := by
    funext r;rcases lt_trichotomy r.1 (edge j) with l|l|l
    · simp [l,l.ne,l.asymm]
    · simp [l]
    · simp [l,l.ne',l.asymm]
  rw [eq₁] at first
  simp only [List.filter_filter,eq₂,eq₃] at third
  simp only [List.count_append,high,low,tails,selected,shifted,first,second,third]
  omega

theorem shifted_eval {A : ℂ[X]} (mon:A.Monic) (a0:A.eval 0=1)
    {q : ℂ} (nq:q≠0) (xs:Layers) (marks:Marks q xs A) (nz:∀r∈xs,r.2≠0) (e:ℤ) (y:ℂ) :
    A.eval (q^e*y)=(linear ((shifted q e xs).map Inv.inv)).eval y := by
  have ev (v:ℂ) : A.eval v=(xs.map (fun r=>v-actual q r)).prod := by
    rw [(IsAlgClosed.splits A).eval_eq_prod_roots_of_monic mon,←marks]
    simp [Function.comp_def]
  have ev0 := (ev 0).symm.trans a0
  rw [ev,lin_eval]
  conv_rhs => rw [←one_mul ((List.map (fun z : ℂ => 1-z*y) ((shifted q e xs).map Inv.inv)).prod)]; lhs; rw [←ev0]
  simp only [shifted,List.map_map]
  rw [←List.prod_map_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_apply,rootAt,actual,zpow_sub₀ nq]
  field_simp [nz r hr,zpow_ne_zero e nq,zpow_ne_zero r.1 nq]
  ring

theorem shifted_pair {A:ℂ[X]} (mon:A.Monic) (a0:A.eval 0=1) {q:ℂ}
    (nq:q≠0) (xs:Layers) (marks:Marks q xs A) (nz:∀r∈xs,r.2≠0) (j:ℕ) (y:ℂ) :
    A.eval (q^((j:ℤ)-1)*y)*A.eval (q^(edge j)*y)=
      (linear ((high q j xs).map Inv.inv)).eval y*(linear ((low q j xs).map Inv.inv)).eval y := by
  have reorder := ((regroup (q:=q) j xs).map Inv.inv).map (fun a : ℂ=>1-a*y)
  simpa only [shifted_eval mon a0 nq xs marks nz,lin_eval,List.map_append,List.prod_append] using reorder.prod_eq

theorem paired (xs : List ℂ) (nz : ∀ a∈xs,a≠0) (y:ℂ) :
    (pairs xs).eval y=(xs.map Neg.neg).prod*
      (linear (xs.map Inv.inv)).eval y*(linear xs).eval y := by
  induction xs with
  | nil => simp [pairs,linear]
  | cons a xs ih =>
    have na := nz a (by simp)
    have t := ih (fun b hb => nz b (by simp [hb]))
    simp only [pairs,List.map_cons,List.prod_cons,eval_mul] at t ⊢
    simp only [lin_eval,List.map_cons,List.prod_cons] at t ⊢
    rw [t]
    simp only [pair,eval_mul,eval_X,eval_C,eval_one,eval_sub]
    field_simp
    ring

theorem hnorm {q : ℂ} (nq:q≠0) {xs:Layers} (nz:∀r∈xs,r.2≠0)
    (j:ℕ) (y:ℂ) :
    normConstant q j xs*(pairs (tails q j xs)).eval y*(pairs (selected q (edge j) xs)).eval y =
      (-2:ℂ)⁻¹*(linear ((high q j xs).map Inv.inv)).eval y*(linear (high q j xs)).eval y := by
  have none (e:ℤ) (p : (ℤ × ℂ) → Bool) : ∀a∈shifted q e (xs.filter p),a≠0 := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact mul_ne_zero (zpow_ne_zero _ nq) (nz r (List.mem_filter.mp hr).1)
  have nt : ∀a∈tails q j xs,a≠0 := by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact none _ _ a ha
    · exact none _ _ a ha
  have ns : ∀a∈selected q (edge j) xs,a≠0 := none _ _
  have neprod (ys:List ℂ) (h:∀a∈ys,a≠0) : (ys.map Neg.neg).prod≠0 := by
    apply List.prod_ne_zero
    intro eq
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp eq
    exact h a ha (neg_eq_zero.mp ea)
  rw [paired _ nt,paired _ ns]
  simp only [high,List.map_append,lin_append,eval_mul,normConstant]
  generalize ht : ((tails q j xs).map Neg.neg).prod=t
  generalize hs : ((selected q (edge j) xs).map Neg.neg).prod=w
  have nt₁ : t≠0 := ht ▸ neprod _ nt
  have ns₁ : w≠0 := hs ▸ neprod _ ns
  field_simp [nt₁,ns₁]

theorem slopes {q:ℂ} (nq:q≠0) (uq:‖q‖≤1) {xs:Layers}
    (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2) (j:ℕ) :
    (∀a∈high q j xs, ‖a‖≤2) ∧ (∀a∈(low q j xs).map Inv.inv, ‖a‖≤2) := by
  have small (e:ℤ) (h:0≤e) : ‖q^e‖≤1 := by
    rw [norm_zpow]
    simpa using zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr nq) uq h
  have upper (e:ℤ) (r:ℤ × ℂ) (hr:r∈xs) (ord:e≤r.1) : ‖rootAt q e r‖≤2 := by
    rw [rootAt,norm_mul]
    simpa using mul_le_mul (small _ (by omega : 0≤r.1-e)) (shell r hr).2
      (norm_nonneg r.2) zero_le_one
  have lower (e:ℤ) (r:ℤ × ℂ) (hr:r∈xs) (ord:r.1≤e) : ‖(rootAt q e r)⁻¹‖≤2 := by
    have t:= (shell r hr).1
    have b : ‖r.2⁻¹‖≤2 := by
      rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    rw [rootAt,mul_inv_rev,←zpow_neg,norm_mul]
    simpa using mul_le_mul b (small _ (by omega : 0≤ -(r.1-e))) (norm_nonneg _) (by norm_num)
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · rcases List.mem_append.mp ha with ha|ha <;>
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha <;>
        obtain ⟨hr,ord⟩ := List.mem_filter.mp hr <;>
        exact upper _ _ hr (of_decide_eq_true ord).le
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      obtain ⟨hr,ord⟩ := List.mem_filter.mp hr
      exact upper _ _ hr (of_decide_eq_true ord).ge
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
      obtain ⟨hr,ord⟩ := List.mem_filter.mp hr
      exact lower _ _ hr (of_decide_eq_true ord)
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
      obtain ⟨hr,ord⟩ := List.mem_filter.mp hr
      exact lower _ _ hr (of_decide_eq_true ord).le

theorem inner_units {q:ℂ} (nq:q≠0) (uq:‖q‖≤1) {xs:Layers}
    (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2) (L j:ℕ) {y:ℂ} (hy:‖y‖<1/2) :
    (mainNum L j q xs).eval y≠0 ∧ (mainDen j q xs).eval y≠0 := by
  have factor (a:ℂ) (ba:‖a‖≤2) : 1-a*y≠0 := by
    intro hz
    have eq := congrArg norm (sub_eq_zero.mp hz)
    rw [norm_one,norm_mul] at eq
    nlinarith [mul_le_mul_of_nonneg_right ba (norm_nonneg y)]
  have lin (us:List ℂ) (h:∀a∈us,‖a‖≤2) : (linear us).eval y≠0 := by
    rw [lin_eval]
    apply List.prod_ne_zero
    intro z
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp z
    exact factor a (h a ha) eq
  have qpow : ‖q^j‖≤1 := by simpa [norm_pow] using pow_le_one₀ (norm_nonneg q) uq (n:=j)
  have neg (a:ℂ) (b:‖a‖≤2) : 1+a*y≠0 := by simpa using factor (-a) (by simpa using b)
  have u : (U j).eval y≠0 := by
    by_cases even:Even j
    · simpa [U,even,add_comm] using neg 1 (by norm_num)
    · simp [U,even]
  obtain ⟨hi,lo⟩ := slopes nq uq shell j
  simp only [mainNum,mainDen,eval_mul,eval_pow,eval_add,eval_sub,eval_one,eval_C,eval_X]
  exact ⟨mul_ne_zero (mul_ne_zero u (pow_ne_zero _ (factor _ (qpow.trans (by norm_num))))) (lin _ hi),
    mul_ne_zero (neg _ (qpow.trans (by norm_num))) (lin _ lo)⟩

theorem origin (L j:ℕ) (q:ℂ) (xs:Layers) :
    (mainNum L j q xs).eval 0=(mainDen j q xs).eval 0 := by
  have ev (ys:List ℂ) : (linear ys).eval 0=1 := by
    induction ys with
    | nil => simp [linear]
    | cons a ys ih => simpa [linear] using ih
  by_cases even : Even j <;> simp [mainNum,mainDen,U,even,ev]
end XXZ.FusionPhysicalRowComparison
end

noncomputable section
open Polynomial Metric
namespace XXZ.FusionPhysicalInnerComparison
open FusionPhysicalRowComparison FusionPhysicalAnnulus FusionPhysicalShallowShift
theorem filtered (p:(ℤ × ℂ)→Bool) (f:(ℤ × ℂ)→ℂ) (xs:Layers) :
    ((xs.filter p).map f).prod=(xs.map (fun r=>if p r then f r else 1)).prod := by
  induction xs with
  | nil => rfl
  | cons r xs ih => by_cases e:p r <;> simp [e,ih]

theorem inv_slope (q y:ℂ) (e:ℤ) (r:ℤ × ℂ) :
    1-(rootAt q e r)⁻¹*y=unit q y e r := by
  rw [rootAt,unit,mul_inv_rev,←zpow_neg,show -(r.1-e)=e-r.1 by omega];ring

theorem slopes_left (q y:ℂ) (e:ℤ) (xs:Layers) :
    (linear ((shifted q e (xs.filter (fun r=>r.1≤e))).map Inv.inv)).eval y=
      shallow q y e xs*middle y e xs := by
  simp only [lin_eval,shifted,List.map_map,Function.comp_def,filtered,shallow,middle,←List.prod_map_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro r _
  rcases lt_trichotomy r.1 e with h|h|h
  · simp [h.le,h,h.ne,inv_slope]
  · simp [h,rootAt,div_eq_mul_inv,mul_comm]
  · simp [not_le.mpr h,h.asymm,h.ne']

theorem slopes_right (q y:ℂ) (e:ℤ) (xs:Layers) :
    (linear ((shifted q e (xs.filter (fun r=>r.1<e))).map Inv.inv)).eval y=shallow q y e xs := by
  simp only [lin_eval,shifted,List.map_map,Function.comp_def,filtered,shallow,inv_slope,decide_eq_true_eq]

theorem deep_slopes (q y:ℂ) (e:ℤ) (xs:Layers) :
    (linear (shifted q e (xs.filter fun r=>e<r.1))).eval y=reflectedDeep q y e xs := by
  simp only [lin_eval,shifted,List.map_map,Function.comp_def,filtered,reflectedDeep,rootAt,decide_eq_true_eq]

theorem equal_slopes (q y:ℂ) (e:ℤ) (xs:Layers) :
    (linear (selected q e xs)).eval y=reflectedMiddle y e xs := by
  simp only [lin_eval,selected,List.map_map,Function.comp_def,filtered,reflectedMiddle]
  apply congrArg List.prod
  apply List.map_congr_left
  intro r _
  by_cases h:r.1=e <;> simp [h,rootAt,mul_comm]

theorem main_num (L j:ℕ) (q y:ℂ) (xs:Layers) :
    (mainNum L j q xs).eval y=innerFactor q y j xs*(1-q^(j:ℤ)*y)^(2*L+1) := by
  have h (e:ℤ) : (linear (((xs.filter fun r=>e<r.1).map (rootAt q e)))).eval y=reflectedDeep q y e xs :=
    deep_slopes q y e xs
  simp only [mainNum,high,tails,lin_append,eval_mul,eval_pow,eval_sub,eval_one,eval_C,eval_X,
    h,equal_slopes,innerFactor,U,zpow_natCast,Int.even_natCast]
  unfold edge
  by_cases p:Even j <;> simp [p] <;> ring

theorem main_den (j:ℕ) (q y:ℂ) (xs:Layers) :
    (mainDen j q xs).eval y=
      (1+q^(j:ℤ)*y)*shallow q y ((j:ℤ)-1) xs*shallow q y ((j:ℤ)+1) xs*middle y ((j:ℤ)-1) xs := by
  simp only [mainDen,low,List.map_append,lin_append,eval_mul,eval_add,eval_C,eval_X,eval_one,
    slopes_left,slopes_right,zpow_natCast]
  unfold edge
  ring

/-- Same normalization at every probe, with multiplicity and arbitrary signed
root layers. No division by individual root differences is needed. -/
theorem main_ratio (L j:ℕ) (q y:ℂ) (xs:Layers) :
    (mainNum L j q xs).eval y/(mainDen j q xs).eval y =
      innerFactor q y j xs*G L q y j xs/middle y ((j:ℤ)-1) xs := by
  rw [main_num,main_den,G]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The actual previous-row unit with the same J as its complete root factor. -/
theorem xi_eq (L j:ℕ) (q y:ℂ) (xs:Layers) (J:ℂ[X]) (at0:J.eval 0= -1) :
    Xi L q y j xs J= -(mainNum L j q xs).eval y/((mainDen j q xs).eval y*J.eval y) := by
  rw [Xi,J0,at0,div_neg,div_one,←div_div,←main_ratio]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
  ring
theorem regular_denominator {q x:ℂ} (nq:q≠0) (uq:‖q‖≤1) {xs:Layers}
    (shell:∀r∈xs,1/2≤‖r.2‖ ∧ ‖r.2‖≤2) (j:ℕ) (hx:‖x‖<1/2) :
    innerFactor q x j xs*middle x ((j:ℤ)+1) xs≠0 := by
  have alive := (inner_units nq uq shell 0 j hx).1
  rw [main_num] at alive
  apply mul_ne_zero (left_ne_zero_of_mul alive)
  apply List.prod_ne_zero
  intro eq
  obtain ⟨r,mem,zero⟩ := List.mem_map.mp eq
  by_cases layer:r.1=(j:ℤ)+1
  · simp only [ite_eq_left layer] at zero
    have nr : r.2≠0 := norm_pos_iff.mp (by linarith [(shell _ mem).1])
    have id := (div_eq_iff nr).mp (sub_eq_zero.mp zero).symm
    rw [one_mul] at id
    exact (not_lt_of_ge (shell _ mem).1) (id ▸ hx)
  · simp [layer] at zero
end XXZ.FusionPhysicalInnerComparison
