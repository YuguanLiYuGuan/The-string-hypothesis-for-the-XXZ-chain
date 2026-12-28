import XXZ.BetheSectorCommute

/-! Adjacent physical sites in the double row, finite.tex §Degree.
The first identity is adapted from ../lean/XXZ/BetheTransferSitePermutation.lean.
The relabeling calculation follows FcGate.lean. Inserting the physical
swap turns a change of the site list into a change of shifts on a fixed list.
The last site in our list is the one where the two passes meet. -/

noncomputable section
open Complex
namespace XXZ.Bethe

variable {I : Type*} [DecidableEq I]

private theorem swap_pair_word {G : Type*} [Monoid G] (A B C D U r : G)
    (go : A*(B*r)=r*(B*A)) (back : D*(C*r)=r*(C*D)) (mid : Commute U r) :
    (A*((B*(U*D))*C))*r=r*(B*((A*(U*C))*D)) := by
  have go' (x : G) : A*(B*(r*x))=r*(B*(A*x)) := by
    simpa only [mul_assoc] using congrArg (· * x) go
  simp only [mul_assoc]
  rw [back]
  have move (x : G) : U*(r*x)=r*(U*x) := by
    simpa only [mul_assoc] using congrArg (· * x) mid.eq
  rw [move,go']

private theorem swap_dressed {G : Type*} [Monoid G] (A U C V R : G)
    (ac : Commute A R) (cc : Commute C R) (h : U*R=R*V) :
    (A*(U*C))*R=R*(A*(V*C)) := by
  have move {a b c d : G} (e : a*b=c*d) (x : G) : a*(b*x)=c*(d*x) := by
    simpa only [mul_assoc] using congrArg (· * x) e
  simp only [mul_assoc]
  rw [cc.eq,move h,move ac.eq]

private theorem site_prepended (a j : I) (η u : ℂ) (δ : I → ℂ) (l : List I) :
    doubleRowOp a η δ (j::l) u =
      spinR a j η (u-δ j) * (doubleRowOp a η δ l u * spinR a j η (u+δ j)) := rfl

/-- The intertwiner passes through the interior and both visits to the two
sites. Earlier physical sites have disjoint support from the intertwiner. -/
theorem doubleRow_adjacent_site_intertwiner {a j k : I} (aj : a≠j) (ak : a≠k) (jk : j≠k)
    {η : ℂ} (hη : sinh η≠0) (δ : I → ℂ) (pre tail : List I)
    (jp : j ∉ pre) (kp : k ∉ pre) (jt : j ∉ tail) (kt : k ∉ tail) (u : ℂ) :
    doubleRowOp a η δ (pre ++ j::k::tail) u * spinR j k η (δ j-δ k) =
      spinR j k η (δ j-δ k) * doubleRowOp a η δ (pre ++ k::j::tail) u := by
  induction pre with
  | nil =>
    simp only [List.nil_append,site_prepended]
    apply swap_pair_word
    · have h := spinR_yangBaxter aj ak jk hη (u-δ k) (δ j-δ k)
      simpa only [show (u-δ k)-(δ j-δ k)=u-δ j by ring] using h
    · have h := spinR_yangBaxter ak aj jk.symm hη (u+δ j) (δ j-δ k)
      rw [spinR_symm k j] at h
      simpa only [show (u+δ j)-(δ j-δ k)=u+δ k by ring] using h
    · exact doubleRowOp_disjoint aj ak tail jt kt δ η u _
  | cons b bs ih =>
    obtain ⟨bj,jp⟩ : j≠b ∧ j ∉ bs := by simpa using jp
    obtain ⟨bk,kp⟩ : k≠b ∧ k ∉ bs := by simpa using kp
    simp only [List.cons_append,site_prepended a b]
    exact swap_dressed _ _ _ _ _ (spinR_disjoint aj ak bj.symm bk.symm _ _ _)
      (spinR_disjoint aj ak bj.symm bk.symm _ _ _) (ih jp kp)

theorem swapSpin_localR (a b i j : I) (η u : ℂ) (w : SpinAmplitudes I) :
    swapSpin a b (localR i j η u w) =
      localR (Equiv.swap a b i) (Equiv.swap a b j) η u (swapSpin a b w) := by
  let e := Equiv.swap a b
  have he : (e.trans (Equiv.swap i j)).trans e = Equiv.swap (e i) (e j) := by
    simpa [e] using (Equiv.symm_trans_swap_trans i j e)
  funext x
  simp only [localR,swapSpin,Function.comp_apply]
  split_ifs
  · rfl
  · congr 1
    apply congrArg w
    funext k
    apply congrArg x
    have h := Equiv.congr_fun he (e k)
    simpa [e] using h


private theorem endCons (a i : I) (η u : ℂ) (δ : I → ℂ)
    (sites : List I) (w : SpinAmplitudes I) :
    doubleRowOp a η δ (i::sites) u w =
      localR a i η (u-δ i) (doubleRowOp a η δ sites u (localR a i η (u+δ i) w)) := rfl

private theorem swap_double_row (j k a : I) (η u : ℂ) (δ : I → ℂ)
    (sites : List I) (w : SpinAmplitudes I) :
    swapSpin j k (doubleRowOp a η δ sites u w) =
      doubleRowOp (Equiv.swap j k a) η (δ ∘ Equiv.swap j k)
        (sites.map (Equiv.swap j k)) u (swapSpin j k w) := by
  induction sites generalizing w with
  | nil => rfl
  | cons i sites ih =>
    simp only [endCons, List.map_cons,
      Function.comp_apply, Equiv.swap_apply_self, swapSpin_localR, ih]

private theorem fixed_sites {j k : I} {s : List I} (hj : j ∉ s) (hk : k ∉ s) :
    s.map (Equiv.swap j k) = s := by
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro i hi
  exact Equiv.swap_apply_of_ne_of_ne (fun e => hj (e ▸ hi)) (fun e => hk (e ▸ hi))

/-- The checked six-vertex matrix before normalization by its
parallel-spin entry. Multiplication of operators means composition. -/
def rawChecked (j k : I) (η v : ℂ) : Module.End ℂ (SpinAmplitudes I) where
  toFun w := localR j k η v (swapSpin j k w)
  map_add' w z := by
    funext x
    by_cases h : x j=x k <;> simp [localR,swapSpin,h,mul_add]
    ring
  map_smul' c w := by
    funext x
    by_cases h : x j=x k <;> simp [localR,swapSpin,h] <;> ring

theorem rawChecked_apply (j k : I) (η v : ℂ) (w : SpinAmplitudes I) :
    rawChecked j k η v w = localR j k η v (swapSpin j k w) := rfl

theorem rawChecked_entry (j k : I) (η v : ℂ) (w : SpinAmplitudes I) (x : I → Bool) :
    rawChecked j k η v w x =
      if x j = x k then sinh (v+η) / sinh η * w x
      else sinh v / sinh η * w (x ∘ Equiv.swap j k) + w x := by
  rw [rawChecked_apply, localR, swapSpin_twice]
  by_cases h : x j = x k
  · have e : x ∘ Equiv.swap j k = x := funext (Equiv.apply_swap_eq_self h)
    simp only [h, ite_true, swapSpin, e]
  · simp only [h, ite_false, swapSpin]

/-- The active exchange of shifts uses δ k − δ j. Both visits to the
pair are included, before taking the auxiliary trace. -/
theorem doubleRow_checked {a j k : I} (aj : a ≠ j) (ak : a ≠ k) (jk : j ≠ k)
    {η : ℂ} (hη : sinh η ≠ 0) (δ : I → ℂ) (pre tail : List I)
    (jp : j ∉ pre) (kp : k ∉ pre) (jt : j ∉ tail) (kt : k ∉ tail) (u : ℂ)
    (w : SpinAmplitudes I) :
    doubleRowOp a η (δ ∘ Equiv.swap j k) (pre ++ j::k::tail) u
        (rawChecked j k η (δ k - δ j) w) =
      rawChecked j k η (δ k - δ j) (doubleRowOp a η δ (pre ++ j::k::tail) u w) := by
  have e := congrFun (doubleRow_adjacent_site_intertwiner aj ak jk hη
    (δ ∘ Equiv.swap j k) pre tail jp kp jt kt u) (swapSpin j k w)
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    spinR] at e
  rw [rawChecked_apply, rawChecked_apply, swap_double_row,
    Equiv.swap_apply_of_ne_of_ne aj ak, List.map_append, List.map_cons, List.map_cons,
    fixed_sites jp kp, fixed_sites jt kt, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact e

/-- The two R factors at the innermost site commute. Changing the
sign of just that shift leaves the full row unchanged. -/
theorem doubleRow_last_sign (a j : I) (η u : ℂ) {δ δ' : I → ℂ}
    (pre : List I) (h : ∀ i ∈ pre, δ' i = δ i) (hj : δ' j = -δ j) :
    doubleRowOp a η δ' (pre ++ [j]) u = doubleRowOp a η δ (pre ++ [j]) u := by
  induction pre with
  | nil =>
    simp only [List.nil_append, site_prepended, hj, sub_neg_eq_add, ← sub_eq_add_neg]
    exact (spinR_commute a j η (u+δ j) (u-δ j)).eq
  | cons i pre ih =>
    rw [List.cons_append, site_prepended, site_prepended, h i (by simp),
      ih (fun k hk => h k (List.mem_cons_of_mem i hk))]

end XXZ.Bethe
