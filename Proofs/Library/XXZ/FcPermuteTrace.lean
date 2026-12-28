import XXZ.FcPermuteRow

/-! Move the checked matrix through the auxiliary spin entry, hence
through the trace. Compare the auxiliary-spin restriction in
../lean/XXZ/BetheTransferSiteIdentities.lean. -/

noncomputable section
open Complex
namespace XXZ.Bethe

variable {I : Type*} [DecidableEq I]

private theorem some_swap (j k i : I) :
    Equiv.swap (some j) (some k) (some i) = some (Equiv.swap j k i) := by
  simp [Equiv.swap_apply_def, apply_ite some]

private theorem none_swap (j k : I) :
    Equiv.swap (some j) (some k) none = none :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

private theorem swap_auxKet (j k : I) (η v : ℂ) (s : Bool) (w : SpinAmplitudes I) :
    auxKet s (rawChecked j k η v w) =
      rawChecked (some j) (some k) η v (auxKet s w) := by
  funext x
  have e : (x ∘ Equiv.swap (some j) (some k)) ∘ some = (x ∘ some) ∘ Equiv.swap j k :=
    funext fun i => congrArg x (some_swap j k i)
  simp only [rawChecked_entry, auxKet, e, Function.comp_apply, none_swap]
  split_ifs <;> simp

private theorem swap_addAux (j k : I) (η v : ℂ) (s : Bool)
    (w : SpinAmplitudes (Option I)) (x : I → Bool) :
    rawChecked (some j) (some k) η v w (addAux s x) =
      rawChecked j k η v (fun y => w (addAux s y)) x := by
  have e : addAux s x ∘ Equiv.swap (some j) (some k) =
      addAux s (x ∘ Equiv.swap j k) := by
    funext i
    cases i <;> simp only [Function.comp_apply, none_swap, some_swap, addAux]
  rw [rawChecked_entry, rawChecked_entry, e]
  rfl

theorem rowEntry_checked {j k : I} (jk : j ≠ k) {η : ℂ} (hη : sinh η ≠ 0)
    (δ : I → ℂ) (pre tail : List I)
    (jp : j ∉ pre) (kp : k ∉ pre) (jt : j ∉ tail) (kt : k ∉ tail)
    (u : ℂ) (s t : Bool) (w : SpinAmplitudes I) :
    rowEntry η (δ ∘ Equiv.swap j k) (pre ++ j::k::tail) u s t
        (rawChecked j k η (δ k - δ j) w) =
      rawChecked j k η (δ k - δ j) (rowEntry η δ (pre ++ j::k::tail) u s t w) := by
  let d := Option.elim' (0 : ℂ) δ
  have ed : d ∘ Equiv.swap (some j) (some k) =
      Option.elim' 0 (δ ∘ Equiv.swap j k) := by
    funext i
    cases i <;> simp only [Function.comp_apply, d, none_swap, some_swap,
      Option.elim'_none, Option.elim'_some]
  have h := doubleRow_checked (a := none) (j := some j) (k := some k)
    (by simp) (by simp) (by simpa using jk) hη d (pre.map some) (tail.map some)
    (by simpa using jp) (by simpa using kp) (by simpa using jt) (by simpa using kt) u
    (auxKet t w)
  rw [ed] at h
  funext x
  have hx := congrFun h (addAux s x)
  rw [swap_addAux] at hx
  rw [rowEntry_apply, swap_auxKet]
  simp only [List.map_append, List.map_cons, d, Option.elim'_some, doubleRowOp] at hx ⊢
  refine hx.trans ?_
  apply congrArg (fun z => rawChecked j k η (δ k - δ j) z x)
  funext y
  rw [rowEntry_apply, List.map_append, List.map_cons, List.map_cons]

theorem rowTrace_checked {j k : I} (jk : j ≠ k) {η : ℂ} (hη : sinh η ≠ 0)
    (δ : I → ℂ) (pre tail : List I)
    (jp : j ∉ pre) (kp : k ∉ pre) (jt : j ∉ tail) (kt : k ∉ tail)
    (u : ℂ) (w : SpinAmplitudes I) :
    rowTrace η (δ ∘ Equiv.swap j k) (pre ++ j::k::tail) u
        (rawChecked j k η (δ k - δ j) w) =
      rawChecked j k η (δ k - δ j) (rowTrace η δ (pre ++ j::k::tail) u w) := by
  simp only [rowTrace, LinearMap.add_apply, map_add,
    rowEntry_checked jk hη δ pre tail jp kp jt kt]

theorem rowTrace_last_sign (j : I) (η u : ℂ) {δ δ' : I → ℂ}
    (pre : List I) (h : ∀ i ∈ pre, δ' i = δ i) (hj : δ' j = -δ j) :
    rowTrace η δ' (pre ++ [j]) u = rowTrace η δ (pre ++ [j]) u := by
  have he := doubleRow_last_sign none (some j) η u (δ := Option.elim' 0 δ)
    (δ' := Option.elim' 0 δ') (pre.map some) (by
      intro i hi
      obtain ⟨i,hip,rfl⟩ := List.mem_map.mp hi
      exact h i hip) hj
  apply LinearMap.ext
  intro w
  funext x
  simp only [rowTrace_apply, List.map_append, List.map_cons, List.map_nil, partialTrace]
  exact congrArg (fun (F : Function.End (SpinAmplitudes (Option I))) =>
    F (auxKet false w) (addAux false x) + F (auxKet true w) (addAux true x)) he

end XXZ.Bethe
