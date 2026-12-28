import XXZ.Step37Transfer
import XXZ.Step37Wedge
import XXZ.BetheInhomogeneousTransfer

/-! The double row at zero shifts in the configuration basis.

The path identity below is taken from the earlier TransferBraidedRow file.
We identify the auxiliary site with 0 and the physical sites with 1, …, L.
This gives an equality in the same sector basis, for all complex parameters.
Scaling all three weights by r contributes one factor r at each of the 2L vertices. -/

noncomputable section
namespace XXZ.Bethe

variable {I : Type*} [DecidableEq I]

/-- Successive bonds on the path starting at the auxiliary site. -/
def pathGateList {G : Type*} (g : I → I → G) : I → List I → List G
  | _, [] => []
  | a,b::bs => g a b :: pathGateList g b bs

omit [DecidableEq I] in
theorem pathGateList_ofFn {G : Type*} (g : I → I → G) {n : ℕ} (f : Fin (n+1) → I) :
    pathGateList g (f 0) (List.ofFn fun i : Fin n => f i.succ) =
      List.ofFn (fun j : Fin n => g (f j.castSucc) (f j.succ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    simp only [pathGateList,List.cons.injEq]
    exact ⟨rfl,ih (fun i => f i.succ)⟩

/-- Product in the order of the path followed by its reverse. -/
def braidedRow {G : Type*} [Monoid G] (g : I → I → G) (a : I) (bs : List I) : G :=
  (pathGateList g a bs).prod * (pathGateList g a bs).reverse.prod

omit [DecidableEq I] in
theorem braidedRow_cons {G : Type*} [Monoid G] (g : I → I → G) (a b : I) (bs : List I) :
    braidedRow g a (b::bs) = g a b * braidedRow g b bs * g a b := by
  simp [braidedRow,pathGateList,mul_assoc]

private theorem swap_local_gate (a b i j : I) (η u : ℂ) (w : SpinAmplitudes I) :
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

private theorem swap_spin_row (a b c : I) (η u : ℂ) (bs : List I) (w : SpinAmplitudes I) :
    swapSpin a b (spinRow c η bs u w) =
      spinRow (Equiv.swap a b c) η (bs.map (Equiv.swap a b)) u (swapSpin a b w) := by
  induction bs generalizing w with
  | nil => rfl
  | cons j js ih => simp only [spinRow,List.map_cons,swap_local_gate,ih]

/-- Physical additive six-vertex weights equal a product of checked gates on
the path. The hypothesis identifies each checked gate as a checked R matrix. -/
theorem spinRow_eq_braidedRow (η u : ℂ) (g : I → I → Function.End (SpinAmplitudes I))
    (hg : ∀ a b w, g a b w=swapSpin a b (localR a b η u w))
    (a : I) (bs : List I) (distinct : (a::bs).Nodup) (w : SpinAmplitudes I) :
    spinRow a η bs u w = braidedRow g a bs w := by
  induction bs generalizing a w with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨ha,ds⟩ := List.nodup_cons.mp distinct
    have hb := (List.nodup_cons.mp ds).1
    have ma : bs.map (Equiv.swap a b)=bs := by
      apply Eq.trans _ (List.map_id bs)
      exact List.map_congr_left fun j hj =>
        Equiv.swap_apply_of_ne_of_ne (fun h => ha (List.mem_cons_of_mem b (h ▸ hj)))
          (fun h => hb (h ▸ hj))
    have same (v : SpinAmplitudes I) :
        swapSpin a b (spinRow a η bs u v) = spinRow b η bs u (swapSpin a b v) := by
      rw [swap_spin_row,ma,Equiv.swap_apply_left]
    have rev (v : SpinAmplitudes I) : g a b (swapSpin a b v)=localR a b η u v := by
      rw [hg,swap_local_gate,Equiv.swap_apply_left,Equiv.swap_apply_right,swapSpin_twice]
      exact congrFun (spinR_symm b a η u) v
    change localR a b η u (spinRow a η bs u (localR a b η u w)) = _
    rw [← rev,same,←hg,ih b ds,braidedRow_cons]
    rfl


end XXZ.Bethe

namespace XXZ.Step37

open Bethe
variable {L M : ℕ} {R : Type*} [CommRing R]

private theorem fc_gate_scale (r a b c : R) (j : Fin L) :
    gate (r*a) (r*b) (r*c) j = r • gate a b c j := by
  ext S T
  rw [tr_gate_apply, Matrix.smul_apply, tr_gate_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem fc_row_scale (r a b c : R) :
    row (L := L) (r*a) (r*b) (r*c) = r^L • row a b c := by
  have h (l : List (Fin L)) :
      (l.map (gate (r*a) (r*b) (r*c))).prod =
        r^l.length • (l.map (gate a b c)).prod := by
    induction l with
    | nil => simp
    | cons j js ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        fc_gate_scale, ih, smul_mul_assoc, mul_smul_comm, smul_smul,
        List.length_cons, pow_succ']
  rw [wdg_row_eq, wdg_row_eq, h, List.length_finRange]

/-- The two sweeps contain exactly 2L gates, including the repeated gate at the turn. -/
theorem transfer_scale (r a b c : R) :
    (transfer (r*a) (r*b) (r*c) : Matrix (Sector L M) (Sector L M) R) =
      r^(2*L) • transfer a b c := by
  have h : doubleRow (L := L) (r*a) (r*b) (r*c) = r^(2*L) • doubleRow a b c := by
    unfold doubleRow
    rw [fc_row_scale, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      two_mul, pow_add]
  ext s t
  rw [tr_transfer_apply, h, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, tr_transfer_apply, smul_add]

/-- Boolean spins in the coordinates used by the original partial trace. -/
private def fcBits (S : Conf L) (i : Option (Fin L)) : Bool :=
  decide ((finSuccEquiv L).symm i ∈ S)

private theorem fc_bits_injective : Function.Injective (fcBits (L := L)) := by
  intro S T h
  ext i
  simpa [fcBits] using congrFun h (finSuccEquiv L i)

private theorem fc_bits_swap (S : Conf L) (j : Fin L) :
    fcBits S ∘ Equiv.swap (finSuccEquiv L j.castSucc) (finSuccEquiv L j.succ) =
      fcBits (bondFlip j S) := by
  funext i
  obtain ⟨k, rfl⟩ := (finSuccEquiv L).surjective i
  simp only [Function.comp_apply, (finSuccEquiv L).injective.swap_apply, fcBits,
    Equiv.symm_apply_apply, mem_bondFlip]

private def fcLift (s : Sector L M) (b : Bool) : Conf L :=
  if b then insert 0 (lift s) else lift s

private theorem fc_bits_lift (s : Sector L M) (b : Bool) :
    fcBits (fcLift s b) = addAux b (sectorBits s) := by
  funext i
  cases i <;> cases b <;>
    simp [fcBits, fcLift, addAux, sectorBits, tr_zero_notMem_lift,
      tr_succ_mem_lift, Fin.succ_ne_zero]

private def fcPull (w : SpinAmplitudes (Option (Fin L))) (S : Conf L) : ℂ :=
  w (fcBits S)

private theorem fc_pull_basis (s : Sector L M) (b : Bool) :
    fcPull (auxKet b (basisAmplitude s)) = Pi.single (fcLift s b) 1 := by
  funext S
  have h : fcBits S none = b ∧ fcBits S ∘ some = sectorBits s ↔ S = fcLift s b := by
    constructor
    · rintro ⟨h₀, h₁⟩
      apply fc_bits_injective
      rw [fc_bits_lift]
      funext i
      cases i with
      | none => exact h₀
      | some k => exact congrFun h₁ k
    · rintro rfl
      rw [fc_bits_lift]
      exact ⟨rfl,rfl⟩
  simp only [fcPull, auxKet, basisAmplitude, Pi.single_apply, ← ite_and, h]

private def fcChecked (η u : ℂ) (i j : Option (Fin L)) :
    Function.End (SpinAmplitudes (Option (Fin L))) :=
  fun w => swapSpin i j (localR i j η u w)

private theorem fc_pull_gate (η u : ℂ) (j : Fin L) (w : SpinAmplitudes (Option (Fin L))) :
    (gate (Complex.sinh (u+η) / Complex.sinh η) (Complex.sinh u / Complex.sinh η) 1 j).mulVec
      (fcPull w) =
      fcPull (fcChecked η u (finSuccEquiv L j.castSucc) (finSuccEquiv L j.succ) w) := by
  funext S
  let i := finSuccEquiv L j.castSucc
  let k := finSuccEquiv L j.succ
  have he : fcBits S k = fcBits S i ↔ (j.castSucc ∈ S ↔ j.succ ∈ S) := by
    simp [i, k, fcBits, iff_comm]
  have h₂ : (fcBits S ∘ Equiv.swap i k) ∘ Equiv.swap i k = fcBits S :=
    funext fun x => congrArg (fcBits S) (Equiv.swap_apply_self i k x)
  rw [wdg_gate_mulVec]
  change _ = localR i k η u w (fcBits S ∘ Equiv.swap i k)
  simp only [localR, swapSpin, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, he, h₂]
  rw [show fcBits S ∘ Equiv.swap i k = fcBits (bondFlip j S) from fc_bits_swap S j]
  split
  · next h => rw [(bondFlip_eq_self j S).mpr h]; rfl
  · simp [fcPull, add_comm]

private def fcBond (η u : ℂ) (j : Fin L) : Function.End (SpinAmplitudes (Option (Fin L))) :=
  fcChecked η u (finSuccEquiv L j.castSucc) (finSuccEquiv L j.succ)

private theorem fc_pull_list (η u : ℂ) (l : List (Fin L))
    (w : SpinAmplitudes (Option (Fin L))) :
    (l.map (gate (Complex.sinh (u+η) / Complex.sinh η)
      (Complex.sinh u / Complex.sinh η) 1)).prod.mulVec (fcPull w) =
      fcPull ((l.map (fcBond η u)).prod w) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, Matrix.one_mulVec]
    rfl
  | cons j js ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      ← Matrix.mulVec_mulVec, ih, fc_pull_gate]
    rfl

/-- The permutation in the forward sweep is cancelled by the reverse sweep. -/
private theorem fc_pull_doubleRow (η u : ℂ) (w : SpinAmplitudes (Option (Fin L))) :
    (doubleRow (L := L) (Complex.sinh (u+η) / Complex.sinh η)
      (Complex.sinh u / Complex.sinh η) 1).mulVec (fcPull w) =
      fcPull (spinRow none η ((List.ofFn (id : Fin L → Fin L)).map some) u w) := by
  let sites := List.ofFn (id : Fin L → Fin L)
  have ds : (none :: sites.map some).Nodup :=
    List.nodup_cons.mpr ⟨by simp,
      (List.nodup_ofFn.mpr Function.injective_id).map (Option.some_injective _)⟩
  have path : pathGateList (fcChecked η u) none (sites.map some) =
      (List.finRange L).map (fcBond η u) := by
    have e : (List.ofFn fun i : Fin L => finSuccEquiv L i.succ) = sites.map some := by
      simp [sites, List.map_ofFn]
    have h := pathGateList_ofFn (fcChecked η u) (finSuccEquiv L)
    rw [finSuccEquiv_zero, e, List.ofFn_eq_map] at h
    exact h
  rw [spinRow_eq_braidedRow η u (fcChecked η u) (fun _ _ _ => rfl) none _ ds,
    braidedRow, path, doubleRow, wdg_row_transpose, wdg_row_eq, ← Matrix.mulVec_mulVec,
    fc_pull_list, fc_pull_list, List.map_reverse]
  rfl

/-- Each auxiliary diagonal element is a matrix entry in the shifted sector basis. -/
private theorem fc_trace_entry (η u : ℂ) (s t : Sector L M) (b : Bool) :
    doubleRow (Complex.sinh (u+η) / Complex.sinh η) (Complex.sinh u / Complex.sinh η) 1
      (fcLift s b) (fcLift t b) =
      spinRow none η ((List.ofFn (id : Fin L → Fin L)).map some) u
        (auxKet b (basisAmplitude t)) (addAux b (sectorBits s)) := by
  have h := congrFun (fc_pull_doubleRow η u (auxKet b (basisAmplitude t))) (fcLift s b)
  rw [fc_pull_basis, Matrix.mulVec_single_one, Matrix.col_apply, fcPull, fc_bits_lift] at h
  exact h

/-- The configuration transfer matrix is the zero-shift transfer matrix, with
the same site order, no normalization of the auxiliary trace and no conjugation. -/
theorem transfer_eq_inhomogeneous (L M : ℕ) (η u : ℂ) :
    transfer (Complex.sinh (u+η) / Complex.sinh η) (Complex.sinh u / Complex.sinh η) 1 =
      Bethe.inhomogeneousSectorTransfer L M η 0 u := by
  have aux : Option.elim' (0 : ℂ) (0 : Fin L → ℂ) = 0 := by funext j; cases j <;> rfl
  ext s t
  simp only [tr_transfer_apply, inhomogeneousSectorTransfer, aux, partialTrace,
    inhomogeneousSpinRow_zero]
  exact congrArg₂ (· + ·) (fc_trace_entry η u s t false) (fc_trace_entry η u s t true)

end XXZ.Step37
