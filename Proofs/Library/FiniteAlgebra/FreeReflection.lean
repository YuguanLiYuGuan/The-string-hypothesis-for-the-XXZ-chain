import XXZ.PhaseThreeFreeSemi
section
-- PhaseThreeFreeReflectAdjoint

/-! Step 60 free point §4. The adjoint reverses the two visits
to each site. At imaginary shifts this is the same as changing
every shift to its opposite. The spectral parameter remains free. -/
noncomputable section
open Matrix Complex Finset
open scoped ComplexConjugate Matrix.Norms.Operator
namespace XXZ.Step60.Free.Reflection
open Bethe

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem conj_weight (η x : ℂ) :
    conj (sinh x / sinh η) = sinh (-conj x) / sinh (-conj η) := by
  rw [map_div₀,sinh_neg,sinh_neg,sinh_conj,sinh_conj,neg_div_neg_eq]

theorem local_adjoint (a b : I) (η u : ℂ) (v w : SpinAmplitudes I) :
    (∑ x, conj (localR a b η u v x) * w x) =
      ∑ x, conj (v x) * localR a b (-conj η) (-conj u) w x := by
  let e : Equiv.Perm (I → Bool) :=
    ⟨fun x => x ∘ Equiv.swap a b,fun x => x ∘ Equiv.swap a b,
      fun x => funext fun j => congrArg x (Equiv.swap_apply_self a b j),
      fun x => funext fun j => congrArg x (Equiv.swap_apply_self a b j)⟩
  let d := fun x : I → Bool => if x a = x b then sinh (u+η)/sinh η else sinh u/sinh η
  let f := fun x : I → Bool => conj (d x)*conj (v x)*w x
  let g := fun x : I → Bool => if x a = x b then 0 else conj (v x)*w (e x)
  have h₁ (x) : conj (localR a b η u v x)*w x = f x + g (e x) := by
    have he : e (e x) = x := funext fun j => congrArg x (Equiv.swap_apply_self a b j)
    have h : e x a = e x b ↔ x a = x b := by
      simp [e,eq_comm]
    simp only [localR,f,g,d,h,he,show swapSpin a b v x = v (e x) from rfl]
    split <;> simp [add_mul]
  have h₂ (x) : conj (v x)*localR a b (-conj η) (-conj u) w x = f x + g x := by
    simp only [localR,f,g,d,show swapSpin a b w x = w (e x) from rfl]
    split <;> rw [conj_weight]
    · rw [map_add,neg_add];ring
    ring
  simp only [h₁,h₂,Finset.sum_add_distrib,Equiv.sum_comp e g]

theorem row_adjoint (a : I) (η : ℂ) (θ : I → ℂ) (l : List I) (u : ℂ)
    (v w : SpinAmplitudes I) :
    (∑ x, conj (inhomogeneousSpinRow a η θ l u v x) * w x) =
      ∑ x, conj (v x) * inhomogeneousSpinRow a (-conj η)
        (fun j => conj (θ j)) l (-conj u) w x := by
  induction l generalizing v w with
  | nil => rfl
  | cons j l ih =>
    simp only [inhomogeneousSpinRow]
    rw [local_adjoint,ih,local_adjoint,map_add,map_sub,neg_sub,neg_add]
    rw [show conj (θ j)-conj u = -conj u + conj (θ j) by ring]
    simp only [sub_eq_add_neg]

variable {L M : ℕ}

private theorem aux_basis (b : Bool) (s : Sector L M) :
    auxKet b (basisAmplitude s) =
      fun x => if x = addAux b (sectorBits s) then 1 else 0 := by
  funext x
  by_cases h : x = addAux b (sectorBits s)
  · subst x
    simp [auxKet,basisAmplitude,addAux,Function.comp_def]
  rw [ite_eq_right h]
  unfold auxKet basisAmplitude
  split_ifs with hn he
  · apply False.elim
    apply h
    funext j
    cases j with
    | none => exact hn
    | some j => exact congrFun he j
  all_goals rfl

theorem transfer_adjoint (η : ℂ) (θ : Fin L → ℂ) (u : ℂ) :
    (inhomogeneousSectorTransfer L M η θ u)ᴴ =
      inhomogeneousSectorTransfer L M (-conj η) (fun j => conj (θ j)) (-conj u) := by
  have e : (fun j => conj (Option.elim' 0 θ j)) =
      Option.elim' 0 (fun j => conj (θ j)) := by
    funext j
    cases j <;> simp
  ext s r
  let l := (List.ofFn (id : Fin L → Fin L)).map some
  have he (b) := row_adjoint none η (Option.elim' 0 θ) l u
    (auxKet b (basisAmplitude s)) (auxKet b (basisAmplitude r))
  rw [Matrix.conjTranspose_apply]
  simp only [inhomogeneousSectorTransfer,partialTrace,star_add]
  have h (b) := he b
  simp only [e,aux_basis,apply_ite conj,map_zero,map_one,mul_ite,mul_one,mul_zero,ite_mul,one_mul,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  simp only [aux_basis]
  exact congrArg₂ (· + ·) (h false) (h true)

end XXZ.Step60.Free.Reflection
end
end
section
-- PhaseThreeFreeReflectSemi

/-! The site intertwiner is close to the identity, hence its
sesquilinear form is nonzero on every nonzero vector. This
suffices to exclude a Jordan block at zero. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate Matrix.Norms.Operator
namespace XXZ.Step60.Free.Reflection
open Bethe
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Separates (Y : Matrix ι ι ℂ) := ∀ v : ι → ℂ, star v ⬝ᵥ (Y *ᵥ v) = 0 → v = 0

open scoped ComplexOrder in
theorem near_identity : ∀ᶠ Y in 𝓝 (1 : Matrix ι ι ℂ), Separates Y := by
  let f := fun x : Matrix ι ι ℂ × (ι → ℂ) => star x.2 ⬝ᵥ (x.1 *ᵥ x.2)
  have hc : Continuous f :=
    continuous_snd.star.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have h : ∀ᶠ Y in 𝓝 (1 : Matrix ι ι ℂ), ∀ v ∈ Metric.sphere (0 : ι → ℂ) 1,
      star v ⬝ᵥ (Y *ᵥ v) ≠ 0 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have hn : v ≠ 0 := by intro he; simp [he] at hv
    have he : f (1,v) ≠ 0 := by
      unfold f
      rw [one_mulVec]
      exact mt dotProduct_star_self_eq_zero.mp hn
    exact hc.continuousAt.eventually_ne he
  filter_upwards [h] with Y hY v hv
  by_contra hn
  let c : ℂ := ((‖v‖:ℝ)⁻¹ : ℝ)
  have hs : c • v ∈ Metric.sphere (0 : ι → ℂ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul]
    simp [c,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  apply hY _ hs
  rw [star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,hv,smul_zero,smul_zero]

omit [DecidableEq ι] in
theorem atZero_of_intertwiner {A B Y : Matrix ι ι ℂ} (hy : Separates Y)
    (he : Y * B = Aᴴ * Y) (hc : A * B = B * A) : Compression.AtZero A := by
  have hp (v w : ι → ℂ) :
      star v ⬝ᵥ (Y *ᵥ (B *ᵥ w)) = star (A *ᵥ v) ⬝ᵥ (Y *ᵥ w) := by
    rw [mulVec_mulVec,he,←mulVec_mulVec,star_mulVec,dotProduct_mulVec]
  intro v hv
  have h₁ : B *ᵥ (A *ᵥ v) = 0 := by
    apply hy
    rw [hp,mulVec_mulVec _ A B,hc,←mulVec_mulVec,hv,mulVec_zero,star_zero,zero_dotProduct]
  apply hy
  rw [←hp,h₁,mulVec_zero,dotProduct_zero]

omit [DecidableEq ι] in
theorem scaled {A : Matrix ι ι ℂ} (s : ℂ) (h : Compression.AtZero A) :
    Compression.AtZero (s • A) := by
  intro x hx
  by_cases hs : s = 0
  · rw [hs,zero_smul,zero_mulVec]
  rw [smul_mulVec,smul_mulVec,mulVec_smul] at hx
  rw [smul_mulVec,h x (smul_eq_zero.mp ((smul_eq_zero.mp hx).resolve_left hs) |>.resolve_left hs),
    smul_zero]

theorem transfer_zero {L M : ℕ} {η : ℂ} {θ : Fin L → ℂ}
    (he : conj η = -η) (hn : sinh η ≠ 0)
    (ht : ∀ j, conj (θ j) = -θ j) {Y : Matrix (Sector L M) (Sector L M) ℂ}
    (hy : Separates Y)
    (hi : ∀ u, inhomogeneousSectorTransfer L M η (-θ) u * Y =
      Y * inhomogeneousSectorTransfer L M η θ u) (u : ℂ) :
    Compression.AtZero (inhomogeneousSectorTransfer L M η θ u) := by
  apply atZero_of_intertwiner (B:=inhomogeneousSectorTransfer L M η θ (-conj u)) hy
  · rw [transfer_adjoint,he,neg_neg,show (fun j => conj (θ j)) = -θ from funext ht,hi]
  exact (inhomogeneousSectorTransfer_commute L M η hn θ u (-conj u)).eq

end XXZ.Step60.Free.Reflection
end
end
section
-- PhaseThreeFreeReflectSign

/-! Step 60 free point §4. Upgrade the permutation and sign change
proofs of FcSitesPermute to an intertwining matrix for all u,
continuous at the homogeneous point and equal to the identity there. -/
noncomputable section
open Matrix Complex Filter Equiv
open scoped Topology ComplexConjugate Matrix.Norms.Operator
namespace XXZ.Step60.Free.Reflection
open Bethe
variable {L : ℕ} {η : ℂ}

abbrev Shifts (L : ℕ) := Fin L → ℂ

def Intertwines (M : ℕ) (η : ℂ) (d e : Shifts L → Shifts L) :=
  ∃ U : Shifts L → Matrix (Sector L M) (Sector L M) ℂ, ContinuousAt U 0 ∧ U 0 = 1 ∧
    ∀ x u, inhomogeneousSectorTransfer L M η (e x) u * U x =
      U x * inhomogeneousSectorTransfer L M η (d x) u

theorem Intertwines.trans {M : ℕ} {d e f : Shifts L → Shifts L}
    (h : Intertwines M η d e) (h' : Intertwines M η e f) : Intertwines M η d f := by
  obtain ⟨U,hU,h₀,he⟩ := h
  obtain ⟨V,hV,h₁,hf⟩ := h'
  refine ⟨fun x => V x * U x,hV.mul hU,by simp [h₀,h₁],fun x u => ?_⟩
  rw [←Matrix.mul_assoc,hf,Matrix.mul_assoc,he,Matrix.mul_assoc]

theorem permute (M : ℕ) (he : sinh η ≠ 0)
    (p : Equiv.Perm (Fin L)) (d : Shifts L → Shifts L)
    (hd : ContinuousAt d 0) (h0 : d 0 = 0) : Intertwines M η d (fun x => d x ∘ p) := by
  cases L with
  | zero =>
    refine ⟨fun _ => 1,continuousAt_const,rfl,fun x u => ?_⟩
    simp only [show d x ∘ p = d x from funext fun j => Fin.elim0 j,Matrix.mul_one,Matrix.one_mul]
  | succ n =>
    have hp : p ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hp using Submonoid.closure_induction generalizing d with
    | one => exact ⟨fun _ => 1,continuousAt_const,rfl,fun _ _ => by simp⟩
    | mul a b _ _ ha hb =>
      have hc : ContinuousAt (fun x => d x ∘ a) 0 :=
        continuousAt_pi.mpr (fun i => (continuous_apply _).continuousAt.comp hd)
      exact (ha d hd h0).trans (hb _ hc (by rw [h0];rfl))
    | mem p hp =>
      obtain ⟨i,rfl⟩ := hp
      let v := fun x => d x i.succ - d x i.castSucc
      have hv : ContinuousAt v 0 :=
        ((continuous_apply _).continuousAt.comp hd).sub ((continuous_apply _).continuousAt.comp hd)
      have hz : v 0 = 0 := by simp [v,h0]
      have hc : ContinuousAt (checkedR M i.castSucc i.succ η) 0 :=
        (checkedR_analyticAt M _ _ he (v:=id) analyticAt_id rfl).continuousAt
      exact ⟨fun x => checkedR M i.castSucc i.succ η (v x),hc.comp_of_eq hv hz,
        by simp only [hz,checkedR_zero _ _ _ he],
        fun x u => inhomogeneousSectorTransfer_adjacent M (j:=i.castSucc) (k:=i.succ)
          rfl he (d x) u⟩

theorem sign (M : ℕ) (he : sinh η ≠ 0) (d : Shifts L → Shifts L)
    (hd : ContinuousAt d 0) (h0 : d 0 = 0) (j : Fin L) :
    Intertwines M η d (fun x => Function.update (d x) j (-d x j)) := by
  cases L with
  | zero => exact Fin.elim0 j
  | succ n =>
    let p := Equiv.swap (Fin.last n) j
    let e := fun x => Function.update (d x) j (-d x j)
    have hp : p (Fin.last n) = j := Equiv.swap_apply_left _ _
    have hh (x) : e x ∘ p = Function.update (d x ∘ p) (Fin.last n) (-(d x ∘ p) (Fin.last n)) := by
      funext i
      by_cases hi : i = Fin.last n
      · simp [e,hi,hp]
      have h' : p i ≠ j := by rw [← hp]; exact p.injective.ne hi
      simp [Function.update_of_ne hi,e,Function.update_of_ne h']
    have hc : ContinuousAt (fun x => e x ∘ p) 0 := by
      apply continuousAt_pi.mpr
      intro i
      by_cases h : p i = j
      · simp only [Function.comp_apply,h,e,Function.update_self]
        exact ((continuous_apply j).continuousAt.comp hd).neg
      simp only [Function.comp_apply,e,Function.update_of_ne h]
      exact (continuous_apply _).continuousAt.comp hd
    have hz : e 0 ∘ p = 0 := by
      simp [hh,h0]
    have hmid : Intertwines M η (fun x => d x ∘ p) (fun x => e x ∘ p) := by
      refine ⟨fun _ => 1,continuousAt_const,rfl,fun x u => ?_⟩
      simp only [hh,inhomogeneousSectorTransfer_last_sign M (Fin.last n) rfl,Matrix.mul_one,Matrix.one_mul]
    have h := ((permute M he p d hd h0).trans hmid).trans (permute M he p _ hc hz)
    have heq : (fun x => (e x ∘ p) ∘ p) = e :=
      funext fun x => funext fun i => congrArg (e x) (Equiv.swap_apply_self _ _ i)
    rw [heq] at h
    exact h

theorem negate (L M : ℕ) (he : sinh η ≠ 0) :
    Intertwines M η (L:=L) id (fun x => -x) := by
  let d := fun (s : Finset (Fin L)) (x : Shifts L) (j : Fin L) => if j ∈ s then -x j else x j
  have hd (s) : Intertwines M η id (d s) := by
    induction s using Finset.induction_on with
    | empty =>
      have h : d ∅ = id := by funext x j; simp [d]
      rw [h]
      exact ⟨fun _ => 1,continuousAt_const,rfl,fun _ _ => by simp⟩
    | @insert i s hi ih =>
      have hc : ContinuousAt (d s) 0 := by
        apply continuousAt_pi.mpr
        intro j
        by_cases hj : j ∈ s <;> simp only [d,hj,ite_true,ite_false]
        · exact (continuous_apply _).continuousAt.neg
        exact (continuous_apply _).continuousAt
      have h : d (insert i s) = fun x => Function.update (d s x) i (-d s x i) := by
        funext x j
        by_cases hj : j = i
        · simp [d,hj,hi]
        simp [d,hj]
      rw [h]
      exact ih.trans (sign M he _ hc (by funext j; simp [d]) i)
  have h : d Finset.univ = fun x => -x := by funext x j; simp [d]
  rw [←h]
  exact hd _

theorem imaginary (L M : ℕ) (hn : sinh η ≠ 0) (he : conj η = -η) :
    ∀ᶠ θ in 𝓝 (0 : Shifts L), (∀ j, conj (θ j) = -θ j) →
      ∀ u, Compression.AtZero (inhomogeneousSectorTransfer L M η θ u) := by
  obtain ⟨U,hU,h₀,hu⟩ := negate L M hn
  have ht := hU.tendsto
  rw [h₀] at ht
  filter_upwards [ht.eventually near_identity] with θ h hθ
  exact transfer_zero he hn hθ h (hu θ)

end XXZ.Step60.Free.Reflection
end
end
