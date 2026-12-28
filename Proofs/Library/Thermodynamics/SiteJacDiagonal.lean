import XXZ.PhaseFourSiteJacEstimates

/-! Shifted separations in assumption 2 of step 68, §3. Only
the designated neighbour is excluded. No lower bound on a gap
is used to obtain the polynomial estimates of the transformed rows. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step70.Volume.Window
open Step68.Shift
variable {n q b p a N : ℕ} {w : Window n q b p a} {l B K : ℝ}
  {M : Matrix (Fin (2*q)) (Fin (2*q)) ℂ}
  {I : Type} [DecidableEq I] [Fintype I] {d : I → ℕ}

def adjacent (x : Mark d) (e : Bool) (y : Mark d) : Prop :=
  x.1=y.1 ∧ (if e then x.2.val+1=y.2.val else y.2.val+1=x.2.val)

namespace Arrangement
variable (A : w.Arrangement d)

structure Shifted (A : w.Arrangement d) (K : ℝ) : Prop where
  omitted : ∀ i e j, K⁻¹ ≤ ‖z w.η (w.v i) e-w.r j‖
  selected : ∀ (x : Mark d) e (y : Mark d), x≠y → ¬adjacent x e y →
    K⁻¹ ≤ ‖z w.η (w.v (A.member x)) e-w.root (A.member y)‖

abbrev Nonzero (w : Window n q b p a) :=
  ∀ i e, Step68.Shift.U w.η w.v w.Q₀ i e ≠ 0

omit [DecidableEq I] [Fintype I] in
theorem left_only {g : Edge d} {x : Mark d} (h : adjacent (prev g) true x) : x=g.val := by
  refine mark_ext h.1.symm ?_
  have h₁ : g.val.2.val-1+1=x.2.val := h.2
  have := g.property
  omega

omit [DecidableEq I] [Fintype I] in
theorem right_only {g : Edge d} {x : Mark d} (h : adjacent g.val false x) : x=prev g := by
  refine mark_ext h.1.symm ?_
  have h₁ : x.2.val+1=g.val.2.val := h.2
  change x.2.val=g.val.2.val-1
  omega

omit [DecidableEq I] [Fintype I] in
theorem no_first (hd : ∀ i, 0<d i) {i : I} {x : Mark d} :
    ¬adjacent (front hd i) false x := by
  intro h
  exact Nat.succ_ne_zero x.2.val h.2

omit [DecidableEq I] [Fintype I] in
theorem no_last (hd : ∀ i, 0<d i) {i : I} {x : Mark d} :
    ¬adjacent (back hd i) true x := by
  intro h
  have hx : x.2.val<d i := by rw [show i=x.1 from h.1];exact x.2.isLt
  have h₁ : d i-1+1=x.2.val := h.2
  omega

namespace Shifted

omit [DecidableEq I] [Fintype I] in
theorem weaken {A : w.Arrangement d} {K' : ℝ} (s : A.Shifted K) (hk : 0 < K) (hh : K ≤ K') :
    A.Shifted K' := by
  have hi := inv_anti₀ hk hh
  exact ⟨fun i e j => hi.trans (s.omitted i e j),
    fun x e y hxy h => hi.trans (s.selected x e y hxy h)⟩

variable {A : w.Arrangement d} (s : A.Shifted K) (r : w.Strip l B K)
include r s

omit [DecidableEq I] [Fintype I] in
theorem outside (i : Fin q) (e : Bool) (j : Fin b) :
    ‖(z w.η (w.v i) e-w.r j)⁻¹‖ ≤ K :=
  (reciprocal_distance r.one (s.omitted i e j)).2

omit [DecidableEq I] [Fintype I] in
theorem inside {x : Mark d} {e : Bool} {k : Fin q} (hk : k ≠ A.member x)
    (h : ¬adjacent x e (A.member.symm k)) :
    ‖(z w.η (w.v (A.member x)) e-w.root k)⁻¹‖ ≤ K := by
  have hx : x ≠ A.member.symm k := fun he =>
    hk (by rw [he,Equiv.apply_symm_apply])
  simpa only [Equiv.apply_symm_apply] using
    (reciprocal_distance r.one (s.selected x e _ hx h)).2

omit [Fintype I] in
theorem left_bound (N : ℕ) (g : Edge d) (k : Label d) :
    ‖A.leftRow N g k‖ ≤ rowCost N q b K := by
  refine r.regular_price N (A.column_bound k) _ _ _ (s.outside r _ _) ?_
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hj
  apply s.inside r (mem_erase.mp h₂).1
  exact fun he => h₁ (A.member.symm_apply_eq.mp (left_only he))

omit [Fintype I] in
theorem right_bound (N : ℕ) (g : Edge d) (k : Label d) :
    ‖A.rightRow N g k‖ ≤ rowCost N q b K := by
  refine r.regular_price N (A.column_bound k) _ _ _ (s.outside r _ _) ?_
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hj
  apply s.inside r (mem_erase.mp h₂).1
  exact fun he => h₁ (A.member.symm_apply_eq.mp (right_only he))

omit [Fintype I] in
theorem head_bound (N : ℕ) (i : I) (k : Label d) :
    ‖w.rowValue N (A.column k) (A.member (front A.positive i)) false‖ ≤ rowCost N q b K := by
  refine r.endpoint_price N (A.column_bound k) _ _ (s.outside r _ _) ?_
  exact fun _ hj => s.inside r (mem_erase.mp hj).1 (no_first A.positive)

omit [Fintype I] in
theorem last_bound (N : ℕ) (i : I) (k : Label d) :
    ‖w.rowValue N (A.column k) (A.member (back A.positive i)) true‖ ≤ rowCost N q b K := by
  refine r.endpoint_price N (A.column_bound k) _ _ (s.outside r _ _) ?_
  exact fun _ hj => s.inside r (mem_erase.mp hj).1 (no_last A.positive)

theorem transfer_bound (h : w.Acts N M) (hn : Nonzero w) (x : Mark d) (k : Label d) :
    ‖(A.adjust*M*A.write) (.inr x) k‖ ≤ 2*rowCost N q b K := by
  by_cases hx : x.2.val=0
  · have he : x=front A.positive x.1 := mark_ext rfl hx
    generalize x.1=i at he
    subst x
    rw [A.head_entry h,norm_neg]
    exact (s.head_bound r _ _ _).trans (by
      have := zero_le_one.trans r.one
      rw [two_mul]
      exact le_add_of_nonneg_right (by unfold rowCost;positivity))
  let g : Edge d := ⟨x,Nat.pos_of_ne_zero hx⟩
  rw [A.diff_cancel h g k (hn _ _) (hn _ _),two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (s.left_bound r _ _ _) (s.right_bound r _ _ _))

theorem phase_bound (h : w.Acts N M) (hn : Nonzero w) (i : I) (k : Label d) :
    ‖(A.adjust*M*A.write) (.inl (.inr i)) k‖ ≤
      rowCost N q b K+q*(2*rowCost N q b K) := by
  have hc : d i ≤ q := by
    have hf : Function.Injective (fun j => A.member (Sigma.mk i j)) :=
      A.member.injective.comp sigma_mk_injective
    simpa using Fintype.card_le_of_injective _ hf
  have h₀ := zero_le_one.trans r.one
  have hcost : 0 ≤ 2*rowCost N q b K := by unfold rowCost;positivity
  obtain ⟨j,hj,hj'⟩ := A.last i
  rw [A.raw_entry h,A.adjusts_phase,hj]
  simp only [←A.raw_entry h]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ ((sum_price hcost ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hcost))
  · rw [rawRows,(mix_action w.pairs w.γ _).2.2,hj']
    exact s.last_bound r _ _ _
  exact fun _ _ => s.transfer_bound r h hn _ _

end Shifted
end Arrangement
end XXZ.Step70.Volume.Window
end

/-! Whole-string translations have zero relative speed at every
same-string pair, including the pair defining an exponentially
small gap. The x=y term is absent from d log U. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step70.Volume.Window.Arrangement
open Step68.Shift
variable {n q b p a N : ℕ} {w : Window n q b p a}
  {M : Matrix (Fin (2*q)) (Fin (2*q)) ℂ}
  {I : Type} [DecidableEq I] [Fintype I] {d : I → ℕ} (A : w.Arrangement d)

omit [Fintype I] in
theorem same_centre (N : ℕ) (hn : Nonzero w) (x : Mark d) (e : Bool) :
    w.rowLog N (positions (A.column (.inl (.inr x.1)))) (A.member x) e =
      A.slopeRow N x e := by
  let k := A.member x
  let α := positions (A.column (.inl (.inr x.1)))
  have ha (j : Fin q) : α j=if (A.member.symm j).1=x.1 then 1 else 0 :=
    A.column_centre x.1 j
  have hk : α k=1 := by rw [ha];simp [k]
  have hf : w.fixedLog N α k e=w.fixedLog N (fun _ => 1) k e := by simp only [fixedLog,hk]
  change w.rowLog N α k e = _
  rw [rowLog,hf]
  unfold slopeRow
  dsimp only
  apply congrArg (w.fixedLog N (fun _ => 1) k e - ·)
  refine sum_congr rfl fun j hj => ?_
  have hne := (factors_ne (hn k e)).2.2 j (mem_erase.mp hj).1
  split
  next h =>
    rw [pair_split α hne,hk,ha j,ite_eq_left h]
    ring
  next h =>
    rw [pairLog,hk,ha j,ite_eq_right h,mul_zero,mul_one,sub_zero]

theorem phase_same (h : w.Acts N M) (hn : Nonzero w) (i : I) :
    (A.adjust*M*A.write) (.inl (.inr i)) (.inl (.inr i))=A.slope N i := by
  rw [A.phase_entry h,slope]
  exact sum_congr rfl fun j _ => congrArg₂ (· - ·)
    (A.same_centre N hn ⟨i,j⟩ true) (A.same_centre N hn ⟨i,j⟩ false)

def phaseGap (M : Matrix (Fin (2*q)) (Fin (2*q)) ℂ) : Matrix I (Edge d) ℂ :=
  Matrix.of fun i g => (A.adjust*M*A.write) (.inl (.inr i)) (.inl (.inl g))

def moveBlock (M : Matrix (Fin (2*q)) (Fin (2*q)) ℂ) : Matrix (Mark d) (Edge d ⊕ I) ℂ :=
  Matrix.of fun x k => (A.adjust*M*A.write) (.inr x) (.inl k)

def phaseDiag (N : ℕ) (G : Matrix I I ℂ) := fun i => A.slope N i-G i i

theorem error {ε : ℝ} {G : Matrix I I ℂ} (h : w.Acts N M) (hn : Nonzero w) (he : 0 ≤ ε)
    (hc : ∀ i j, i≠j → ‖G i j-A.interaction i j‖ ≤ ε)
    (hg : ∀ (g : Edge d) (k : Label d),
      ‖-diagGap g k-(A.adjust*M*A.write) (.inl (.inl g)) k‖ ≤ ε) :
    Entry (blockTriangular d (A.phaseDiag N G) (A.phaseGap M) (A.moveBlock M) +
      centreInsert d (Edge d) G - A.adjust*M*A.write) ε := by
  intro i j
  rw [Matrix.sub_apply,Matrix.add_apply]
  rcases i with (g|i)|x
  · specialize hg g j
    rcases j with (k|j)|y <;>
      simpa [blockTriangular,centreInsert,diagGap,Matrix.one_apply] using hg
  · rcases j with (k|j)|y
    · change ‖A.phaseGap M i k+0-(A.adjust*M*A.write) _ _‖ ≤ ε
      simpa only [phaseGap,Matrix.of_apply,add_zero,sub_self,norm_zero] using he
    · change ‖diagonal (A.phaseDiag N G) i j+G i j-(A.adjust*M*A.write) _ _‖ ≤ ε
      by_cases hij : i=j
      · subst j
        rw [diagonal_apply_eq,A.phase_same h hn,phaseDiag,sub_add_cancel,sub_self,norm_zero]
        exact he
      rw [diagonal_apply_ne _ hij,zero_add,A.phase_other h hij]
      exact hc i j hij
    change ‖(0:ℂ)+0-(A.adjust*M*A.write) (.inl (.inr i)) (.inr y)‖ ≤ ε
    simpa only [A.phase_transfer h,zero_add,sub_self,norm_zero] using he
  rcases j with k|y
  · change ‖A.moveBlock M x k+0-(A.adjust*M*A.write) _ _‖ ≤ ε
    simpa only [moveBlock,Matrix.of_apply,add_zero,sub_self,norm_zero] using he
  change ‖(1-precede d) x y+0-(A.adjust*M*A.write) (.inr x) (.inr y)‖ ≤ ε
  rw [add_zero,A.transfer_entry h,sub_self,norm_zero]
  exact he

theorem transformed {l B K ε : ℝ} {G : Matrix I I ℂ}
    (h : w.Acts N M) (hn : Nonzero w) (r : w.Strip l B K) (s : A.Shifted K)
    (he : 0 ≤ ε) (hc : ∀ i j, i≠j → ‖G i j-A.interaction i j‖ ≤ ε)
    (hg : ∀ g, ‖w.γ (A.edge g)‖ ≤ 1 ∧
      ‖w.γ (A.edge g)‖*(2+rowCost N q b K) ≤ ε) :
    Entry (A.moveBlock M) (2*rowCost N q b K) ∧
    Entry (A.phaseGap M) (rowCost N q b K+q*(2*rowCost N q b K)) ∧
    Entry (blockTriangular d (A.phaseDiag N G) (A.phaseGap M) (A.moveBlock M) +
      centreInsert d (Edge d) G - A.adjust*M*A.write) ε := by
  refine ⟨fun x j => s.transfer_bound r h hn x (.inl j),
    fun i g => s.phase_bound r h hn i (.inl (.inl g)), A.error h hn he hc ?_⟩
  intro g k
  apply (A.scale_cancel h g k (hn _ _) (hg g).1).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (s.left_bound r N g k))
    (norm_nonneg _)).trans (hg g).2

end XXZ.Step70.Volume.Window.Arrangement
end

