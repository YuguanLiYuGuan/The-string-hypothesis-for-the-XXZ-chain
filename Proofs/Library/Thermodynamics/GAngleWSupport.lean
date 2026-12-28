import XXZ.PhaseFourGAngleWDerivative

/-! Step 68, step68_density.md §3 (5). Induct on the subtractive
algorithm. The shifted old rows meet at the common endpoint. All
interior angles in the new row lie between −π(1−A−B) and π(1−A−B). -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles
namespace StringAngles

def node (α : ℝ) (u : ℕ) (φ : ℝ) (k : ℕ) := φ + (2*(k:ℝ)-u)*(π*α)

def Interior (α : ℝ) (u : ℕ) (φ A B : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → k < u → |principal (node α u φ k)| ≤ π*(1-A-2*B)

variable {α φ ψ A B σ : ℝ} {u v k : ℕ}

theorem Interior.weaken (h : Interior α u φ A B) {C : ℝ} (hc : C ≤ B) :
    Interior α u φ A C := by
  intro k hk hu
  exact (h k hk hu).trans (mul_le_mul_of_nonneg_left (by linarith) pi_pos.le)

theorem principal_translate (θ z : ℝ) (n : ℤ) (h : |principal θ + z| < π) :
    principal (θ + z + n*(2*π)) = principal θ + z := by
  have he : θ + z + n*(2*π) =
      principal θ + z + ((⌊(θ+π)/(2*π)⌋+n:ℤ):ℝ)*(2*π) := by
    rw [Int.cast_add]
    linarith [principal_add θ]
  rw [he,principal_eq_shift h]

theorem nextNode_left (α φ ψ : ℝ) (u v k : ℕ)
    (hψ : ψ+v*(π*α) = π+σ*π*B) {n : ℤ} (hn : ψ = π*n) :
    node α (u+v) (φ+ψ-π) k =
      node α u φ k + (-(σ*π*B)) + ((n-1:ℤ):ℝ)*(2*π) := by
  unfold node
  push_cast
  linarith

theorem nextNode_right (α φ ψ : ℝ) (u v k : ℕ)
    (hφ : φ+u*(π*α) = π-σ*π*A) :
    node α (u+v) (φ+ψ-π) (u+k) =
      node α v ψ k + (-(σ*π*A)) + ((0:ℤ):ℝ)*(2*π) := by
  unfold node
  push_cast
  linarith

theorem joinEndpoint (hσ : σ = 1 ∨ σ = -1) (hA : 0 < A) (hB : 0 < B)
    (hAB : A+B ≤ 1) :
    principal (π-σ*π*A - σ*π*B) = σ*π*(1-A-B) := by
  have hp : 0 ≤ π*(1-A-B) := mul_nonneg pi_pos.le (by linarith)
  have hl : π*(1-A-B) < π := mul_lt_of_lt_one_right pi_pos (by linarith)
  rcases hσ with rfl | rfl
  · rw [one_mul,show π-π*A-π*B = π*(1-A-B) by ring]
    exact principal_eq (by rw [abs_of_nonneg hp]; exact hl)
  · rw [show π - -1*π*A - -1*π*B = -(π*(1-A-B)) + ((1:ℤ):ℝ)*(2*π) by push_cast; ring,
      principal_eq_shift (by rw [abs_neg,abs_of_nonneg hp]; exact hl)]
    ring

theorem interior_bound {θ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hB : 0 < B)
    (hθ : |principal θ| ≤ π*(1-A-2*B)) :
    |principal θ + (-(σ*π*B))| ≤ π*(1-A-B) := by
  have hu : |-(σ*π*B)| = π*B := by
    rw [abs_neg,abs_mul,abs_mul,abs_of_pos hB,abs_of_pos pi_pos]
    rcases hσ with rfl|rfl <;> simp
  exact (abs_add_le _ _).trans (by rw [hu]; linarith)

theorem Interior.next (hu : Interior α u φ A B) (hv : Interior α v ψ B A)
    (hσ : σ = 1 ∨ σ = -1) (hA : 0 < A) (hB : 0 < B) (hAB : A+B ≤ 1)
    (hφ : φ+u*(π*α) = π-σ*π*A) (hψ : ψ+v*(π*α) = π+σ*π*B)
    {n : ℤ} (hn : ψ = π*n) :
    Interior α (u+v) (φ+ψ-π) (A-B) B := by
  intro k hk hkv
  rw [show 1-(A-B)-2*B = 1-A-B by ring]
  have hl : π*(1-A-B) < π := mul_lt_of_lt_one_right pi_pos (by linarith)
  rcases lt_trichotomy k u with h|h|h
  · have hb := interior_bound hσ hB (hu k hk h)
    rw [nextNode_left _ _ _ _ _ _ hψ hn,principal_translate _ _ _ (hb.trans_lt hl)]
    exact hb
  · subst k
    have he : node α u φ u = π-σ*π*A := by unfold node; linarith
    rw [nextNode_left _ _ _ _ _ _ hψ hn,principal_periodic,he,← sub_eq_add_neg,
      joinEndpoint hσ hA hB hAB]
    have hp : 0 ≤ π*(1-A-B) := mul_nonneg pi_pos.le (by linarith)
    rcases hσ with rfl|rfl <;> simp only [one_mul,neg_mul,abs_neg,
      abs_of_nonneg hp,le_refl]
  · have hb := interior_bound hσ hA (hv (k-u) (by omega) (by omega))
    rw [show 1-B-A = 1-A-B by ring] at hb
    rw [show k = u+(k-u) by omega,nextNode_right _ _ _ _ _ _ hφ,
      principal_translate _ _ _ (hb.trans_lt hl)]
    exact hb

def PairInterior (α : ℝ) (q : Pair) :=
  Interior α q.u (π*(1-q.m)) (q.a α) (q.b α) ∧
  Interior α q.v (π*(1-q.n)) (q.b α) (q.a α)

theorem active_sum {q : Pair} (h : q.Active α) : q.a α + q.b α ≤ 1 := by
  have hu : 1 ≤ (q.u:ℝ) := by exact_mod_cast q.hu
  have hv : 1 ≤ (q.v:ℝ) := by exact_mod_cast q.hv
  linarith [q.invariant α,le_mul_of_one_le_left h.2.1.le hu,le_mul_of_one_le_left h.1.1.le hv]

theorem PairInterior.advance {q : Pair} (hi : PairInterior α q) (h : q.Active α) :
    PairInterior α (q.advance α) := by
  rcases lt_trichotomy (q.b α) (q.a α) with hq|hq|hq
  · have hn : π*(1-q.n) = π*((1-(q.n:ℤ):ℤ):ℝ) := by simp
    have ht := hi.1.next hi.2 (σ:=1) (Or.inl rfl) h.1.1 h.2.1 (active_sum h)
      (by rw [Pair.a]; ring) (by rw [Pair.b]; ring) hn
    have hp : π*(1-((q.m+q.n:ℕ):ℝ)) = π*(1-q.m)+π*(1-q.n)-π := by push_cast; ring
    rw [Pair.advance,ite_eq_left hq]
    simp only [PairInterior,Pair.a_left,Pair.b_left]
    exact ⟨hp.symm ▸ ht,hi.2.weaken (sub_le_self _ h.2.1.le)⟩
  · rw [Pair.advance,hq,ite_eq_right (lt_irrefl _),ite_eq_right (lt_irrefl _)]
    exact hi
  · have hm : π*(1-q.m) = π*((1-(q.m:ℤ):ℤ):ℝ) := by simp
    have ht := hi.2.next hi.1 (σ:= -1) (Or.inr rfl) h.2.1 h.1.1
      (by linarith [active_sum h]) (by rw [Pair.b]; ring) (by rw [Pair.a]; ring) hm
    have hp : π*(1-((q.n+q.m:ℕ):ℝ)) = π*(1-q.n)+π*(1-q.m)-π := by push_cast; ring
    rw [Pair.advance,ite_eq_right (not_lt.mpr hq.le),ite_eq_left hq]
    simp only [PairInterior,Pair.a_right,Pair.b_right]
    exact ⟨hi.1.weaken (sub_le_self _ h.1.1.le),hp.symm ▸ ht⟩

theorem stateInterior (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) : PairInterior α (state α n) := by
  induction n with
  | zero =>
    simp only [state,Pair.start,PairInterior]
    constructor <;> intro k hk hku <;> omega
  | succ n ih => exact ih.advance (state_active hα n)

theorem principal_end_abs {A : ℝ} (hA : 0 < A) (ha : A < 1)
    {θ : ℝ} (hθ : θ = π-π*A ∨ θ = π+π*A) :
    |principal θ| = π*(1-A) := by
  have hp := mul_pos pi_pos (sub_pos.mpr ha)
  have hl := mul_lt_of_lt_one_right pi_pos (show 1-A < 1 by linarith)
  rcases hθ with h|h
  · rw [h,show π-π*A = π*(1-A) by ring,principal_eq
      (by rw [abs_of_pos hp]; exact hl),abs_of_pos hp]
  · rw [h,show π+π*A = -(π*(1-A))+((1:ℤ):ℝ)*(2*π) by push_cast; ring,
      principal_eq_shift (by rw [abs_neg,abs_of_pos hp]; exact hl),abs_neg,abs_of_pos hp]

theorem node_bound (hi : Interior α u φ A B) (hA : A ∈ Ioo (0:ℝ) 1) (hB : 0 < B)
    (he : φ+u*(π*α) = π-π*A ∨ φ+u*(π*α) = π+π*A)
    {m : ℤ} (hm : φ = π*m) {k : ℕ} (hk : k ≤ u) :
    |principal (node α u φ k)| ≤ π*(1-A) := by
  by_cases h0 : k = 0
  · subst k
    have h : node α u φ 0 =
        (2*π-(φ+u*(π*α)))+((m-1:ℤ):ℝ)*(2*π) := by
      rw [node,hm]; push_cast; ring
    rw [h,principal_periodic]
    refine (principal_end_abs hA.1 hA.2 ?_).le
    rcases he with he|he
    · right; linarith
    · left; linarith
  rcases hk.eq_or_lt with h|h
  · rw [h,show node α u φ u = φ+u*(π*α) by rw [node]; ring]
    exact (principal_end_abs hA.1 hA.2 he).le
  exact (hi k (by omega) h).trans (mul_le_mul_of_nonneg_left (by linarith) pi_pos.le)

theorem Interior.covered {r : DetRow} (hi : Interior α r.len r.phase A B)
    (hA : A ∈ Ioo (0:ℝ) 1) (hB : 0 < B)
    (he : r.phase+r.len*(π*α) = π-π*A ∨ r.phase+r.len*(π*α) = π+π*A)
    {m : ℤ} (hm : r.phase = π*m) :
    Covered α r := by
  intro i h
  have h' := Finset.mem_range.mp h
  have hr : |residue α r| = π*A := by
    rw [residue,argument]
    rcases he with e|e
    · rw [e,sub_sub_cancel,abs_of_pos (mul_pos pi_pos hA.1)]
    · rw [e,show π-(π+π*A) = -(π*A) by ring,abs_neg,abs_of_pos (mul_pos pi_pos hA.1)]
  have h1 : argument α r (index r.len i + 1) = node α r.len r.phase (i+1) := by
    rw [argument,index,node]; push_cast; ring
  have h2 : argument α r (index r.len i - 1) = node α r.len r.phase i := by
    rw [argument,index,node]; ring
  rw [allowed,allowed,hr,h1,h2,show π-π*A = π*(1-A) by ring]
  exact ⟨node_bound hi hA hB he hm h',node_bound hi hA hB he hm h'.le⟩

end StringAngles
end XXZ.Step70.Angles
