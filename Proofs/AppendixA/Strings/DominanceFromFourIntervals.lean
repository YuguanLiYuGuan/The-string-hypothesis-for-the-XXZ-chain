import Paper117B.LocalLimits

/-! Appendix B.1 of The string hypothesis for the XXZ chain.
The lifted edges -v,0,u,u+v can be shifted to L,b,e,R.
There is no assumption on the relative size of the two ends of each arc.
Reuse Paper117B.ProperArcs for the argument principle and the zero counts. -/
noncomputable section
namespace XXZ.StringsIX.FourArcs
open Filter Set Paper117B.LocalCount Step70.Angles Step70.Angles.Contour
open scoped Topology
variable {K : Set ℂ} {L b e R : ℕ} {ε : ℝ}

def Both (D : Data K L R) (i j : ℕ) (ε : ℝ) : Prop :=
  ∀ k, i < k → k < j → ∀ z ∈ frontier K,
    ‖D.Y k z / D.Y i z‖ ≤ ε ∧ ‖D.Y k z / D.Y j z‖ ≤ ε

def Four (D : Data K L R) (b e : ℕ) (ε : ℝ) : Prop :=
  Both D b e ε ∧ Both D L b ε ∧ Both D e R ε ∧ Both D L R ε

def height (L b e R i : ℕ) : ℝ :=
  if i = L ∨ i = R then 2 else if i = b ∨ i = e then 1 else 0

theorem arcs (hl : L < b) (hi : b < e) (hr : e < R) :
    Arcs (height L b e R) L b e R := by
  have low (i) (h : L < i) (h' : i < R) : height L b e R i < 2 := by
    unfold height
    split
    · omega
    split <;> norm_num
  have hb : height L b e R b = 1 := by simp [height,hl.ne', (hi.trans hr).ne]
  have he : height L b e R e = 1 := by simp [height,(hl.trans hi).ne',hr.ne]
  have hL : height L b e R L = 2 := by simp [height]
  have hR : height L b e R R = 2 := by simp [height]
  refine ⟨⟨by omega,fun i a c => ?_⟩,⟨hi,fun i a c => ?_⟩,⟨hl,fun i a c => ?_⟩,
    ⟨hr,fun i a c => ?_⟩,hL.trans hR.symm,by rw [he,hR]; norm_num⟩
  · rw [hL,hR]
    exact ⟨low i a c, low i a c⟩
  · rw [hb,he]
    simp [height, (hl.trans a).ne', (c.trans hr).ne, a.ne',c.ne]
  · rw [hL,hb]
    norm_num [height, a.ne',(c.trans (hi.trans hr)).ne,c.ne,(c.trans hi).ne]
  · rw [he,hR]
    norm_num [height, ((hl.trans hi).trans a).ne', c.ne, (hi.trans a).ne', a.ne']

theorem four_dominates {D : Data K L R} (hl : L < b) (hi : b < e) (hr : e < R)
    (h : Four D b e ε) : D.Dominates (height L b e R) ε := by
  obtain ⟨inner,left,right,outer⟩ := h
  intro l r hL hR hs i j ai bi aj bj hij z hz
  change ‖D.Y i z / D.Y j z‖ ≤ ε
  have le := hij.2 i (left_mem_uIcc) hij.1
  have outside : L < i ∧ i < R := by
    by_contra h
    have eq : i = L ∨ i = R := by omega
    rw [height,ite_eq_left eq,height] at le
    split at le <;> try split at le
    all_goals norm_num at le
  by_cases jl : j = L
  · subst j; exact (outer i outside.1 outside.2 z hz).1
  by_cases jr : j = R
  · subst j; exact (outer i outside.1 outside.2 z hz).2
  have middle : j = b ∨ j = e := by
    by_contra no
    have hj : height L b e R j = 0 := by simp [height,jl,jr,no]
    rw [hj,height] at le
    split at le <;> try split at le
    all_goals norm_num at le
  rcases middle with rfl|rfl
  · by_cases h : i < j
    · exact (left i outside.1 h z hz).2
    have he : i < e := by
      by_contra a
      have he := hij.2 e (by rw [mem_uIcc]; omega) hi.ne'
      simp [height,(hl.trans hi).ne',hr.ne,hl.ne',(hi.trans hr).ne] at he
    exact (inner i (by have := hij.1; omega) he z hz).1
  · by_cases h : j < i
    · exact (right i h outside.2 z hz).1
    have hb : b < i := by
      by_contra a
      have hb := hij.2 b (by rw [mem_uIcc]; omega) hi.ne
      simp [height,hl.ne',(hi.trans hr).ne,(hl.trans hi).ne',hr.ne] at hb
    exact (inner i hb (by have := hij.1; omega) z hz).2

theorem counts {D : Data K L R} (hl : L < b) (hi : b < e) (hr : e < R)
    (h : Four D b e ε) (he : 0 ≤ ε) (hs : ((R:ℝ)+1)*ε < 1) :
    D.q (b+1) = D.q e ∧ (∀ i, b < i → i ≤ e → D.q e ≤ D.q i) ∧
    D.q b = D.q (e+1) ∧ D.q (e+1) ≤ D.q e ∧
    D.q e - D.q (e+1) = D.q (b+1) - D.q b := by
  obtain ⟨a,c,d,f⟩ := D.counts (arcs hl hi hr) (four_dominates hl hi hr h) he hs
  exact ⟨c,f,a,d,by rw [a,c]⟩

theorem zeros {K : ℕ → Set ℂ} (D : ∀ n, Data (K n) L R)
    (hl : L < b) (hi : b < e) (hr : e < R)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, 0 ≤ ε n ∧ Four (D n) b e (ε n))
    (P : ℕ → ℂ → ℂ) (hp : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (P n) (K n))
    (rel : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ z ∈ frontier (K n),
      ‖P n z - (D n).Y b z/(D n).Y e z‖ ≤ C * ε n * ‖(D n).Y b z/(D n).Y e z‖)
    (tiny : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ∀ z ∈ frontier (K n),
      ε n * max 1 ‖P n z‖ ≤ c * ‖1+P n z‖)
    (nz : ∀ᶠ n in atTop, ∀ z ∈ frontier (K n), 1+P n z ≠ 0) :
    ∀ᶠ n in atTop, let m := (D n).q e - (D n).q (e+1)
      Rouche.count ((D n).T b (e+1)) (K n) + (m:ℤ) =
        Rouche.count (fun z => 1+P n z) (K n) ∧
      (m:ℤ) ≤ Rouche.count (fun z => 1+P n z) (K n) :=
  Paper117B.LocalCount.second (H:=fun _ => height L b e R) D
    (Eventually.of_forall fun _ => arcs hl hi hr) hε
    (he.mono fun _ h => ⟨h.1,four_dominates hl hi hr h.2⟩) P hp rel tiny nz

#print axioms XXZ.StringsIX.FourArcs.counts
#print axioms XXZ.StringsIX.FourArcs.zeros
end XXZ.StringsIX.FourArcs
