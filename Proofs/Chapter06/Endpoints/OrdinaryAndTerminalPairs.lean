import AFZScale
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Metric Raw
open scoped Topology Real ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace EndChart
variable {s c : ℂ → ℂ} {E : Set ℝ} {Y : EndChart s c E}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {N : ℕ → ℕ} {a : ℂ} {g : ∀ n, Ω n → ℂ → ℂ}

variable {F : ∀ n, Ω n → ℕ → ℕ → ℂ → ℂ}
    {h : ℕ → ℕ → ℂ → ℂ} {i j : ℕ}
def FusedCaps (Y : EndChart s c E) (N : ℕ → ℕ)
    (F : ∀ n, Ω n → ℕ → ℕ → ℂ → ℂ) (a : ℂ) :=
  ∀ i j, i < j → Cap Y N (fun n ω => F n ω i j) a

def Edges (Y : EndChart s c E) (P : ∀ n, Measure (Ω n)) (N : ℕ → ℕ)
    (h : ℕ → ℕ → ℂ → ℂ) (a : ℂ) (i : ℕ) :=
  Y.Good P N (fun n _ => h n i) a

def Region (P : ∀ n, Measure (Ω n)) (test : ℝ → Prop) (φ : ∀ n, Ω n → ℝ → Prop) :=
  ∀ u v, u < v → (∀ x ∈ Icc u v, test x) →
    ∀ᶠ p : Sigma Ω in likely P, ∀ x ∈ Icc u v, φ p.1 p.2 x

theorem invert (hN : Tendsto N atTop atTop)
    (hc : Y.FusedCaps N F a) (hi : Y.Edges P N h a i) (hj : Y.Edges P N h a j)
    (hij : i < j)
    (hb : Region P (fun x => x ∉ E) fun n ω x => BothClose (h n) (F n ω) i j (x+a)) :
    Y.Good P N (fun n ω => F n ω i j) a ∧
    Y.Good P N (fun n ω => F n ω (i+1) (j+1)) a := by
  have h₁ := hc _ _ hij
  have h₂ := hc _ _ (Nat.succ_lt_succ hij)

  refine ⟨⟨h₁,?_⟩,⟨h₂,?_⟩⟩ <;>
    filter_upwards [size_shrink.eventually ((upper h₁).and ((upper h₂).and
      (hi.2.and (hj.2.and (size_spec 0 0 zero_lt_one)))))] with q hq <;>
    obtain ⟨hA,hB,hp,hr,_,hC,_⟩ := hq <;>
    intro u v huv hx <;>
    filter_upwards [hb u v huv (fun x ht => (hx x ht).1), hp u v huv hx, hr u v huv hx,
      (tendN P hN).eventually (eventually_gt_atTop 0)] with p h₃ h₄ h₅ hn <;>
    intro x ht <;>
    have ha := h₃ x ht <;>
    unfold BothClose at ha <;>
    have H := inversion_both (hA.bound p.1 hn p.2 x (hx x ht))
      (hB.bound p.1 hn p.2 x (hx x ht)) (h₄ x ht) (h₅ x ht)
      (by rw [rescale_product (wt_ne _ _ (hx x ht))]; exact ha)
  · simpa only [wt,show 3*((q.2.1-1)/3)+1 = q.2.1 by ring] using H.1.lower hn hC
  · simpa only [wt,show 3*((q.2.1-1)/3)+1 = q.2.1 by ring] using H.2.lower hn hC

theorem Good.unitMul (hg : Y.Good P N g a)
    {ω : ∀ n, Ω n → ℂ} (hω : ∀ n j, ‖ω n j‖ = 1) :
    Y.Good P N (fun n j z => ω n j * g n j z) a := by
  constructor
  · obtain ⟨m,C,R,hC,hR,h⟩ := hg.1
    refine ⟨m,C,R,hC,hR,fun n hn i => ?_⟩
    obtain ⟨A,hA,ha⟩ := h n hn i
    refine ⟨fun z => ω n i * A z, ⟨fun z hz => analyticAt_const.mul (hA.1 z hz), ?_⟩, ?_⟩
    · intro z hz
      simpa only [norm_mul,hω,one_mul] using
        (show ‖ω n i * A z‖ ≤ Real.exp (C*N n) by rw [norm_mul,hω,one_mul]; exact hA.2 z hz)
    · intro x hx hp hb
      dsimp only
      rw [ha x hx hp hb, mul_left_comm]
  · filter_upwards [hg.2] with q hq
    intro u v hu hx
    filter_upwards [hq u v hu hx] with p hp x he
    rw [mul_left_comm, norm_mul, hω,one_mul]
    exact hp x he

theorem Region.imp {test : ℝ → Prop} {φ ψ : ∀ n, Ω n → ℝ → Prop}
    (hb : Region P test φ) (h : ∀ n i x, φ n i x → ψ n i x) :
    Region P test ψ := by
  intro u v hu hx
  filter_upwards [hb u v hu hx] with p hp x he
  exact h _ _ _ (hp x he)

theorem ordinary_good (hN : Tendsto N atTop atTop)
    (hc : Y.FusedCaps N F a) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h₀ : Y.Edges P N h a 0) (h₁ : Y.Edges P N h a v)
    (h₂ : Y.Edges P N h a (u+v)) (h₃ : Y.Edges P N h a (u+2*v))
    (hb : Region P (fun x => x ∉ E) fun n ω x => RowClose (h n) (F n ω) u v (x+a)) :
    let T := fun n i => QuotientTerms.ordinary (h n) (F n i) u v
    (∀ j, Y.Good P N (fun n i => (T n i).num j) a) ∧
    (∀ j, Y.Good P N (fun n i => (T n i).den j) a) := by
  have a1 := (invert hN hc h₁ h₂ (by omega) (hb.imp fun _ _ _ H => H.1)).1
  have a2 := (invert hN hc h₀ h₃ (by omega) (hb.imp fun _ _ _ H => H.2.1)).1
  have a3 := (invert hN hc h₂ h₃ (by omega) (hb.imp fun _ _ _ H => H.2.2.1)).2
  have a4 := (invert hN hc h₀ h₁ hv (hb.imp fun _ _ _ H => H.2.2.2)).1
  constructor
  · intro j
    fin_cases j
    · exact a1
    · exact a2
    · exact a3
  · intro j
    fin_cases j
    · exact h₂
    · exact h₃
    · exact a4

theorem terminal_good (hN : Tendsto N atTop atTop)
    (hc : Y.FusedCaps N F a) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h₀ : Y.Edges P N h a 0) (h₁ : Y.Edges P N h a u)
    (h₂ : Y.Edges P N h a (u+v)) {ω : ∀ n, Ω n → ℂ} (hω : ∀ n j, ‖ω n j‖ = 1)
    (hb : Region P (fun x => x ∉ E) fun n i x => TerminalClose (h n) (F n i) u v (x+a)) :
    let T := fun n i => QuotientTerms.terminal (ω n i) (F n i) u v
    (∀ j, Y.Good P N (fun n i => (T n i).num j) a) ∧
    (∀ j, Y.Good P N (fun n i => (T n i).den j) a) := by
  have a1 := (invert hN hc h₀ h₁ hu (hb.imp fun _ _ _ H => H.1)).1
  have a2 := (invert hN hc h₁ h₂ (by omega) (hb.imp fun _ _ _ H => H.2)).1
  constructor
  · intro j; fin_cases j; exact a1.unitMul hω
  · intro j; fin_cases j; exact a2

#print axioms invert
#print axioms ordinary_good
#print axioms terminal_good
end EndChart

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
