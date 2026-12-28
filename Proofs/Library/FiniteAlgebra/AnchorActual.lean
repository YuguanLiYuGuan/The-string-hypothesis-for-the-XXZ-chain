import XXZ.PhaseThreeAnchorFinish
import XXZ.PhaseThreePrimitiveSubseq

/-! Reduce the leading estimate to the readings of physical lines in
Step 26 arithmetic (5) and the endpoint readings. Above the top row no
limits of the cleared transfer coefficients are required. -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor
open Step33 Step37 Comparison
variable {n : ℕ}
local notation "I" => Word n
local notation "J" => Fin (2*n)
local notation "K" => Fin (4*(2*n)+1)

def globalValue (p : Line n) := (p.q^n)⁻¹ * p.baxter (-p.q)
def endValue (j : J) (p : Line n) := p.baxter (-(p.q^(j.val+1+1)))

structure Source (n : ℕ) extends Labels n where
  p : ℕ → Frame n
  small : Tendsto (fun k => (p k).q) atTop (𝓝 0)
  top : Word n → ℕ
  clear : Fin (2*n) → List Fused.Factor
  noMore : ∀ (a : Word n) (j : Fin (2*n)), top a < j.val+1 → m a j = 0 ∧ H (m a) j = 0
  low : ∀ (a : Word n) (j : Fin (2*n)), j.val+1 ≤ top a → ∀ k : Fin (4*(2*n)+1),
    Tendsto (fun i => ((p i).line a).q ^ (-(H (m a) j:ℤ)) *
      Fused.test ((p i).line a) (j.val+1) (clear j) k)
      atTop (𝓝 (Fused.shifted (B a j) (H (m a) j) ((k:ℤ)-↑(2*n:ℕ))))
  high : ∀ (a : Word n) (j : Fin (2*n)), top a < j.val+1 → ∀ k : Fin (4*(2*n)+1), ∃ C : ℝ,
    ∀ᶠ i in atTop, ‖Fused.test ((p i).line a) (j.val+1) (clear j) k‖ ≤ C
  endpoint : ∀ (a : Word n) (j : Fin (2*n)), evenRow j = true →
    Tendsto (fun i => ((p i).line a).q ^ (-half toLabels j a) *
      endValue j ((p i).line a)) atTop (𝓝 (root a j))
  flip : ∀ a, Tendsto (fun i => globalValue ((p i).line a)) atTop (𝓝 (bit a))

theorem Source.read (s : Source n) : Nonempty (Readings n) := by
  obtain ⟨φ,v,hφ,hv,hlim⟩ := Fused.test_subseq
    (fun i (a : I × J) => (s.p i).line a.1) (fun a => a.2.val+1)
    (fun a => s.top a.1) (fun a => H (s.m a.1) a.2) (fun a => s.clear a.2)
    (fun a => s.B a.1 a.2) (fun a h => (s.noMore _ _ h).2)
    (fun a h k => s.low _ _ h k) (fun a h k => s.high _ _ h k)
  refine ⟨⟨s.toLabels, s.p ∘ φ, s.small.comp hφ.tendsto_atTop,
    fun j a => v (a,j),?_,?_,?_,?_⟩⟩
  · exact fun j k => ⟨_,Fused.test_mem n (j.val+1) (s.clear j) k,fun a => hlim (a,j) k⟩
  · intro j a ha k
    exact hv (a,j) (le_of_not_gt fun h => ha.ne' (s.noMore a j h).1) k
  · exact fun j hj => ⟨_,Realized.endpoint_value (j.val+1),fun a =>
      (s.endpoint a j hj).comp hφ.tendsto_atTop⟩
  refine ⟨_,Realized.global_value,fun a => ?_⟩
  simpa only [Pi.zero_apply,neg_zero,zpow_zero,one_mul,Function.comp_def,globalValue]
    using (s.flip a).comp hφ.tendsto_atTop

theorem leading_of_source (h : ∀ᶠ n in atTop, Nonempty (Source n)) : OrderLeadingBound :=
  order_leading (h.mono fun _ ha => ha.elim Source.read)

end XXZ.Step61.Fixed.Anchor

