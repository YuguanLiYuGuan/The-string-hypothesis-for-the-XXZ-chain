import StringsIX.SourceIXEntire

/-! One eigenline for all fused columns, even at zeros of the bulk product. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1800000

variable (c : Resonance.Model) {n : ℕ}


open Step61.Site.Fusion.Spin hiding localAction

theorem recurrence {z : ℝ} {p : Param n} {w : Vec c n} (m : ℕ) (t : ℂ)
    (hf : dressed c z p (m+1) t w =
      dressed c z p (m+1) t w (distinguished c n) • w)
    (i : Highest.Space c n) :
    dressed c z p (m+1) t w (distinguished c n) * fusedVector c z p (m+1) t w i =
    bulk (c.eta 0) (along c p.2 t) (pairs n) (m+1) * fusedVector c z p (m+2) t w i +
    exp z * detWeight c p.1 (t+Exchange.offset c p.1+m*c.eta 0) *
      bulk (c.eta 0) (along c p.2 t) (pairs n) (m+2) * fusedVector c z p m t w i := by
  have h : fusedVector c z p (m+1) t (dressed c z p (m+1) t w) i = _ :=
    fusion c p.1 (t+Exchange.offset c p.1) (along c p.2 t) (pairs n)
      m (exp z) (slices c w) (pairs_nodup n) i.2 i.1
  rw [hf,scale_fused,Pi.smul_apply,smul_eq_mul] at h
  exact h

theorem propagate_line {z : ℝ} {p : Param n} {w : Vec c n} (m : ℕ) (t : ℂ)
    (hf : dressed c z p (m+1) t w =
      dressed c z p (m+1) t w (distinguished c n) • w)
    (h₀ : fusedVector c z p m t w = fusedVector c z p m t w (distinguished c n) • w)
    (h₁ : fusedVector c z p (m+1) t w =
      fusedVector c z p (m+1) t w (distinguished c n) • w)
    (hne : bulk (c.eta 0) (along c p.2 t) (pairs n) (m+1) ≠ 0) :
    fusedVector c z p (m+2) t w = fusedVector c z p (m+2) t w (distinguished c n) • w := by
  funext i
  have u := congrFun h₀ i
  have v := congrFun h₁ i
  simp only [Pi.smul_apply,smul_eq_mul] at u v ⊢
  apply mul_left_cancel₀ hne
  have h := recurrence c m t hf i
  rw [v,u] at h
  linear_combination w i * (recurrence c m t hf (distinguished c n)) - h

theorem all_heights {c : Resonance.Model} {z : ℝ} (a : Branch c z n) :
    ∀ᶠ p in 𝓝 0, ∀ m t,
      fusedVector c z p m t (a.line p) =
        fusedVector c z p m t (a.line p) (distinguished c n) • a.line p := by
  filter_upwards [same_line a,a.selected] with p hp hn m t
  induction m using Nat.twoStepInduction generalizing t with
  | zero =>
    funext i
    simp only [fusedVector,begin_zero,Pi.smul_apply,smul_eq_mul,slices]
    change _ = _ * a.line p (distinguished c n) * _
    rw [hn.normalized,mul_one]
  | one =>
    funext i
    simp only [Pi.smul_apply,fusedVector,begin_one]
    exact congrFun (hp 0 t) i
  | more m ih ih' =>
    funext i
    let f (r : Highest.Space c n) (x : ℂ) := fusedVector c z p (m+2) x (a.line p) r
    have hc (r : Highest.Space c n) : ContinuousAt (f r) t :=
      (regular_row c z p (m+2) (a.line p) r t).continuousAt
    have hr : ContinuousAt (fun x => f (distinguished c n) x * a.line p i) t :=
      (hc _).mul continuousAt_const
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hc i).tendsto.mono_left (nhdsWithin_le_nhds (s:={t}ᶜ)))
      (hr.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [near_bulk c p.2 (m+1) (pairs n) t] with x hx
    exact congrFun (propagate_line c m x (hp _ x) (ih x) (ih' x) hx) i

#print axioms recurrence
#print axioms propagate_line
#print axioms all_heights
end XXZ.StringsIX.Highest.Join
end
