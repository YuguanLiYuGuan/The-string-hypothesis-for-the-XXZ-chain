import StringsIX.XiTree

/-! At a strict segment the log rate of C is computed from those
of the two children. Consequently the small branch is selected at
every split recursively, including a unit child. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Data
open Filter
open scoped Topology
variable {T α : Type} [TopologicalSpace T] [PreconnectedSpace T]
  {d : Data T α} {i k j : ℕ}

theorem parent (l : d.Pair i k) (r : d.Pair k j) (e : d.Pair i j)
    (hi : d.H k < d.H i) (hj : d.H k < d.H j)
    (hl : Ready l) (hr : Ready r) : Ready e := by
  have hg := gains (u:=k-i) (v:=j-k) (D:=j-i)
    (Nat.sub_pos_of_lt l.len) (Nat.sub_pos_of_lt r.len)
    (by have := l.len; have := r.len; omega) hi hj
  refine Or.inr ⟨fun t => l.b t + r.a t - d.H k, (l.cb.add r.ca).sub continuous_const,
    ?_,?_,?_⟩
  · simpa only [l.last,r.first,e.first] using hg.1
  · simpa only [l.last,r.first,e.last] using hg.2
  intro t
  exact parent_rate (d.scale t) (l.right t) (r.left t) (d.edge t k)
    (((l.regular t).and (r.regular t)).mono fun _ hx =>
      conditions_of_p l.len r.len hx.1 hx.2) (select_small l r e hl hr t)

inductive Tree (d : Data T α) : ∀ {i j : ℕ}, Pair d i j → Prop
| leaf {i j : ℕ} {e : Pair d i j} (hs : j = i+1) : Tree d e
| join {i k j : ℕ} (l : d.Pair i k) (r : d.Pair k j) (e : d.Pair i j)
    (hi : d.H k < d.H i) (hj : d.H k < d.H j)
    (hl : Tree d l) (hr : Tree d r) : Tree d e

theorem Tree.ready {e : d.Pair i j} (h : Tree d e) : Ready e := by
  induction h with
  | leaf hs => exact Or.inl hs
  | join l r e hi hj _ _ hl hr => exact parent l r e hi hj hl hr

/-- Lemma 5.1 from the three inversion bounds on the path, continuous
rates of A and B with the stated initial values, and strict splitting. -/
theorem decay (l : d.Pair i k) (r : d.Pair k j) (e : d.Pair i j)
    (hl : Tree d l) (hr : Tree d r) (t : T) :
    ∀ᶠ x in d.law t,
      ‖xi (d.q t x) (d.h t x) i k j‖ + ‖aL (d.q t x) (d.h t x) i k j‖ +
      ‖aR (d.q t x) (d.h t x) i k j‖ ≤ 42*Real.exp (-d.γ*d.s t x) := by
  have hx := select_small l r e hl.ready hr.ready t
  have hy := hx.norm
  rw [norm_zero] at hy
  filter_upwards [l.inversion t,r.inversion t,e.inversion t,
    hy.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    (d.tolerance t).eventually (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num))]
    with x h1 h2 h3 h4 h5
  let δ := Real.exp (-d.γ*d.s t x)
  change δ < 1/16 at h5
  have hd : δ ≤ 1/2 := by linarith
  have hn : 8*δ < ‖1-xi (d.q t x) (d.h t x) i k j‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (d.splitX i k j t x)
    rw [norm_one] at hh
    change 8*δ < ‖1-d.splitX i k j t x‖
    linarith
  obtain ⟨hs,ha,hb,_⟩ := actual_small l.len r.len h1 h2 h3 hd hn
  have hp : 0 < δ := Real.exp_pos _
  nlinarith

#print axioms parent
#print axioms Tree.ready
#print axioms decay
end XXZ.StringsIX.Segment.Data
end
