import XXZ.PhaseFourStationBranch

/-! Step 70, separation of the uniform estimate from the two
statistical hypotheses on a fixed finite set of rows. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace XXZ.Step65.Station
open Step33 Step37 Orbits Step70 Step70.Angles Step70.Termwise Step70.Shift Arithmetic Arithmetic.Near
variable {u : ℕ → ℝ} {a c : ℝ}

def System : Prop := ∃ b : ℝ, 0 ≤ b ∧ ∃ m : ℕ, ∀ᶠ n in atTop, Uniform n m b

theorem System.regularData (h : System) :
    ∃ b : ℝ, 0 ≤ b ∧ ∃ m : ℕ, ∀ᶠ n in atTop, RegularBounds n b m := by
  obtain ⟨b,hb,m,hu⟩ := h
  refine ⟨5*b+1,by positivity,m,?_⟩
  filter_upwards [eventually_gt_atTop 0,hu] with n hn ht using regular hn hb ht

theorem System.rates (h : System) (ha : a ∈ Ioo (0:ℝ) 1)
    (hu : Tendsto u atTop (𝓝 a)) (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, admissible c n (u n)) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ (s : Physical.Data n (u n)) i, |s.logRate i| ≤ B := by
  obtain ⟨b,hb,m,hb'⟩ := h
  have hx : 2*point a ∈ Ioo (-2:ℝ) 2 :=
    ⟨by linarith [(point_mem ha).1],by linarith [(point_mem ha).2]⟩
  have hm : Tendsto (fun n => 2*point (u n)) atTop (𝓝 (2*point a)) :=
    (show Continuous (fun t => 2*point t) by unfold point;fun_prop).continuousAt.tendsto.comp hu
  have hp := Orbits.pos hx
  have hs := (hm.const_sub (2*point a)).abs.const_mul 2
  rw [sub_self,abs_zero,mul_zero] at hs
  refine ⟨4+2*(640+2*((5*b+1)*(2*cost (2*point a))+m*c)),?_⟩
  filter_upwards [eventually_gt_atTop 0,hb',ht,hm.eventually (isOpen_Ioo.mem_nhds hx),
    hs.eventually (Iio_mem_nhds (by positivity : 0 < sigma (2*point a)^2))]
    with n hn hn' ha' hm' hs'
  have ha₁ : u n ∈ Ioo (0:ℝ) 1 := ⟨ha'.1.1,by linarith [ha'.1.2]⟩
  have h₁ := cost_near hx hm' (le_of_lt hs')
  exact fun s i => branch hn ha₁ hc ha'.2.2 hb hn'
    (add_le_add_left (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 5*b+1)) _) s i

def Statistics : Prop := ∀ a ∈ Ioo (0:ℝ) (1/2), Irrational a →
  ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 a) →
  (∀ n, u n ∈ Ioo (0:ℝ) (1/2) ∧ Irrational (u n)) →
  (∃ c, 0 < c ∧ ∀ᶠ n in atTop, admissible c n (u n)) →
  ∀ s : ∀ n, Physical.Data n (u n), ∃ (C : ℝ) (count : WindowCounts Word),
    Occupation a count ∧ FixedWindowEstimate a C count (fun n => (s n).logRate)

theorem System.windows' (h : System) (hS : Statistics) : windows := by
  intro a ha hi u hu hv hd s
  obtain ⟨C,count,ho,h15⟩ := hS a ha hi u hu hv hd s
  obtain ⟨_,hc,hg⟩ := hd
  obtain ⟨B,hb⟩ := h.rates ⟨ha.1,by linarith [ha.2]⟩ hu hc hg
  refine ⟨B,C,count,?_,ho,h15⟩
  filter_upwards [hb] with n hn using hn (s n)

end XXZ.Step65.Station
end
