import StringsIX.PathTable
import StringsIX.OpSegRemainder

/-! Apply Proposition 3.2 with the same jointly diagonalizing basis
at every path point. The characteristic functions of the chosen
sectors are already included in the weights. The final estimate
has scale rL, including the factor two for open ends. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open Filter Complex
set_option maxHeartbeats 420000

variable {T : Type}

def Decay (f : Family T Index) (F : ∀ L, Index L → ℂ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ t, ∀ᶠ y in Prob.large (f.w t),
    ‖F y.1 y.2‖ ≤ Real.exp (-γ*f.scale y)

theorem decay_scaled (f : Family T Index) (F : ∀ L, Index L → ℂ) {r : ℝ} (hr : 0 < r)
    (he : ∀ y, f.scale y = r*y.1)
    (h : ∃ γ : ℝ, 0 < γ ∧ ∀ t, ∀ᶠ y in Prob.large (f.w t),
      ‖F y.1 y.2‖ ≤ Real.exp (-γ*y.1)) : Decay f F := by
  obtain ⟨γ,hγ,hc⟩ := h
  refine ⟨γ/r,div_pos hγ hr,fun t => ?_⟩
  filter_upwards [hc t] with y hy
  rw [he,← mul_assoc,neg_mul,div_mul_cancel₀ _ hr.ne']
  exact hy

theorem Decay.coefficient {f : Family T Index} {F : ∀ L, Index L → ℂ}
    (h : Decay f F) {c : ℝ} (hc : 0 ≤ c) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ t, ∀ᶠ y in Prob.large (f.w t),
      c * ‖F y.1 y.2‖ ≤ 28*Real.exp (-γ*f.scale y) := by
  obtain ⟨γ,hγ,hp⟩ := h
  refine ⟨γ/2,half_pos hγ,fun t => ?_⟩
  have hs : Tendsto f.scale (Prob.large (f.w t)) atTop :=
    tendsto_atTop_mono f.length (tendsto_natCast_atTop_atTop.comp (Prob.length (f.w t)))
  apply absorb_coefficient hs (half_pos hγ) hc
  rw [mul_div_cancel₀ _ (two_ne_zero (α:=ℝ))]
  exact hp t

namespace Table
variable (g : Table) (d : Schedule T) (t₀ : T) {e : Ends} {a φ : ℝ}
  {w : ℂ} {M : ℕ}

theorem open_p (h : g.Open e) (ha : 0 ≤ e.α) (hw : Window e.α M w) :
    Decay (g.openSystem d t₀ e) (fun L i => e.P L (M+2) (g.eigen L i) w - 1) := by
  let : Nonempty T := ⟨t₀⟩
  obtain ⟨C,hC⟩ := g.extensive (Real.cos e.α) e.plus e.minus 0 false
  refine decay_scaled (g.openSystem d t₀ e) (fun L i => e.P L (M+2) (g.eigen L i) w - 1) (r:=2) zero_lt_two (fun y => by
    change ((2*y.1:ℕ):ℝ) = 2*(y.1:ℝ); simp)
    ?_
  refine d.control (g.energy (Real.cos e.α) e.plus e.minus 0 false) (fun L i => e.P L (M+2) (g.eigen L i) w - 1) hC ?_
  intro b u
  obtain ⟨s,δ,hm,hp,hd⟩ := hw
  have hB := g.open_basis d h (Twisted.sinh_ne hp) u
  obtain ⟨U,_,hu,_,_,γ,hγ,_⟩ := e.strip_control (M:=M) (b:=s) (δ:=δ)
    hB b (d.le u) (d.inside u) ha hp hd isCompact_singleton (Set.singleton_subset_iff.mpr hm)
  exact ⟨(fun L i v => e.P L (M+2) (g.values d u L i) v - 1),U,w,γ,hu (Set.mem_singleton _),hγ,fun _ _ => rfl⟩

theorem open_x (h : g.Open e) (ha : 0 ≤ e.α) (hw : Window e.α M w)
    {k : ℕ} (hk : ((M+2:ℕ):ℝ)*e.α = k*Real.pi) :
    Decay (g.openSystem d t₀ e) (fun L i => e.X L M (g.eigen L i) w) := by
  let : Nonempty T := ⟨t₀⟩
  obtain ⟨C,hC⟩ := g.extensive (Real.cos e.α) e.plus e.minus 0 false
  refine decay_scaled (g.openSystem d t₀ e) (fun L i => e.X L M (g.eigen L i) w) (r:=2) zero_lt_two (fun y => by
    change ((2*y.1:ℕ):ℝ) = 2*(y.1:ℝ); simp)
    ?_
  refine d.control (g.energy (Real.cos e.α) e.plus e.minus 0 false) (fun L i => e.X L M (g.eigen L i) w) hC ?_
  intro b u
  obtain ⟨s,δ,hm,hp,hd⟩ := hw
  have hB := g.open_basis d h (Twisted.sinh_ne hp) u
  obtain ⟨U,_,hu,_,_,γ,_,hx⟩ := e.strip_control (M:=M) (b:=s) (δ:=δ)
    hB b (d.le u) (d.inside u) ha hp hd isCompact_singleton (Set.singleton_subset_iff.mpr hm)
  exact ⟨(fun L i v => e.X L M (g.values d u L i) v),U,w,γ,hu (Set.mem_singleton _),hx k (by simpa using hk),fun _ _ => rfl⟩

theorem periodic_p (h : g.Periodic a φ) (hw : Window a M w) :
    Decay (g.periodicSystem d t₀ a φ)
      (fun L i => Twisted.P a φ L (M+2) (g.eigen L i) w - 1) := by
  let : Nonempty T := ⟨t₀⟩
  obtain ⟨C,hC⟩ := g.extensive (Real.cos a) 0 0 φ true
  refine decay_scaled (g.periodicSystem d t₀ a φ) (fun L i => Twisted.P a φ L (M+2) (g.eigen L i) w - 1) (r:=1) zero_lt_one (fun y => (one_mul _).symm)
    ?_
  refine d.control (g.energy (Real.cos a) 0 0 φ true) (fun L i => Twisted.P a φ L (M+2) (g.eigen L i) w - 1) hC ?_
  intro b u
  obtain ⟨s,δ,hm,hp,hd⟩ := hw
  have hB := g.periodic_basis d h (Twisted.sinh_ne hp) u
  obtain ⟨U,_,hu,_,_,⟨γ,hγ⟩,_⟩ := Twisted.on_strip_for_basis (M:=M) (b:=s) (δ:=δ)
    hB b (d.le u) (d.inside u) hp hd _ isCompact_singleton (Set.singleton_subset_iff.mpr hm)
  exact ⟨(fun L i v => Twisted.P a φ L (M+2) (g.values d u L i) v - 1),U,w,γ,hu (Set.mem_singleton _),hγ,fun _ _ => rfl⟩

theorem periodic_x (h : g.Periodic a φ) (hw : Window a M w)
    {k : ℕ} (hk : ((M+2:ℕ):ℝ)*a = k*Real.pi) :
    Decay (g.periodicSystem d t₀ a φ) (fun L i => Twisted.X a φ L M (g.eigen L i) w) := by
  let : Nonempty T := ⟨t₀⟩
  obtain ⟨C,hC⟩ := g.extensive (Real.cos a) 0 0 φ true
  refine decay_scaled (g.periodicSystem d t₀ a φ) (fun L i => Twisted.X a φ L M (g.eigen L i) w) (r:=1) zero_lt_one (fun y => (one_mul _).symm)
    ?_
  refine d.control (g.energy (Real.cos a) 0 0 φ true) (fun L i => Twisted.X a φ L M (g.eigen L i) w) hC ?_
  intro b u
  obtain ⟨s,δ,hm,hp,hd⟩ := hw
  have hB := g.periodic_basis d h (Twisted.sinh_ne hp) u
  obtain ⟨U,_,hu,_,_,_,hx⟩ := Twisted.on_strip_for_basis (M:=M) (b:=s) (δ:=δ)
    hB b (d.le u) (d.inside u) hp hd _ isCompact_singleton (Set.singleton_subset_iff.mpr hm)
  obtain ⟨γ,hγ⟩ := hx k (by simpa using hk)
  exact ⟨(fun L i v => Twisted.X a φ L M (g.values d u L i) v),U,w,γ,hu (Set.mem_singleton _),hγ,fun _ _ => rfl⟩

#print axioms XXZ.StringsIX.Segment.Plane.Table.open_p
#print axioms XXZ.StringsIX.Segment.Plane.Table.periodic_p
#print axioms XXZ.StringsIX.Segment.Plane.Table.open_x
#print axioms XXZ.StringsIX.Segment.Plane.Table.periodic_x
end Table
end XXZ.StringsIX.Segment.Plane
end
