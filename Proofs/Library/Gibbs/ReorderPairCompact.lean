import AnnalsGibbs.ReorderPairSector

/-! Use compactness jointly in the spectral parameter and the field of
the free-end state. The latter may vary with the length of the chain.
Uses mathlib4 v4.36.0, IsCompact.induction_on (Apache 2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Filter Real Matrix
open scoped Topology Matrix.Norms.L2Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin.MetricForm.Line
set_option maxHeartbeats 850000

variable {T Z : Type} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace Z] [CompactSpace Z] {M : ℕ}
  {d : T → Data M (M+2)} {H C : ℝ} {ρ : Z → Product.State}

/-- A larger constant and a smaller positive rate preserve the estimate. -/
theorem compact_constants {P : T → ℝ → ℝ → Prop}
    (hm : ∀ t {B γ B' γ'}, 0 < B → B ≤ B' → γ' ≤ γ → P t B γ → P t B' γ')
    (h : ∀ s, ∃ B γ, 0 < B ∧ 0 < γ ∧ ∀ᶠ t in 𝓝 s, P t B γ) :
    ∃ B γ, 0 < B ∧ 0 < γ ∧ ∀ t, P t B γ := by
  let Q := fun S : Set T => ∃ B γ, 0 < B ∧ 0 < γ ∧ ∀ t ∈ S, P t B γ
  have hu : Q Set.univ := by
    refine isCompact_univ.induction_on (p:=Q) ⟨1,1,one_pos,one_pos,by simp⟩ ?_ ?_ ?_
    · rintro S S' hS ⟨B,γ,hB,hγ,hP⟩
      exact ⟨B,γ,hB,hγ, fun t ht => hP t (hS ht)⟩
    · rintro S S' ⟨B,γ,hB,hγ,hP⟩ ⟨B',γ',hB',hγ',hP'⟩
      refine ⟨max B B',min γ γ',hB.trans_le (le_max_left _ _),lt_min hγ hγ',?_⟩
      rintro t (ht|ht)
      · exact hm t hB (le_max_left _ _) (min_le_left _ _) (hP t ht)
      · exact hm t hB' (le_max_right _ _) (min_le_right _ _) (hP' t ht)
    · intro s _
      obtain ⟨B,γ,hB,hγ,hs⟩ := h s
      exact ⟨{t | P t B γ}, mem_nhdsWithin_of_mem_nhds hs,
        B,γ,hB,hγ,fun _ ht => ht⟩
  obtain ⟨B,γ,hB,hγ,hP⟩ := hu
  exact ⟨B,γ,hB,hγ,fun t => hP t (Set.mem_univ t)⟩

/-- The replacement state and error may be chosen separately at each field.
The comparison after cutting uses the same constant on the compact set. -/
structure Free (ρ : Z → Product.State) (C : ℝ) : Prop where
  continuous : ∀ n, Continuous fun z => ρ z n * (ρ z n)ᴴ
  pos : 0 < C
  cut : ∀ z, Product.Cut (ρ z) C
  refresh : ∀ z, ∃ R e, Product.Middle R ∧ Product.Refresh (ρ z) R e ∧
    (∀ n, 0 < n → Tendsto (e n) atTop (𝓝 0)) ∧ ∀ n L, 0 ≤ e n L

def InStrip (d : Data M (M+2)) : Prop :=
  ∃ b a x y, Valid (M+1) b a y ∧ x ≠ 0 ∧ d.η = anisotropy a ∧
    d.v = point (M+1) b a x y

theorem regular_of_strip {d : Data M (M+2)} (h : InStrip d) :
    Spin.Regular (M+1) d.η := by
  obtain ⟨b,a,x,y,hv,hx,he,_⟩ := h
  rw [he]
  exact (strip continuous_const continuous_const continuous_const
    (fun _ : Unit => hv) (fun _ => hx)).regular ()

theorem compact_decay (hd : Data.Family d) (hv : ∀ t, InStrip (d t)) (hρ : Free ρ C)
    (hu : ∀ t, ∃ H : ℝ, ∀ r L i j a b,
      ‖Product.U M (d t).η (d t).v (Product.order r L) i j a b‖ ≤ H) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ t z L (i j : Product.Index M),
      Product.freeNorm (ρ z) (Product.entry M (d t).η (d t).v (1 : Equiv.Perm (Fin L)) i j)
        ≤ B * exp (-γ*L) := by
  let P := fun (s : T × Z) (B γ : ℝ) => ∀ L (i j : Product.Index M),
    Product.freeNorm (ρ s.2) (Product.entry M (d s.1).η (d s.1).v
      (1 : Equiv.Perm (Fin L)) i j) ≤ B * exp (-γ*L)
  have hm : ∀ s {B γ B' γ'}, 0 < B → B ≤ B' → γ' ≤ γ → P s B γ → P s B' γ' := by
    intro s B γ B' γ' hB hB' hγ h L i j
    exact (h L i j).trans (mul_le_mul hB' (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Nat.cast_nonneg _)))
      (exp_pos _).le (hB.le.trans hB'))
  have he (s : T × Z) : ∃ B γ, 0 < B ∧ 0 < γ ∧ ∀ᶠ t in 𝓝 s, P t B γ := by
    obtain ⟨b,a,x,y,h,hx,hη,hv'⟩ := hv s.1
    obtain ⟨R,e,hm',hf,he,hn⟩ := hρ.refresh s.2
    obtain ⟨H,hH⟩ := hu s.1
    obtain ⟨B,γ,hB,hγ,hP⟩ := Product.local_free_decay_of_U (s:=s)
      (ρ:=fun t => ρ t.2) (η:=fun t => (d t.1).η) (v:=fun t => (d t.1).v)
      h hx hη hv' (hd.eta.comp continuous_fst).continuousAt (hd.point.comp continuous_fst).continuousAt
      (fun n => ((hρ.continuous n).comp continuous_snd).continuousAt)
      hρ.pos (fun t => hρ.cut t.2) hm' hf he hn hH
    refine ⟨B,γ,hB,hγ,hP.mono ?_⟩
    intro t ht L i j
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (ht L false i j)
  obtain ⟨B,γ,hB,hγ,hP⟩ := compact_constants hm he
  exact ⟨B,γ,hB,hγ, fun t z => hP (t,z)⟩

#print axioms compact_constants
#print axioms regular_of_strip
#print axioms compact_decay
end XXZ.AnnalsGibbs.Inversion.Reorder
end
