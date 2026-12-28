import XXZ.PhaseFourGAngleWeakRead
import XXZ.PhaseFourFluxAll
import XXZ.PhaseFourFluxPass
import XXZ.PhaseFourSiteJacSite

/-! Step 70, step70_det §§4–5. A single set of indices is used for
the polynomial factorisation, the chain, the layout and the integrals.
The numerical hypotheses are imposed only on the extracted subsequence. -/
noncomputable section
open Real Set Filter Metric Polynomial MeasureTheory
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Step65.Ray Assignment Harmonic Fusion Volume Volume.Slice

variable {α a l M K A B C c ε : ℝ} {n q b p t k j : ℕ} {w : Window n q b p t}
  {R : ℕ → DetRow} {Z : ℕ → Finset ℝ}
  {s : Step65.Physical.Data n a} {u : Word n}
  {H : Arranged w R k Z} {z : Member R k Z → ℂ}
  {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α}

structure Packed (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (d : Step65.Physical.Data n a)
    (u : Word n) (Z : ℕ → Finset ℝ) (k : ℕ) (l M c B C : ℝ) where
  q : ℕ
  b : ℕ
  p : ℕ
  t : ℕ
  w : Window n q b p t
  A : Arranged w (ordinaryRow α) k Z
  z : Member (ordinaryRow α) k Z → ℂ
  actual : Actual d u A z
  witness : Witness hα hi d u l B c z
  upper : ∀ i : StringIndex k Z, i.2.val ≤ M
  spacing : RowSpacing Z k n C
  positive : 0 < C
  scale : Scale n a l M ((n:ℝ)^6)
  tail : TailScale n M

namespace Packed

variable (v : Packed hα hi s u Z k l M c B C)

abbrev layout := arrangedLayout v.A
abbrev x := v.layout.x
abbrev label := Potential.label v.A

theorem spaced : Spaced Finset.univ v.label v.x (2*n/(1/C)) :=
  v.spacing.original v.A v.positive v.scale.large

theorem omitted (t : Fin v.b) : ∃ y ψ, 0 ≤ y ∧ detX y ψ = v.w.r t :=
  omitted_coordinate _

theorem regular : v.w.Regular (l/4) M ((n:ℝ)^6) :=
  v.actual.regular v.witness.lifted v.witness.separated v.witness.isolated v.scale v.upper

theorem shifted : v.A.Shifted ((n:ℝ)^6) := v.actual.shifted v.witness v.scale

theorem tails : v.layout.Tails a 6 :=
  v.actual.tails v.witness.lifted v.witness.separated v.witness.isolated v.scale v.upper v.tail

theorem gamma_ne (j : Fin v.p) : v.w.γ j ≠ 0 := by
  obtain ⟨g,rfl⟩ := v.A.edge.surjective j
  have hn : Window.Arrangement.Nonzero v.w := fun i e =>
    right_ne_zero_of_mul ((v.actual.equations i e).symm.trans_ne
      (Window.cvals_nonzero v.regular.center_ne i e))
  have he := v.A.nonzero_gap g (hn _ _)
  intro hh
  simp [hh] at he

end Packed

theorem Actual.bare (h : Actual s u H z) (hz : Lifted n R k Z a (Q n (s.w u)) z)
    (hs : Separated n R k Z a l) (hu : ∀ i : StringIndex k Z, i.2.val ≤ M)
    (ht : TailScale n M) (hn : 0 < n) (i : Fin q) :
    ‖w.root i-(arrangedLayout H).tailRoot a i‖ ≤ (1/(n:ℝ)^6)/2 := by
  have h₁ : 0 < (arrangedLayout H).x i := (h.endpoint hz hs i).1
  have h₂ : (arrangedLayout H).x i ≤ M := hu (H.member.symm i).1
  have h₃ : (z (H.member.symm i)).re ≤ 2*M := by
    rw [←h.member]
    norm_num [Complex.mul_re]
    exact (h.endpoint hz hs i).2.2.trans h₂
  have hi₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₄ : assignmentError n * exp (2*M) ≤ (1/(n:ℝ)^6)/2 :=
    ht.2.trans (mul_le_of_le_one_left (by positivity) (div_le_self zero_le_one hi₁))
  rw [h.root]
  change ‖Phase.X _ - Phase.X (ideal a (H.member.symm i))‖ ≤ _
  refine (close_X (hz.pos hs _).le ?_ h₃ ?_ ht.1 ?_).trans h₄
  · rw [ideal_re]
    exact h₁.le
  · rw [ideal_re]
    exact (show (arrangedLayout H).x i ≤ 2*M by linarith)
  rw [← dist_eq_norm]
  exact (hz _).2

namespace Packed

variable (v : Packed hα hi s u Z k l M c B C)

theorem bare (i : Fin v.q) :
    ‖v.w.root i-v.layout.tailRoot a i‖ ≤ (1/(n:ℝ)^6)/2 :=
  v.actual.bare v.witness.lifted v.witness.separated v.upper v.tail v.scale.large i


theorem readings (hR : ReadScale (ordinaryRow α) k n α a l M ε j)
    (hS : SampleScale (ordinaryRow α) k n α a M C ε j)
    (hc : 2*Window.remBound (l/4) M ≤ n*ε)
    (hs : ∀ x : ℂ, ‖x‖ ≤ 2*assignmentError n → 1/4 ≤ ‖Smooth.sincH x‖ ∧ ‖Smooth.sincH x‖ ≤ 1) :
    v.layout.Readings 6 α j ε := by
  refine ⟨v.actual.height v.witness.lifted v.witness.separated v.upper hR,?_,?_⟩
  · intro i
    obtain ⟨m⟩ := v.actual.sample v.witness.lifted v.witness.separated v.upper v.spacing hS
    refine ⟨Finset.univ.erase i,m.x i,m.θ i,m.nonneg i,?_,?_,?_,?_⟩
    · intro h hh
      rw [←m.actual,one_div]
      exact v.regular.selected h i (Finset.ne_of_mem_erase hh)
    · refine le_trans (Finset.card_le_card (t:=({i} : Finset (Fin v.q))) ?_) (by simp)
      intro h hh
      simpa using (Finset.mem_sdiff.mp hh).2
    · rw [←m.actual]
      exact m.error i
    rw [←m.actual,Window.origin_factors v.actual.injective,sub_self,abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hR.pos.le
  intro i e
  let t := Step68.Shift.z v.w.η (v.w.v i) e
  obtain ⟨x,θ,hx,he⟩ := omitted_coordinate t
  obtain ⟨I,hm,hp,hb⟩ := v.shifted.short v.regular.toStrip v.gamma_ne
    (fun j => hs _ (v.actual.gap v.witness.lifted j)) i e
  refine ⟨I,x,θ,hx,?_,hm,?_,?_⟩
  · rw [he,one_div]
    exact hp
  · rw [he]
    exact v.actual.move v.witness.lifted v.witness.separated v.upper hR i e
  rw [he]
  exact hb.trans hc


def rankBound (R : ℕ → DetRow) (k : ℕ) : ℝ :=
  4*(∑ j ∈ Finset.range k, ((R j).len:ℝ)) + 3

theorem rank (i : Fin v.q) :
    4*((arrangedChain v.A).rank i:ℝ)+3 ≤ rankBound (ordinaryRow α) k := by
  let t := v.A.member.symm i
  have h₁ : t.2.val ≤ (ordinaryRow α t.1.1).len := t.2.isLt.le
  have h₂ : ((ordinaryRow α t.1.1).len:ℝ) ≤
      ∑ j ∈ Finset.range k, ((ordinaryRow α j).len:ℝ) :=
    Finset.single_le_sum (f:=fun j => ((ordinaryRow α j).len:ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.mpr t.1.1.isLt)
  exact add_le_add_left (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr h₁).trans h₂)
    (by norm_num : (0:ℝ) ≤ 4)) _

variable {N : ℕ → ℕ} {β : ℕ → ℝ} {d : ∀ n, Step65.Physical.Data n (β n)}
  {U : ∀ i, Word (N i)} {Y : ℕ → ℕ → Finset ℝ} {D : ℝ}

theorem fits (v : ∀ i, Packed hα hi (d (N i)) (U i) (fun j => Y j i) k l M c B C)
    (hn : Tendsto N atTop atTop) (hβ : Tendsto β atTop (𝓝 α))
    (hD : rankBound (ordinaryRow α) k ≤ D) (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, Fits k (ordinaryRow α) (fun i => (v i).w) Y (fun i => (v i).x)
      (Label (ordinaryRow α) k) α (1/C) D (M+2) 6 j ε i := by
  have hS := sample_eventual (ordinaryRow α) k hβ M (v 0).positive hε j
  have hR := read_eventual (ordinaryRow α) k hβ M (v 0).scale.low hε j
  obtain ⟨δ,hδ,hs⟩ := Window.sinc_rem
  have hg : Tendsto (fun n : ℕ => 2*assignmentError n) atTop (𝓝 0) := by
    simpa using (assignmentError_limit 0).const_mul 2
  have he : Tendsto (fun n : ℕ => (n:ℝ)*ε) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hε
  filter_upwards [hn.eventually hS,hn.eventually hR,hn.eventually (hg.eventually_lt_const hδ),
    hn.eventually (he.eventually (eventually_ge_atTop (2*Window.remBound (l/4) M)))]
    with i hS hR hg he
  let g := v i
  exact ⟨arrangedChain g.A,g.layout,β (N i),rfl,fun t => (g.rank t).trans hD,
    ⟨g.label,g.spaced⟩,g.tails,
    g.actual.sample g.witness.lifted g.witness.separated g.upper g.spacing hS,
    g.readings hR hS he (fun x hx => hs _ (hx.trans_lt hg)),g.omitted⟩

end Packed

namespace WindowRows

variable {β : ℕ → ℝ} {E : ∀ n, Finset (Word n)}
  {d : ∀ n, Step65.Physical.Data n (β n)} {S : CentreSets}
  {N : ℕ → ℕ} {W : ∀ i, Word (N i)} {T : ℕ → ℕ → Finset ℝ} {d₀ : ℝ}

theorem extract (h : WindowRows d hα hi l M E S)
    (hn : Tendsto N atTop atTop) (hw : ∀ᶠ i in atTop, W i ∉ E (N i))
    (hβ : Tendsto β atTop (𝓝 α))
    (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1) (hi' : ∀ n, Irrational (β n)) (hc : 0 < d₀)
    (ht : ∀ᶠ n in atTop, Termwise.admissible d₀ n (β n))
    (hρ : ∀ j < k, (ordinaryRow α j).Bounded A)
    (hsub : ∀ᶠ i in atTop, ∀ j < k, T j i ⊆ S j (N i) (W i))
    (hW : ∀ᶠ i in atTop, ∃ z : Member (ordinaryRow α) k (fun j => T j i) → ℂ,
      Witness hα hi (d (N i)) (W i) l B c z) :
    ∃ (φ : ℕ → ℕ) (τ : ℕ → Measure ℝ) (C : ℝ), StrictMono φ ∧ 0 < C ∧
      Rows l M A k (N ∘ φ) (ordinaryRow α) (fun j => T j ∘ φ) τ ∧
      Nonempty (∀ i, Packed hα hi (d (N (φ i))) (W (φ i))
        (fun j => T j (φ i)) k l M c B C) := by
  obtain ⟨C,hC,hsp⟩ := h.spacing_all hn hw k
  have hM : 0 ≤ M := h.lower.le.trans h.ordered.le
  have hS := scale_eventual hα hi hβ hc ht h.lower hM
  have hv := (eventually_all_finset (Finset.range k)).mpr fun j _ => h.mem hn hw j
  have hp : ∀ᶠ i in atTop, Nonempty (Packed hα hi (d (N i)) (W i)
      (fun j => T j i) k l M c B C) := by
    filter_upwards [hsub,hW,hsp,hn.eventually hS,hv,hn.eventually (tails_eventual M)]
      with i ht hW hsp hS hv hT
    obtain ⟨z,hz⟩ := hW
    obtain ⟨q,b,p,t,w,H,hh⟩ := arrange (d (N i)) (W i) (hm _) (hi' _) (size_pos hα hi)
      z hz.lifted hz.separated
    refine ⟨q,b,p,t,w,H,z,hh,hz,?_,?_,hC,hS,hT⟩
    · intro u
      exact (hv _ (Finset.mem_range.mpr u.1.isLt) _ (ht _ u.1.isLt u.2.property)).2
    exact fun j hj => (hsp j hj).subset (ht j hj)
  obtain ⟨m,hm⟩ := eventually_atTop.1 hp
  let ψ := fun i : ℕ => i + m
  have hψ : StrictMono ψ := fun _ _ h' => Nat.add_lt_add_right h' m
  have hv : ∀ i, Nonempty (Packed hα hi (d (N (ψ i))) (W (ψ i))
      (fun j => T j (ψ i)) k l M c B C) := fun i => hm _ (Nat.le_add_left m i)
  obtain ⟨φ,τ,hφ,hτ⟩ := h.selected_rows (T:=fun j => T j ∘ ψ) (w:=fun i => W (ψ i))
    (hn.comp hψ.tendsto_atTop) (hψ.tendsto_atTop.eventually hw) hρ
    (fun j hj => hψ.tendsto_atTop.eventually (hsub.mono fun _ ht => ht j hj))
  exact ⟨ψ ∘ φ,τ,C,hψ.comp hφ,hC,hτ,⟨fun i => Classical.choice (hv (φ i))⟩⟩

end WindowRows
end XXZ.Step70.Angles.Potential
end
