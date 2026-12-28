import AFYMass
import Bridge.SixChainIso
import Bridge.SixRates

set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1300000

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.TwoStrings
open Main Lines Lim Axis Inv Seg LinesAxis Six
open scoped LogQuad

def angle (j k : ℕ) : ℝ := (2 * (k:ℝ) - j - 1) * 1

theorem two_angles : angle 2 1 = -1 ∧ angle 2 2 = 1 := by norm_num [angle]

abbrev StringsAt (m : ℕ) := Choice (fun j : ℕ => j) m

def count {m : ℕ} (S : StringsAt m) : ℕ := {s | S.typ s = 2}.ncard

/-- Both roots belong to this very string. Their indices are different, and
    the injection in Choice also separates them from every other string. -/
def PairsNear {m : ℕ} (e : Bdry) (w : Fin m → ℂ ⊕ Unit) (S : StringsAt m) (δ : ℝ) : Prop :=
    ∀ s, S.typ s = 2 → S.cen s ∈ rational.centres e ∧
    ∃ (k₀ k₁ : Fin (S.typ s)) (x y : ℂ),
      k₀.val = 0 ∧ k₁.val = 1 ∧ S.mem s k₀ ≠ S.mem s k₁ ∧
      w (S.mem s k₀) = .inl x ∧ w (S.mem s k₁) = .inl y ∧
      rational.Phys e x ∧ rational.Phys e y ∧
      ‖x - ((S.cen s : ℂ) - Complex.I)‖ ≤ δ ∧ ‖y - ((S.cen s : ℂ) + Complex.I)‖ ≤ δ

section Limit
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {e : Bdry} {m : ∀ n, Ω n → ℕ} {w : ∀ n i, Fin (m n i) → ℂ ⊕ Unit}
  {S : ∀ n i, StringsAt (m n i)} {ρ : ℕ → ℝ → ℝ} {h : ℕ → ℝ}
  {A : ∀ n, Ω n → ℕ → Set ℝ}

theorem physical (hs : StrongStrings rational P e w (fun j : ℕ => j) angle ρ A h S) :
    Tendsto (fun n => P n {i | ¬ PairsNear e (w n i) (S n i) (Real.exp (-h (n+2)))}) atTop (𝓝 0) := by
  have ht := hs.dev.add (hs.cover.dev 1 one_pos)
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) fun n =>
    (measure_mono fun i hi => ?_).trans (measure_union_le _ _)
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
  apply hi
  intro s h2
  obtain ⟨hc,hp⟩ := hn.2 s
  refine ⟨hc,?_⟩
  let k₀ : Fin ((S n i).typ s) := ⟨0, by omega⟩
  let k₁ : Fin ((S n i).typ s) := ⟨1, by omega⟩
  obtain ⟨x,hx,u,hu⟩ := hn.1 s k₀
  obtain ⟨y,hy,v,hv⟩ := hn.1 s k₁
  obtain ⟨x',hx',px,_⟩ := hp k₀
  obtain ⟨y',hy',py,_⟩ := hp k₁
  obtain rfl := Sum.inl.inj (hx'.symm.trans hx)
  obtain rfl := Sum.inl.inj (hy'.symm.trans hy)
  refine ⟨k₀,k₁,_,_,rfl,rfl,?_,hx,hy,px,py,?_,?_⟩
  · intro he
    have he' := (S n i).inj (a₁:=⟨s,k₀⟩) (a₂:=⟨s,k₁⟩) he
    have hv' : (0:ℕ) = 1 := congrArg (fun q => q.2.val) he'
    exact Nat.zero_ne_one hv'
  · simpa [rational,k₀,h2,angle,sub_eq_add_neg] using hu
  · simpa [rational,k₁,h2,two_angles.2] using hv

theorem count_limit {l T : ℕ → ℝ → ℝ} (he : Equilibrium l T)
    (hs : rational.StringsCover P e w (fun j : ℕ => j) angle (particle l T) S)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => P n {i | ε ≤ |(count (S n i) : ℝ) / (n+2 : ℕ) - 1/24|}) atTop (𝓝 0) := by
  classical
  refine (hs.cen 2 (by norm_num) (fun _ => 1) continuous_const ⟨1,fun _ => by simp⟩
    (fun _ => rfl) ε hε).congr fun n => ?_
  congr 1
  ext i
  simp only [mem_ofPred_eq,one_mul,(masses he).2.1 e]
  have heq : (∑ s, if (S n i).typ s = 2 then (1:ℝ) else 0) = (count (S n i) : ℝ) := by
    rw [count,Finset.sum_boole,Set.ncard_eq_toFinset_card']
    simp only [Set.toFinset_ofPred]
  rw [← heq]
  convert Iff.rfl

end Limit

#print axioms two_angles
#print axioms physical
#print axioms count_limit
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.TwoStrings
end
