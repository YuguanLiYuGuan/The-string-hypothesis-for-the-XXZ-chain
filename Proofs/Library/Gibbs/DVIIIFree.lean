import AnnalsGibbs.DVIIICut

/-! Local uniformity by continuity of every finite rational word,
followed by the same cut estimate as EndpointLocal. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Filter Finset
open Step61.Site.Fusion
open Step61.Site.Fusion.Spin (spinLift EndSpace reflected)
open Step61.Site.Fusion.Spin.Pass
open ScalarQuotient
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
open Real

section
variable {m M n : ℕ} {T : Type*} [TopologicalSpace T] {s : T} {η v : T → ℂ}

theorem word_joint (m : ℕ) (x y : Bits n) {A : ℂ × ℂ → EndSpace m}
    (hA : Continuous A) :
    Continuous (fun z => word m z.1 z.2 x y (A z)) := by
  induction n generalizing A with
  | zero => exact hA
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    simp only [word_cons,LinearMap.comp_apply]
    have hs : Continuous (fun z : ℂ × ℂ => localAction z.1 z.2 (A z) a b) := by
      apply continuous_matrix
      intro i j
      simp only [localAction_apply, L, Matrix.of_apply, S, p]
      fun_prop
    exact ih x y hs

def wordEntry (m : ℕ) (p : Equiv.Perm (Fin n)) (i j : Coord m) (z : ℂ × ℂ) :
    Physical n := Matrix.of fun x y =>
    coords m (word m z.1 z.2 (words p x) (words p y) (unit j)) i

theorem wordEntry_continuous (m : ℕ) (p : Equiv.Perm (Fin n)) (i j : Coord m) :
    Continuous (wordEntry m p i j) := by
  apply continuous_matrix
  intro x y
  have h := word_joint m (words p x) (words p y) (continuous_const (y:=unit j))
  simp only [wordEntry,Matrix.of_apply,coords,LinearMap.coe_mk,AddHom.coe_mk]
  by_cases hi : i.val.1 = i.val.2
  · simp only [ite_eq_left hi]
    exact (h.matrix_elem i.val.1 i.val.2).sub (h.matrix_elem 0 0)
  simp only [ite_eq_right hi,sub_zero]
  exact h.matrix_elem i.val.1 i.val.2

theorem entry_eq_wordEntry (m : ℕ) (a w : ℂ) (p : Equiv.Perm (Fin n)) (i j : Coord m) :
    entry m a w p i j = ((scalar m a w)^n)⁻¹ • wordEntry m p i j (a,w) := by
  ext x y
  simp only [entry,wordEntry,action,Matrix.of_apply,Matrix.smul_apply,map_smul,Pi.smul_apply]

theorem entry_continuousAt (ha : ContinuousAt η s) (hw : ContinuousAt v s)
    (hg : scalar m (η s) (v s) ≠ 0) (p : Equiv.Perm (Fin n)) (i j : Coord m) :
    ContinuousAt (fun z => entry m (η z) (v z) p i j) s := by
  have hf : Continuous (fun z : ℂ × ℂ => scalar m z.1 z.2) := by
    unfold scalar S
    fun_prop
  have g := hf.continuousAt.comp (ha.prodMk hw)
  have h : ContinuousAt (fun z => scalar m (η z) (v z)) s := g
  have hu := (wordEntry_continuous m p i j).continuousAt.comp (ha.prodMk hw)
  simp only [entry_eq_wordEntry]
  have hh := ((h.pow n).inv₀ (pow_ne_zero _ hg)).smul hu
  exact hh

theorem W_continuousAt (ha : ContinuousAt η s) (hw : ContinuousAt v s)
    (hg : scalar (M+1) (η s) (v s) ≠ 0) (r adj : Bool) (n : ℕ) (i j : Coord (M+1)) :
    ContinuousAt (fun z => W M (η z) (v z) r adj n i j) s := by
  have he := entry_continuousAt ha hw hg (order r n) i j
  cases adj
  · exact he
  · exact he.star

#print axioms word_joint
#print axioms wordEntry_continuous
#print axioms entry_eq_wordEntry
#print axioms entry_continuousAt
#print axioms W_continuousAt
end

section
variable {T : Type*} [TopologicalSpace T] {s : T} {ρ : T → State} {η v : T → ℂ}
  {M : ℕ} {R : Replaced} {H C B γ : ℝ} {e : ℕ → ℕ → ℝ}

theorem bounded_from_entry {η v : ℂ}
    (h : ∀ n (p : Equiv.Perm (Fin n)) (i j : Coord (M+1)), ‖entry (M+1) η v p i j‖ ≤ H) :
    Bounded M η v H := by
  intro r adj n i j
  cases adj
  · exact h n (order r n) i j
  simp only [W,ite_true,Matrix.l2_opNorm_conjTranspose]
  exact h n (order r n) i j

theorem maximum_continuous (ha : ContinuousAt η s) (hw : ContinuousAt v s)
    (hg : scalar (M+1) (η s) (v s) ≠ 0) (n : ℕ)
    (hρ : ContinuousAt (fun z => ρ z n * (ρ z n)ᴴ) s) :
    ContinuousAt (fun z => maximum (ρ z) M (η z) (v z) n) s := by
  apply ContinuousAt.sqrt
  refine ContinuousAt.finset_sup'_apply (f:=fun w : ScalarQuotient.Labels M => fun z =>
    weighted (ρ z n) (W M (η z) (v z) w.1 w.2.1 n w.2.2.1 w.2.2.2))
    (ScalarQuotient.labels_nonempty M) ?_
  rintro ⟨r,adj,i,j⟩ _
  exact weighted_continuousAt (ρ:=fun z => ρ z n)
    (A:=fun z => W M (η z) (v z) r adj n i j) hρ (W_continuousAt ha hw hg r adj n i j)

/-- Use the operator norm and mean square bounds only at the centre.
The same two positive constants then work on a neighbourhood for both
physical orders and every pair of coordinates. -/
theorem local_free_decay (ha : ContinuousAt η s) (hw : ContinuousAt v s)
    (hg : scalar (M+1) (η s) (v s) ≠ 0)
    (hρ : ∀ n, ContinuousAt (fun z => ρ z n * (ρ z n)ᴴ) s)
    (hc : 0 < C) (hcut : ∀ z, Cut (ρ z) C) (hm : Middle R) (hf : Refresh (ρ s) R e)
    (he : ∀ d, 0 < d → Tendsto (e d) atTop (𝓝 0)) (hne : ∀ d n, 0 ≤ e d n)
    (ho : ∀ n (p : Equiv.Perm (Fin n)) (i j : Coord (M+1)),
      ‖entry (M+1) (η s) (v s) p i j‖ ≤ H)
    (hγ : 0 < γ) (hs : ∀ n (p : Equiv.Perm (Fin n)) (i j : Coord (M+1)),
      meanSq (entry (M+1) (η s) (v s) p i j) ≤ B * exp (-γ*n)) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ z in 𝓝 s, ∀ (n : ℕ) (r : Bool) (i j : Coord (M+1)),
      let A := entry (M+1) (η z) (v z) (order r n) i j
      freeNorm (ρ z) A + freeNorm (ρ z) Aᴴ ≤ B * exp (-γ*n) := by
  have ht := maximum_zero hm hf he hne (bounded_from_entry ho) hγ hs
  obtain ⟨B',γ',hB',hγ',h⟩ := local_decay_of_cut (s:=s)
    (f:=fun z => maximum (ρ z) M (η z) (v z)) (K:=fun _ => √(ScalarQuotient.size M * C))
    (fun _ _ => sqrt_nonneg _) (fun z => maximum_cut hc (hcut z) M _ _) ht
    (fun n => maximum_continuous ha hw hg n (hρ n)) continuousAt_const
  exact ⟨2*B',γ',by positivity,hγ',h.mono (fun z hz n => pair_bound (hz n))⟩

#print axioms bounded_from_entry
#print axioms maximum_continuous
#print axioms local_free_decay
end
end XXZ.AnnalsGibbs.Product.Rational
end
