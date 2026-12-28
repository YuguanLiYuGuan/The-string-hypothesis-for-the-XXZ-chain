import ProofSeparateABA
import ProofRegularOpen

/-! The regular solutions near the distinct-site point keep different
root multisets. The derivative with respect to all roots remains invertible
on the very same neighbourhood as the Bethe frame. -/
noncomputable section
namespace XXZ.Annals55.Separate
open Complex Matrix Filter
open AnnalsGibbs.Q.Generic
open scoped Topology
set_option maxHeartbeats 950000

variable {L M : ℕ}

private theorem subset {Y : ℂ → ℂ} {v : Roots L M} (s t : Sector L M)
    (h : ∀ i : s.val, ∀ j : t.val, i.val ≠ j.val → Y (v s i) ≠ Y (v t j))
    (he : table Y (v s) = table Y (v t)) : s.val ⊆ t.val := by
  intro a ha
  let i : s.val := ⟨a,ha⟩
  have hm : Y (v s i) ∈ table Y (v s) :=
    Multiset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩
  rw [he] at hm
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hm
  have he' : a = j.val := by
    by_contra hn
    exact h i j hn hj.symm
  exact he'.symm ▸ j.property

/-- Each cross-index inequality is a separate nonvanishing condition. -/
theorem tables {Y : ℂ → ℂ} {v : Roots L M}
    (h : ∀ s t : Sector L M, ∀ i : s.val, ∀ j : t.val, i.val ≠ j.val → Y (v s i) ≠ Y (v t j)) :
    Function.Injective (fun s => table Y (v s)) := by
  intro s t he
  exact Subtype.ext (Finset.Subset.antisymm (subset s t (h s t) he) (subset t s (h t s) he.symm))

variable {Z J : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
  [Fintype J] {x : Z} {E : Z → AnnalsGibbs.Q.Equation J}
  {H : Z → ℂ → Matrix (Sector L M) (Sector L M) ℂ}

/-- Data.full with the same witness, keeping additional properties of
the roots and distinctness of the corresponding multisets. -/
def marked (d : Data E H x)
    (V : ∀ s : Sector L M, Params Z s → s.val → ℂ)
    (Y : Z → ℂ → ℂ) (R : ∀ s : Sector L M, Params Z s → Prop) (t : Z) :=
  sinh (d.η t) ≠ 0 ∧ ∃ z : Roots L M,
    let B (s : Sector L M) := vector s (d.C s (t,z s))
    LinearIndependent ℂ B ∧
    Function.Injective (fun s => table (Y t) (V s (t,z s))) ∧
    (∀ s t' : Sector L M, ∀ i : s.val, ∀ j : t'.val, i.val ≠ j.val →
       Y t (V s (t,z s) i) ≠ Y t (V t' (t,z t') j)) ∧
    ∀ s : Sector L M, R s (t,z s) ∧
      Allowed (d.F s) (t,z s) ∧
      (fderiv ℂ (d.F s).res (t,z s) ∘L ContinuousLinearMap.inr ℂ Z (s.val → ℂ)).IsInvertible ∧
      ∃ (τ : ℂ → ℂ) (q : J → ℂ), (∀ u, H t u *ᵥ B s = τ u • B s) ∧
        q ≠ 0 ∧ ((E t).withEigenvalue τ).TQ ((E t).eval q)

omit [CompleteSpace Z] in
theorem marked.full {d : Data E H x}
    {V : ∀ s : Sector L M, Params Z s → s.val → ℂ}
    {Y : Z → ℂ → ℂ} {R : ∀ s : Sector L M, Params Z s → Prop} {t : Z}
    (h : marked d V Y R t) : d.full t := by
  obtain ⟨hn,z,hi,_,_,hf⟩ := h
  exact ⟨hn,z,hi,fun s => (hf s).2⟩

theorem branches (d : Data E H x)
    (V : ∀ s : Sector L M, Params Z s → s.val → ℂ)
    (Y : Z → ℂ → ℂ)
    (hc : ∀ (s : Sector L M) (i : s.val),
      ContinuousAt (fun p : Params Z s => Y p.1 (V s p i)) (x,0))
    (hy : ∀ s t : Sector L M, ∀ i : s.val, ∀ j : t.val, i.val ≠ j.val →
        Y x (V s (x,0) i) ≠ Y x (V t (x,0) j))
    (R : ∀ s : Sector L M, Params Z s → Prop)
    (hR : ∀ s, ∀ᶠ p in 𝓝 (x,(0 : s.val → ℂ)),
      Allowed (d.F s) p → vector s (d.C s p) ≠ 0 → R s p) :
    ∀ᶠ y in 𝓝 x, sinh (d.η y) ≠ 0 → marked d V Y R y := by
  classical
  choose z hz ha he using fun s => (d.regular s).branch
  let B := fun (s : Sector L M) (t : Z) => d.C s (t,z s t)
  have ht (s) : Tendsto (fun t => (t,z s t)) (𝓝 x) (𝓝 (x,0)) := by
    simpa only [hz s,id_eq] using (continuousAt_id.prodMk (ha s).continuousAt).tendsto
  have hb (s) : ContinuousAt (B s) x := (d.continuous s).comp_of_eq
    (continuousAt_id.prodMk (ha s).continuousAt) (by simp [hz s])
  have hi := vectors_independent B hb (by simpa only [B,hz] using d.lowering)
  have ho := eventually_all.mpr fun s => (ht s).eventually (d.action s)
  have hr := eventually_all.mpr fun s => (ht s).eventually
    ((hR s).and (d.regular s).nearby_jacobian)
  let g (s : Sector L M) (i : s.val) (t : Z) := Y t (V s (t,z s t) i)
  have hg (s : Sector L M) (i : s.val) :
      Tendsto (g s i) (𝓝 x) (𝓝 (Y x (V s (x,0) i))) := (hc s i).tendsto.comp (ht s)
  have hn : ∀ᶠ y in 𝓝 x, ∀ s t : Sector L M, ∀ i : s.val, ∀ j : t.val, i.val ≠ j.val →
      g s i y ≠ g t j y := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun t =>
      eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases heq : i.val = j.val
    · exact Eventually.of_forall fun _ hne => (hne heq).elim
    filter_upwards [((hg s i).sub (hg t j)).eventually_ne (sub_ne_zero.mpr (hy s t i j heq))]
      with y hh _
    exact sub_ne_zero.mp hh
  filter_upwards [hi,hr,hn,ho,eventually_all.mpr he] with y hiy hry hny hoy hey hη
  refine ⟨hη,fun s => z s y,hiy,tables (v := fun s => V s (y,z s y)) hny,hny,fun s => ?_⟩
  have hn' : sinh ((d.F s).η y) ≠ 0 := by rw [d.same]; exact hη
  have h := (hey s).2 hn'
  exact ⟨(hry s).1 h (hiy.ne_zero s),h,(hry s).2,hoy s hn' h (hiy.ne_zero s)⟩

omit [CompleteSpace Z] in
theorem open_locus (d : Data E H x) {A : Z → Prop}
    (ha : ∀ᶠ y in 𝓝 x, sinh (d.η y) ≠ 0 → A y) :
    ∃ p, ∀ᶠ y in 𝓝 p, A y := by
  have hv : ∀ᶠ t in 𝓝 x, ContinuousAt (fun z => sinh (d.η z)) t :=
    (analyticAt_sinh.comp d.analytic).eventually_analyticAt.mono fun _ h => h.continuousAt
  obtain ⟨p,hn,hn',hf⟩ := (d.varies.and_eventually (hv.and ha.eventually_nhds)).exists
  exact ⟨p,(hn'.eventually_ne hn).mp hf⟩

#print axioms branches
#print axioms marked.full
end XXZ.Annals55.Separate

