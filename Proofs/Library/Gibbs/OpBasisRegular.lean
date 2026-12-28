import AnnalsGibbs.OpenContinuous
import AnnalsGibbs.GenericResult

/-! At zero anisotropy the two root sums reduce to sums of site
parameters. This includes the repeated index in the factors t and r. -/
noncomputable section
open Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L N : ℕ} {Z : Type} {P : Chain Z L}

theorem creation_open (hs : P.reflected = true) (q : Z → ℂ)
    (hk : P.k = fun z => b (q z.1) z.2) (s : Sector L N) (p : Params Z s) :
    P.B s p = fun i => creation P.sites (P.η p.1) (P.θ p.1) (q p.1) (P.argument s p i) := by
  funext i
  simp only [Chain.B,Chain.back,hs,ite_true,hk,creation]

variable [NormedAddCommGroup Z] [NormedSpace ℂ Z] {x : Z}

set_option maxHeartbeats 1300000 in
theorem regular_near (h : P.Conditions x) (hs : P.reflected = true) (s : Sector L N) :
    ∀ᶠ p in 𝓝 (x,(0 : s.val → ℂ)),
      (∀ i j, i ≠ j → Regular (P.η p.1) (P.argument s p i) (P.argument s p j)) ∧
      (∀ i, t (P.η p.1) (P.argument s p i) ≠ 0) ∧
      (∀ i, r (P.η p.1) (P.argument s p i) ≠ 0) := by
  let u := fun (i : s.val) (p : Params Z s) => P.argument s p i
  have he : ContinuousAt (fun p : Params Z s => P.η p.1) (x,0) :=
    h.analytic.continuousAt.comp continuousAt_fst
  have hu (i) : ContinuousAt (u i) (x,0) :=
    (((h.shifts i.val).continuousAt.comp
      (f := fun p : Params Z s => p.1) (x := (x,0)) continuousAt_fst).add
        ((continuous_apply i).continuousAt.comp continuousAt_snd)).sub (he.div_const 2)
  have hz (i) : u i (x,0) = P.θ x i.val := by simp [u,Chain.argument,h.zero]
  have hn {f : Params Z s → ℂ} (hf : ContinuousAt f (x,0)) (h0 : sinh (f (x,0)) ≠ 0) :
      ∀ᶠ p in 𝓝 (x,(0 : s.val → ℂ)), sinh (f p) ≠ 0 :=
    (continuous_sinh.continuousAt.comp hf).eventually_ne h0
  have ht (i) : ∀ᶠ p in 𝓝 (x,(0 : s.val → ℂ)), t (P.η p.1) (u i p) ≠ 0 :=
    hn (f := fun p => u i p + u i p + P.η p.1) (((hu i).add (hu i)).add he) (by simpa only [hz,h.zero,add_zero] using h.sum hs i.val i.val)
  have hr (i) : ∀ᶠ p in 𝓝 (x,(0 : s.val → ℂ)), r (P.η p.1) (u i p) ≠ 0 :=
    hn (f := fun p => u i p + u i p + P.η p.1 + P.η p.1) ((((hu i).add (hu i)).add he).add he)
      (by simpa only [hz,h.zero,add_zero] using h.sum hs i.val i.val)
  have hp (i j : s.val) : ∀ᶠ p in 𝓝 (x,(0 : s.val → ℂ)),
      i ≠ j → Regular (P.η p.1) (u i p) (u j p) := by
    by_cases e : i = j
    · exact Eventually.of_forall fun _ hij => (hij e).elim
    have hd := h.diff i.val j.val (fun k => e (Subtype.ext k.symm))
    have ha := h.sum hs i.val j.val
    filter_upwards [hn (f := fun p => u i p - u j p) ((hu i).sub (hu j)) (by simpa only [hz] using hd),
      hn (f := fun p => u i p + u j p + P.η p.1) (((hu i).add (hu j)).add he) (by simpa only [hz,h.zero,add_zero] using ha),
      hn (f := fun p => u i p + u j p) ((hu i).add (hu j)) (by simpa only [hz] using ha),
      hn (f := fun p => u i p - u j p + P.η p.1) (((hu i).sub (hu j)).add he) (by simpa only [hz,h.zero,add_zero] using hd),
      ht j,hr i,hr j] with p h₁ h₂ h₃ h₄ h₅ h₆ h₇ _
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  exact (eventually_all.mpr fun i => eventually_all.mpr (hp i)).and
    ((eventually_all.mpr ht).and (eventually_all.mpr hr))

#print axioms creation_open
#print axioms regular_near
end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
end
