import AnnalsGibbs.GenericBasis
import AnnalsGibbs.GenericCreation

/-! The concrete creation matrices of the inhomogeneous chain are
normalized by extracting sinh η from each auxiliary down-to-up entry.
For the periodic chain use k=1. For open ends k is b₋, with the ratio
-2g₋/[1] treated as a parameter. -/
noncomputable section
open Filter Matrix Complex
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic

variable {L M : ℕ} {X J : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

structure Chain (X : Type) (L : ℕ) where
  η : X → ℂ
  θ : X → Fin L → ℂ
  sites : List (Fin L)
  reflected : Bool
  k : X × ℂ → ℂ

namespace Chain

variable (P : Chain X L) {x : X}

def back := if P.reflected then P.sites.reverse else []

def argument (s : Sector L M) (p : Params X s) (i : s.val) : ℂ :=
  P.θ p.1 i.val + p.2 i - P.η p.1 / 2

def B (s : Sector L M) (p : Params X s) (i : s.val) : Op L :=
  let u := P.argument s p i
  Block.creation P.sites P.back (P.η p.1) u (P.k (p.1,u)) (P.k (p.1,-u)) (P.θ p.1)

structure Conditions (x : X) : Prop where
  all : ∀ i, i ∈ P.sites
  nodup : P.sites.Nodup
  zero : P.η x = 0
  analytic : AnalyticAt ℂ P.η x
  varies : ∃ᶠ t in 𝓝 x, sinh (P.η t) ≠ 0
  shifts : ∀ i, AnalyticAt ℂ (fun t => P.θ t i) x
  diff : ∀ i j, j ≠ i → sinh (P.θ x i - P.θ x j) ≠ 0
  sum : P.reflected = true → ∀ i j, sinh (P.θ x i + P.θ x j) ≠ 0
  up : ∀ i, ContinuousAt P.k (x,P.θ x i) ∧ P.k (x,P.θ x i) ≠ 0
  down : ∀ i, ContinuousAt P.k (x,-P.θ x i) ∧ P.k (x,-P.θ x i) ≠ 0

variable {P}

theorem Conditions.continuous (h : P.Conditions x) (s : Sector L M) :
    ContinuousAt (P.B s) (x,0) := by
  apply continuousAt_pi.mpr
  intro i
  have he : ContinuousAt (fun p : Params X s => P.η p.1) (x,0) :=
    h.analytic.continuousAt.comp continuousAt_fst
  have ht (j) : ContinuousAt (fun p : Params X s => P.θ p.1 j) (x,0) :=
    (h.shifts j).continuousAt.comp (f := fun p : Params X s => p.1) (x := (x,0)) continuousAt_fst
  have hu : ContinuousAt (fun p => P.argument s p i) (x,0) :=
    ((ht i.val).add ((continuous_apply i).continuousAt.comp continuousAt_snd)).sub
      (he.div_const 2)
  have hz : P.argument s (x,0) i = P.θ x i.val := by simp [argument,h.zero]
  exact Block.continuous_creation _ _ he hu
    ((h.up i.val).1.comp_of_eq (continuousAt_fst.prodMk hu) (by simp [hz]))
    ((h.down i.val).1.comp_of_eq (continuousAt_fst.prodMk hu.neg) (by simp [hz])) ht

theorem Conditions.lowering (h : P.Conditions x) (s : Sector L M) (i : s.val) :
    ∃ a : ℂ, a ≠ 0 ∧ P.B s (x,0) i = a • lower i.val := by
  have hp : ∀ j ∈ P.back, sinh (P.θ x i.val + P.θ x j) ≠ 0 := by
    by_cases hr : P.reflected = true
    · exact fun j _ => h.sum hr _ j
    · simp [back,hr]
  simpa [B,argument,h.zero] using Block.creation_zero h.nodup (h.all i.val)
    (h.up i.val).2 (h.down i.val).2 (fun j _ => h.diff _ j) hp

variable [Fintype J] {E : X → Equation J}
  {H : X → ℂ → Matrix (Sector L M) (Sector L M) ℂ}

/-- An implementation of the data for both TQ assertions. -/
def Conditions.data (h : P.Conditions x) (F : ∀ s : Sector L M, System X s.val)
    (same : ∀ s, (F s).η = P.η) (reg : ∀ s, Regular (F s) x)
    (act : ∀ s, OnShell E H s (F s) (P.B s) x) : Data E H x :=
  ⟨P.η,h.analytic,h.varies,F,same,reg,P.B,h.continuous,h.lowering,act⟩

#print axioms Conditions.continuous
#print axioms Conditions.lowering
end Chain
end XXZ.AnnalsGibbs.Q.Generic
