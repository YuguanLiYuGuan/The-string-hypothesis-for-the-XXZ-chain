import XXZ.PhaseThreeRadiusAnchor
import XXZ.BetheSpectralApproximation
import Mathlib.LinearAlgebra.Lagrange

/-! Step 28 real §6. Explicit hypotheses representing two results of the
Lean 4.19 development. The intermediate compatibility test is an arbitrary
relation shared by transport and separation. All the graph, projection,
Baxter and transfer definitions retain their concrete meaning.
See checks/radius_route.md for the source statements. -/
noncomputable section
open Polynomial Matrix Complex Filter Set
open scoped Classical
namespace XXZ.Arithmetic.Exterior
open Step33

variable {n : ℕ} {η : ℂ} {P : ℂ[X]} {Y : Set ℂ}

abbrev Coords (n : ℕ) := Fin (2*n+1) → ℂ

def encode (n : ℕ) (P : ℂ[X]) : Coords n := fun i => P.eval (i.val:ℂ)

def recover (n : ℕ) (v : Coords n) : ℂ[X] :=
  Lagrange.interpolate Finset.univ (fun i : Fin (2*n+1) => (i.val:ℂ)) v

def graph (n : ℕ) (Y : Set ℂ) : Set (Y × Coords n) :=
  {p | PhysicalLine n p.1.val (recover n p.2)}

theorem index_injective (n : ℕ) :
    Function.Injective (fun i : Fin (2*n+1) => (i.val:ℂ)) := by
  intro i j h
  apply Fin.ext
  change (i.val:ℂ) = (j.val:ℂ) at h
  exact_mod_cast h

theorem code (v : Coords n) : encode n (recover n v) = v := by
  funext i
  exact Lagrange.eval_interpolate_at_node v (index_injective n).injOn (Finset.mem_univ i)

theorem encoded (line : PhysicalLine n η P) : recover n (encode n P) = P := by
  obtain ⟨_,_,_,_,_,hd,_⟩ := line
  symm
  apply Lagrange.eq_interpolate (index_injective n).injOn
  rw [Finset.card_univ,Fintype.card_fin]
  apply degree_le_natDegree.trans_lt
  exact_mod_cast hd.trans_lt (Nat.lt_succ_self _)

def atChar (h : η ∈ Y) (line : PhysicalLine n η P) : graph n Y :=
  ⟨(⟨η,h⟩,encode n P),by
    change PhysicalLine n η (recover n (encode n P))
    rwa [encoded line]⟩

/-- PhysicalBaxterGraphLine.factor_of_line, in the form used by
FusionPhysicalAngularBlockProjection.member. -/
theorem member (line : PhysicalLine n η P) : P ∈ (baxter n η).charpoly.roots := by
  obtain ⟨v,_,hv,_,_,_,_,he⟩ := line
  apply (mem_roots (Matrix.charpoly_monic _).ne_zero).mpr
  apply Polynomial.funext
  intro y
  have hm := (Bethe.spectral_root_iff (value n η y) (P.eval y)).mpr
    ((WallExchange.spectrum_mulVec_iff _ _).mpr ⟨v,hv,he y⟩)
  rw [eval_zero]
  change evalRingHom y ((baxter n η).charpoly.eval P) = 0
  rw [← eval₂_at_apply,eval₂_eq_eval_map,← Matrix.charpoly_map]
  exact isRoot_of_mem_roots hm

theorem atChar_of_point (x : graph n Y) (b : Y) (h : x.val.1 = b) :
    ∃ Q : ℂ[X], ∃ q : PhysicalLine n b.val Q, atChar b.property q = x := by
  subst b
  exact ⟨recover n x.val.2,x.property,Subtype.ext (Prod.ext rfl (code x.val.2))⟩

abbrev Test := ℕ → ℝ → ℂ[X] → ℂ[X] → Prop

/-- Only the specializations Y ⊆ ℂ, η = Subtype.val are used.
Take C n a A B = Compatible n (fun _ => (a : ℂ)) (pair A B)
in the old project. -/
structure Legacy (C : Test) : Prop where
  transport_eleven : ∀ {n : ℕ}, 0 < n → ∀ {b : ℂ}, ‖exp (-b)‖ ≤ 1/4294967296 →
    ∀ t : ℝ, ∃ Y : Set ℂ, IsCompact Y ∧ IsPreconnected Y ∧
      (∀ z ∈ Y, ‖exp (-z)‖ < 1) ∧ b ∈ Y ∧
      ∃ a : ℝ, t < a ∧ ∃ ha : (a:ℂ) ∈ Y,
      ∀ (A B : ℂ[X]) (p : PhysicalLine n a A) (q : PhysicalLine n a B),
        connectedComponent (atChar ha p) = connectedComponent (atChar ha q) → C n a A B
  separated : ∀ {n : ℕ}, 0 < n →
    ∀ᶠ a : ℝ in atTop, ∀ A B : ℂ[X], PhysicalLine n a A → PhysicalLine n a B →
      C n a A B → A = B

end XXZ.Arithmetic.Exterior
