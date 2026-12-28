import ProofCoordinate
import AnnalsGibbs.FactorFamily
import AnnalsGibbs.OpBasisFamily
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
02_spectrum.tex:216–224, vector and determinant conditions. Use a single
coordinate map Z for all entries, all roots, and all columns of the table.
The spin products act on the full space and are restricted only at readout.
-/

set_option autoImplicit false
noncomputable section
namespace XXZ.Annals55.Coordinate
open XXZ.AnnalsGibbs.Q.Generic

variable {X σ : Type} {Z : X → σ → ℂ} {L M : ℕ}

def Entries {ι κ : Type} (Z : X → σ → ℂ) (P : X → Matrix ι κ ℂ) : Prop :=
  ∀ i j, Poly Z fun x => P x i j

namespace Entries
variable {ι κ ν : Type} {P Q : X → Matrix ι κ ℂ} {a : X → ℂ}

theorem const (Z : X → σ → ℂ) (F : Matrix ι κ ℂ) :
    Entries Z (fun _ => F) := fun i j => Poly.const Z (F i j)

theorem add (h : Entries Z P) (h' : Entries Z Q) :
    Entries Z (fun x => P x + Q x) := fun i j => (h i j).add (h' i j)

theorem smul (h : Entries Z P) (ha : Poly Z a) :
    Entries Z (fun x => a x • P x) := fun i j => ha.mul (h i j)

theorem mul [Fintype κ] {T : X → Matrix κ ν ℂ} (h : Entries Z P) (h' : Entries Z T) :
    Entries Z (fun x => P x * T x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Poly.sum Finset.univ fun k _ => (h i k).mul (h' k j)

theorem diagonal [DecidableEq ι] {d : X → ι → ℂ} (h : ∀ i, Poly Z fun x => d x i) :
    Entries Z (fun x => Matrix.diagonal (d x)) := by
  intro i j
  by_cases he : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact h i
  · simp only [Matrix.diagonal_apply_ne _ he]
    exact Poly.const Z _

/-- Determinant over one collection of coordinates, by the Leibniz formula. -/
theorem determinant [Fintype ι] [DecidableEq ι] {A : X → Matrix ι ι ℂ} (h : Entries Z A) :
    Poly Z (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  refine Poly.sum Finset.univ fun p _ => ?_
  exact (Poly.const Z _).mul (Poly.prod Finset.univ fun i _ => h (p i) i)

end Entries

structure BlockEntries (Z : X → σ → ℂ) (P : X → Block L) : Prop where
  a : Entries Z (fun x => (P x).A)
  b : Entries Z (fun x => (P x).B)
  c : Entries Z (fun x => (P x).C)
  d : Entries Z (fun x => (P x).D)

namespace BlockEntries
variable {P Q : X → Block L} {r η u a d : X → ℂ}

theorem join (h : BlockEntries Z P) (h' : BlockEntries Z Q) (hr : Poly Z r) :
    BlockEntries Z (fun x => Block.join (r x) (P x) (Q x)) :=
  ⟨(h.a.mul h'.a).add ((h.b.mul h'.c).smul (hr.mul hr)),
    (h.a.mul h'.b).add (h.b.mul h'.d),
    (h.c.mul h'.a).add (h.d.mul h'.c),
    (h.d.mul h'.d).add ((h.c.mul h'.b).smul (hr.mul hr))⟩

theorem ends (L : ℕ) (ha : Poly Z a) (hd : Poly Z d) :
    BlockEntries Z (fun x => Block.ends L (a x) (d x)) :=
  ⟨(Entries.const Z (1 : Op L)).smul ha, Entries.const Z (0 : Op L),
    Entries.const Z (0 : Op L), (Entries.const Z (1 : Op L)).smul hd⟩

theorem site (i : Fin L) (he : Mode Z η) (hu : Mode Z u) :
    BlockEntries Z (fun x => Block.site i (η x) (u x)) := by
  have h := hu.sinh
  have h' := (hu.add he).sinh
  refine ⟨Entries.diagonal (d := fun x s => if i ∈ s then Complex.sinh (u x) else
      Complex.sinh (u x + η x)) ?_, Entries.const Z (lower i), Entries.const Z (Matrix.transpose (lower i)),
    Entries.diagonal (d := fun x s => if i ∈ s then Complex.sinh (u x + η x) else Complex.sinh (u x)) ?_⟩
  · intro s
    by_cases hi : i ∈ s
    · simpa only [ite_eq_left hi] using h
    · simpa only [ite_eq_right hi] using h'
  · intro s
    by_cases hi : i ∈ s
    · simpa only [ite_eq_left hi] using h'
    · simpa only [ite_eq_right hi] using h

theorem row (hp : BlockEntries Z P) (he : Mode Z η) {v : X → Fin L → ℂ}
    (hv : ∀ i, Mode Z fun x => v x i) (l : List (Fin L)) :
    BlockEntries Z (fun x => Block.row (η x) (v x) (P x) l) := by
  induction l with
  | nil => exact hp
  | cons i l ih => exact (site i he (hv i)).join ih he.sinh

end BlockEntries

/-- The creation matrix with the factor sinh η removed as in Generic.Block.full.
No division by that factor occurs here. -/
theorem creation_poly (l r : List (Fin L)) {η u a d : X → ℂ} {θ : X → Fin L → ℂ}
    (he : Mode Z η) (hu : Mode Z u) (ha : Poly Z a) (hd : Poly Z d) (ht : ∀ j, Mode Z (fun x => θ x j)) :
    Entries Z (fun x => Block.creation l r (η x) (u x) (a x) (d x) (θ x)) := by
  have h₁ := (BlockEntries.ends L (Poly.const Z 1) (Poly.const Z 1)).row he
    (v := fun x j => u x + θ x j) (fun j => hu.add (ht j)) r
  have h₂ := (BlockEntries.ends L ha hd).join h₁ he.sinh
  exact (h₂.row he (v := fun x j => u x - θ x j) (fun j => hu.sub (ht j)) l).b

theorem vector_poly (s : Sector L M) {C : X → s.val → Op L}
    (hc : ∀ i, Entries Z fun x => C x i) (t : Sector L M) :
    Poly Z (fun x => vector s (C x) t) := by
  have hp (l : List s.val) : Entries Z fun x => (l.map (C x)).prod := by
    induction l with
    | nil => exact Entries.const Z (1 : Op L)
    | cons i l ih => exact (hc i).mul ih
  unfold vector
  simp only [Matrix.mulVec_single_one]
  exact hp Finset.univ.toList t.val ∅

/-- The actual matrix has one column per sector configuration, also when
M = 0. No ordering of the noncommuting factors has been changed. -/
theorem vector_det_poly {C : ∀ s : Sector L M, X → s.val → Op L}
    (hc : ∀ s i, Entries Z fun x => C s x i) :
    Poly Z (fun x => (Matrix.of fun t s : Sector L M => vector s (C s x) t).det) := by
  apply Entries.determinant
  exact fun t s => vector_poly s (hc s) t

theorem det_ne_iff_independent (C : ∀ s : Sector L M, s.val → Op L) :
    (Matrix.of fun t s : Sector L M => vector s (C s) t).det ≠ 0 ↔
      LinearIndependent ℂ (fun s => vector s (C s)) := by
  let A := Matrix.of fun t s : Sector L M => vector s (C s) t
  change A.det ≠ 0 ↔ LinearIndependent ℂ A.col
  rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- A single polynomial tests the full basis condition. -/
theorem vector_nonvanishing {C : ∀ s : Sector L M, X → s.val → Op L}
    (hc : ∀ s i, Entries Z fun x => C s x i) :
    ∃ P : MvPolynomial σ ℂ, ∀ x,
      MvPolynomial.eval (Z x) P = (Matrix.of fun t s : Sector L M => vector s (C s x) t).det ∧
      (MvPolynomial.eval (Z x) P ≠ 0 ↔ LinearIndependent ℂ (fun s => vector s (C s x))) := by
  obtain ⟨P, hP⟩ := vector_det_poly hc
  exact ⟨P, fun x => ⟨hP x, by rw [hP]; exact det_ne_iff_independent (fun s => C s x)⟩⟩

/-- The two boundary values are inputs here. The shifted argument is
θᵢ+zᵢ−η/2 in the same coordinates used by Generic.Chain.B. -/
theorem chain_creation_poly {Y : Type} (P : Chain Y L) (s : Sector L M) (q : X → Params Y s)
    (he : Mode Z fun x => P.η (q x).1) (ht : ∀ j, Mode Z fun x => P.θ (q x).1 j)
    (hu : ∀ i, Mode Z fun x => P.argument s (q x) i)
    (ha : ∀ i, Poly Z fun x => P.k ((q x).1, P.argument s (q x) i))
    (hd : ∀ i, Poly Z fun x => P.k ((q x).1, -P.argument s (q x) i)) (i : s.val) :
    Entries Z (fun x => P.B s (q x) i) :=
  creation_poly P.sites P.back (θ := fun x => P.θ (q x).1) he (hu i) (ha i) (hd i) ht

theorem periodic_entries (l : List (Fin L)) (q : X → ABA.Parameters L)
    (z : ∀ s : Sector L M, X → s.val → ℂ)
    (he : Mode Z fun x => (q x).1) (ht : ∀ j, Mode Z fun x => (q x).2.1 j)
    (hu : ∀ s i, Mode Z fun x => (ABA.family l).argument s (q x,z s x) i)
    (s : Sector L M) (i : s.val) :
    Entries Z fun x => (ABA.family l).B s (q x,z s x) i :=
  chain_creation_poly (ABA.family l) s (fun x => (q x,z s x)) he ht (hu s)
    (fun _ => Poly.const Z 1) (fun _ => Poly.const Z 1) i

/-- Only the inner boundary ratio appears in the creation operator. -/
theorem open_entries (l : List (Fin L)) (q : X → ABA.Open.Parameters L)
    (z : ∀ s : Sector L M, X → s.val → ℂ)
    (he : Mode Z fun x => (q x).1) (ht : ∀ j, Mode Z fun x => (q x).2.1 j)
    (hk : Poly Z fun x => (q x).2.2.2)
    (hu : ∀ s i, Mode Z fun x => (ABA.Open.family l).argument s (q x,z s x) i)
    (s : Sector L M) (i : s.val) :
    Entries Z fun x => (ABA.Open.family l).B s (q x,z s x) i :=
  chain_creation_poly (ABA.Open.family l) s (fun x => (q x,z s x)) he ht (hu s)
    (fun j => (hu s j).cosh.add (hk.mul (hu s j).sinh))
    (fun j => (hu s j).neg.cosh.add (hk.mul (hu s j).neg.sinh)) i

theorem chain_argument_mode {Y : Type} (P : Chain Y L) (s : Sector L M) (q : X → Y)
    (z : X → s.val → ℂ) (he : Mode Z fun x => P.η (q x)/2)
    (ht : ∀ j, Mode Z fun x => P.θ (q x) j) (hz : ∀ i, Mode Z fun x => z x i) (i : s.val) :
    Mode Z fun x => P.argument s (q x,z x) i :=
  ((ht i.val).add (hz i)).sub he

#print axioms creation_poly
#print axioms vector_poly
#print axioms vector_det_poly
#print axioms vector_nonvanishing
#print axioms chain_creation_poly
#print axioms periodic_entries
#print axioms open_entries
end XXZ.Annals55.Coordinate
