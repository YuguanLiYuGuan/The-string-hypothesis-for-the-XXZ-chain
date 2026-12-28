import StringsIX.SpanJet
import StringsIX.ResonanceBasis

/-! The auxiliary dimension is fixed. The matrix sizes and the number of
summands in each product may grow with the chain length. -/
noncomputable section
namespace XXZ.StringsIX.Sampling
open Finset Filter
open scoped Topology
set_option maxHeartbeats 1100000
variable {I J : Type} {b : ℝ}

variable {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
abbrev Entries (S : ℕ → Type) := Σ n, S n × S n
abbrev Block (S : ℕ → Type) (n : ℕ) := Matrix (S n) (S n) ℂ

def Static (b : ℝ) (F : ∀ n, ℝ → Block S n) :=
  Family b (fun p : Entries S => fun x => F p.1 x p.2.1 p.2.2)

namespace Static
variable {F G : ∀ n, ℝ → Block S n} {a : ℕ → ℝ → ℂ}

theorem const (F : ∀ n, Block S n) : Static b (fun n _ => F n) :=
  Family.const (fun p : Entries S => F p.1 p.2.1 p.2.2)

theorem congr (h : Static b F) (e : ∀ n x, F n x = G n x) : Static b G := by
  have he : F = G := by funext n x; exact e n x
  rwa [← he]

theorem add (h : Static b F) (g : Static b G) :
    Static b (fun n x => F n x + G n x) := Family.add h g

theorem sub (h : Static b F) (g : Static b G) :
    Static b (fun n x => F n x - G n x) := Family.sub h g

theorem scale (h : Static b F) (c : Family b a) :
    Static b (fun n x => a n x • F n x) :=
  Family.mul (c.pre (fun p : Entries S => p.1)) h

theorem mul (h : Static b F) (g : Static b G) :
    Static b (fun n x => F n x * G n x) := by
  let K (p : Entries S) := S p.1
  exact Family.total (K:=K) (f:=fun p k x =>
    F p.1 x p.2.1 k * G p.1 x k p.2.2)
    (Family.mul (Family.pre h (fun p : Sigma K => ⟨p.1.1,p.1.2.1,p.2⟩))
      (Family.pre g (fun p : Sigma K => ⟨p.1.1,p.2,p.1.2.2⟩)))

end Static

#print axioms Static.scale
#print axioms Static.mul

def Moving (b : ℝ) (F : ∀ n, ℝ → ℂ → Block S n) :=
  Jet b (fun p : Entries S => fun x z => F p.1 x z p.2.1 p.2.2)

namespace Moving
variable {F G : ∀ n, ℝ → ℂ → Block S n} {a : ℕ → ℝ → ℂ → ℂ}

theorem const (F : ∀ n, Block S n) : Moving b (fun n _ _ => F n) :=
  Jet.const (fun p : Entries S => F p.1 p.2.1 p.2.2)

theorem congr (h : Moving b F) (e : ∀ n x z, F n x z = G n x z) : Moving b G := by
  have he : F = G := by funext n x z; exact e n x z
  rwa [← he]

theorem add (h : Moving b F) (g : Moving b G) :
    Moving b (fun n x z => F n x z + G n x z) := Jet.add h g

theorem sub (h : Moving b F) (g : Moving b G) :
    Moving b (fun n x z => F n x z - G n x z) := Jet.sub h g

theorem scale (h : Moving b F) (c : Jet b a) :
    Moving b (fun n x z => a n x z • F n x z) :=
  Jet.mul (c.pre (fun p : Entries S => p.1)) h

theorem mul (h : Moving b F) (g : Moving b G) :
    Moving b (fun n x z => F n x z * G n x z) := by
  let K (p : Entries S) := S p.1
  exact Jet.total (K:=K) (f:=fun p k x z =>
    F p.1 x z p.2.1 k * G p.1 x z k p.2.2)
    (Jet.mul (Jet.pre h (fun p : Sigma K => ⟨p.1.1,p.1.2.1,p.2⟩))
      (Jet.pre g (fun p : Sigma K => ⟨p.1.1,p.2,p.1.2.2⟩)))

end Moving

#print axioms Moving.scale
#print axioms Moving.mul


theorem Moving.val {F : ∀ n, ℝ → ℂ → Block S n} (h : Moving b F) :
    Static b (fun n x => F n x 0) := Jet.v h

theorem Moving.slope {F : ∀ n, ℝ → ℂ → Block S n} (h : Moving b F) :
    Static b (fun n x => Resonance.derivM (F n x)) := Jet.d h

#print axioms Moving.slope
end XXZ.StringsIX.Sampling
end
