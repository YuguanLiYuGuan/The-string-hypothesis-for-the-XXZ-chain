import ReadCycLimit
import ReadHighAction

/-! Read the two ordered L products on a single physical matrix entry.
The equality on amplitudes implies equality of matrices on Vₙ ⊗ E. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends.Reading.Cyc
open Complex Step61.Site.Fusion Matrix Filter
open scoped Topology

variable (c : Resonance.Model)

abbrev Blocks (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) (Mat c.s)

def first (n : ℕ) (e r w : ℂ) (x y : Bool) : Blocks c n :=
  Matrix.of fun i j => ∑ z : Bool,
    Spin.Pass.block n (c.eta 0) w z y i j • step c e r x z

def second (n : ℕ) (e r w : ℂ) (x y : Bool) : Blocks c n :=
  Matrix.of fun i j => ∑ z : Bool,
    Spin.Pass.block n (c.eta 0) w x z i j • step c e r z y

theorem blocks {n : ℕ} (e v r w : ℂ)
    (h : ∀ f : Amps c n, auxiliary c e v (extra c e r (physical c w f)) =
      physical c w (extra c e r (auxiliary c e v f))) (x y : Bool) :
    R c e v n * first c n e r w x y = second c n e r w x y * R c e v n := by
  apply Matrix.ext
  intro i j
  let f : Amps c n := fun b k => if b=y then if k=j then 1 else 0 else 0
  have ha (q : Bool) (k : Fin (n+1)) :
      auxiliary c e v f q k = if q=y then R c e v n k j else 0 := by
    by_cases hq : q=y <;> simp [auxiliary,f,hq]
  have hp (q : Bool) (k : Fin (n+1)) :
      physical c w f q k = Spin.Pass.block n (c.eta 0) w q y k j • (1 : Mat c.s) := by
    simp [physical,f,Spin.Pass.block]
  have he (k : Fin (n+1)) :
      extra c e r (physical c w f) x k = first c n e r w x y k j := by
    simp only [extra,hp,first,Matrix.of_apply,mul_smul_comm,mul_one]
  have hf (q : Bool) (k : Fin (n+1)) :
      extra c e r (auxiliary c e v f) q k = step c e r q y * R c e v n k j := by
    simp [extra,ha]
  have ht := congrFun (congrFun (h f) x) i
  rw [auxiliary,physical] at ht
  simp only [he,hf] at ht
  rw [Matrix.mul_apply,Matrix.mul_apply,ht,Finset.sum_comm]
  simp only [second,Spin.Pass.block,Matrix.of_apply,Finset.sum_mul,smul_mul_assoc]

theorem flatten_mul (A B : Blocks c (c.s-2)) :
    flatten c (A * B) = flatten c A * flatten c B := by
  apply Matrix.ext
  intro i j
  simp only [flatten,Matrix.of_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

def spectral (v t : ℂ) := t+v+((c.s:ℂ)-1)*c.eta 0

theorem transfer (e v : ℂ) (Z : Blocks c (c.s-2))
    (h : ∀ (t : ℂ) (x y : Bool),
      Z * first c (c.s-2) e (spectral c v t) (t+c.eta 0) x y =
        second c (c.s-2) e (spectral c v t) (t+c.eta 0) x y * Z) :
    Exchanges c e v (flatten c Z) := by
  intro t x y
  have h₁ : left c e v t x y =
      flatten c (first c (c.s-2) e (spectral c v t) (t+c.eta 0) x y) := by
    apply Matrix.ext
    intro i j
    simp only [left,first,flatten,spectral,Matrix.of_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,mul_comm]
  have h₂ : right c e v t x y =
      flatten c (second c (c.s-2) e (spectral c v t) (t+c.eta 0) x y) := by
    apply Matrix.ext
    intro i j
    simp only [right,second,flatten,spectral,Matrix.of_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul]
  rw [h₁,h₂,← flatten_mul,← flatten_mul,h]

#print axioms blocks
#print axioms transfer
end XXZ.StringsIX.Highest.Ends.Reading.Cyc
end
