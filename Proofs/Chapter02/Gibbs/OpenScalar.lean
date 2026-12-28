import AnnalsGibbs.OpenExchange

/-! Treat the two diagonal entries as values at u and -u-η.
The simple fractions at a and -a-η then have the same form. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ}

def z (η u : ℂ) (i : Bool) := if i then -u-η else u
def w (η u : ℂ) := sinh (u+u) / t η u
def f (η u a : ℂ) := F η (u-a) * F η (u+a+η)
def g (η u a : ℂ) := sinh η * w η a / sinh (u-a)
def ct (x : ℂ) := cosh x / sinh x

variable {η u a v : ℂ}

theorem flip_f (η u v : ℂ) : f η u (-v-η) = f η u v := by
  unfold f
  rw [show u-(-v-η) = u+v+η by ring,show u+(-v-η)+η = u-v by ring,mul_comm]

theorem flip_w (η v : ℂ) : w η (-v-η) = r η v / t η v := by
  unfold w r t
  rw [show -v-η+(-v-η) = -(v+v+η+η) by ring,
    show -(v+v+η+η)+η = -(v+v+η) by ring,sinh_neg,sinh_neg,neg_div_neg_eq]

theorem decomp (hx : sinh (u-a) ≠ 0) (hy : sinh (u+a+η) ≠ 0) (ha : t η a ≠ 0) :
    f η u a = cosh η ^ 2 + sinh η ^ 2 -
      sinh η * (w η a * ct (u-a) + w η (-a-η) * ct (u-(-a-η))) := by
  have h (x : ℂ) (h0 : sinh x ≠ 0) : F η x = cosh η - sinh η * ct x := by
    unfold F ct
    rw [sinh_sub]
    field_simp
  have h1 : w η a = cosh η - sinh η * ct (a+a+η) := by
    simpa [F,w,t] using h (a+a+η) ha
  have h2 : w η (-a-η) = cosh η + sinh η * ct (a+a+η) := by
    rw [flip_w,r,t,sinh_add (a+a+η)]
    unfold ct
    unfold t at ha
    set m := a+a+η
    field_simp
  have h3 : ct (u-a) * ct (u+a+η) = 1 + ct (a+a+η) * (ct (u-a) - ct (u+a+η)) := by
    have k := show (u+a+η)-(u-a) = a+a+η by ring
    have s := sinh_sub (u+a+η) (u-a)
    have c := cosh_sub (u+a+η) (u-a)
    rw [k] at s c
    unfold ct
    unfold t at ha
    set m := a+a+η
    field_simp
    rw [s,c]
    ring
  rw [f,h _ hx,h _ hy,h1,h2,show u-(-a-η) = u+a+η by ring]
  linear_combination (sinh η)^2 * h3

theorem split_ct (hx : sinh (u-a) ≠ 0) (hy : sinh (v-a) ≠ 0)
    (hu : sinh (u-v) ≠ 0) :
    (ct (u-a) - ct (v-a)) / sinh (u-v) = 1 / sinh (u-a) / sinh (a-v) := by
  rw [show a-v = -(v-a) by ring,sinh_neg]
  have k : u-v = (u-a)-(v-a) := by ring
  unfold ct
  set m := u-a
  set n := v-a
  field_simp
  rw [k,sinh_sub m n]
  ring

theorem scalar (hx : sinh (u-a) ≠ 0) (hy : sinh (u+a+η) ≠ 0)
    (ha : t η a ≠ 0) (hv : sinh (v-a) ≠ 0) (hw : sinh (v+a+η) ≠ 0)
    (hu : sinh (u-v) ≠ 0) :
    f η u a * g η u v + ∑ i, g η u (z η a i) * g η (z η a i) v =
      g η u v * f η v a := by
  rw [decomp hx hy ha,decomp hv hw ha,Fintype.sum_bool]
  have k := split_ct (a := -a-η) (by rw [show u-(-a-η) = u+a+η by ring]; exact hy)
    (by rw [show v-(-a-η) = v+a+η by ring]; exact hw) hu
  simp only [z,ite_true,Bool.false_eq_true,ite_false,g,div_eq_mul_inv] at k ⊢
  have l := split_ct hx hv hu
  simp only [div_eq_mul_inv] at l
  linear_combination -(sinh η)^2 * w η v * w η a * l -
    (sinh η)^2 * w η v * w η (-a-η) * k

#print axioms scalar

end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
