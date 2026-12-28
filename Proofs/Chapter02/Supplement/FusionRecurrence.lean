import AFGEdges

/-! Lemma 2.2, determinants as finite sums over integer intervals.
All identities hold on a punctured neighbourhood of each point,
including points where a shifted Baxter polynomial vanishes. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset
def vertex (Q : ℂ → ℂ) (η : ℂ) (i : ℤ) (w : ℂ) : ℂ := Q (2*u η i w - η)
def term (h q : ℤ → ℂ) (i : ℤ) : ℂ := h i / (q i * q (i+1))
def minor (h q : ℤ → ℂ) (i j : ℤ) := q i * q j * ∑ k ∈ Ico i j, term h q k
def F (e : Ends) (s c : ℂ → ℂ) (η : ℂ) (L : ℕ) (Q : ℂ → ℂ) (i j : ℤ) (w : ℂ) :=
  minor (fun k => edge e s c η L k w) (fun k => vertex Q η k w) i j

variable {s c Q τ : ℂ → ℂ} {η : ℂ} {e : Ends} {L : ℕ} {z : ℂ}

section Algebra
variable {h q : ℤ → ℂ} {i j : ℤ}

private theorem last_sum (f : ℤ → ℂ) (hij : i ≤ j) :
    ∑ k ∈ Ico i (j+1), f k = (∑ k ∈ Ico i j, f k) + f j := by
  have he : Ico i (j+1) = insert j (Ico i j) := by
    ext k
    simp only [mem_Ico,mem_insert]
    omega
  rw [he,sum_insert (by simp),add_comm]

private theorem first_sum (f : ℤ → ℂ) (hij : i < j) :
    ∑ k ∈ Ico i j, f k = f i + ∑ k ∈ Ico (i+1) j, f k := by
  have he : Ico i j = insert i (Ico (i+1) j) := by
    ext k
    simp only [mem_Ico,mem_insert]
    omega
  rw [he,sum_insert (by simp)]

theorem minor_one (hq : q i ≠ 0) (hq' : q (i+1) ≠ 0) : minor h q i (i+1) = h i := by
  rw [minor,last_sum _ le_rfl,Ico_self,sum_empty,zero_add,term]
  field_simp

theorem minor_step {a d t : ℂ} (hij : i ≤ j)
    (hq : q j ≠ 0) (hq' : q (j+1) ≠ 0) (hq'' : q (j+2) ≠ 0)
    (hh : d * h (j+1) = a * h j) (ht : t * q (j+1) = a * q j + d * q (j+2)) :
    d * minor h q i (j+2) = t * minor h q i (j+1) - a * minor h q i j := by
  have h2 : j+2 = j+1+1 := by omega
  have he : a * q j * term h q j = d * q (j+2) * term h q (j+1) := by
    unfold term
    rw [← h2]
    field_simp
    linear_combination -hh
  unfold minor
  rw [h2,last_sum _ (show i ≤ j+1 by omega), last_sum _ hij,← h2]
  generalize (∑ k ∈ Ico i j, term h q k) = S
  linear_combination (-(q i * (S + term h q j))) * ht - q i * he

theorem minor_plucker (hij : i < j) (hi : q i ≠ 0) (hi' : q (i+1) ≠ 0)
    (hj : q j ≠ 0) (hj' : q (j+1) ≠ 0) :
    minor h q i j * minor h q (i+1) (j+1) =
      h i * h j + minor h q (i+1) j * minor h q i (j+1) := by
  have h₁ : h i = term h q i * (q i * q (i+1)) :=
    (div_mul_cancel₀ _ (mul_ne_zero hi hi')).symm
  have h₂ : h j = term h q j * (q j * q (j+1)) :=
    (div_mul_cancel₀ _ (mul_ne_zero hj hj')).symm
  rw [h₁,h₂]
  unfold minor
  rw [last_sum _ (show i+1 ≤ j by omega),last_sum _ hij.le,first_sum _ hij]
  ring
end Algebra

theorem F_self (e : Ends) (s c : ℂ → ℂ) (η : ℂ) (L : ℕ) (Q : ℂ → ℂ) (i : ℤ) (w : ℂ) :
    F e s c η L Q i i w = 0 := by simp [F,minor]

theorem vertex_ne (hQ : Differentiable ℂ Q) (hne : Q ≠ 0) (η : ℂ) (i : ℤ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, vertex Q η i w ≠ 0 := by
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hne
  simpa only [vertex, sub_eq_add_neg] using
    (away_u hQ ⟨v,hv⟩ i η z two_ne_zero (-η))

theorem F_one (hQ : Differentiable ℂ Q) (hne : Q ≠ 0) (e : Ends) (s c : ℂ → ℂ)
    (η : ℂ) (L : ℕ) (i : ℤ) (z : ℂ) :
    F e s c η L Q i (i+1) =ᶠ[𝓝[≠] z] edge e s c η L i := by
  filter_upwards [vertex_ne hQ hne η i z, vertex_ne hQ hne η (i+1) z] with w hi hi'
  exact minor_one (q:=fun k => vertex Q η k w) (i:=i) hi hi'

theorem plucker (hQ : Differentiable ℂ Q) (hne : Q ≠ 0) (e : Ends) (s c : ℂ → ℂ)
    (η : ℂ) (L : ℕ) {i j : ℤ} (hij : i < j) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, F e s c η L Q i j w * F e s c η L Q (i+1) (j+1) w =
      edge e s c η L i w * edge e s c η L j w +
        F e s c η L Q (i+1) j w * F e s c η L Q i (j+1) w := by
  filter_upwards [vertex_ne hQ hne η i z, vertex_ne hQ hne η (i+1) z,
    vertex_ne hQ hne η j z, vertex_ne hQ hne η (j+1) z] with w hi hi' hj hj'
  exact minor_plucker (q:=fun k => vertex Q η k w) hij hi hi' hj hj'

/-- These conditions hold for the three physical site weights. -/
structure Weight (s c : ℂ → ℂ) : Prop where
  ds : Differentiable ℂ s
  dc : Differentiable ℂ c
  s0 : s 0 = 0
  c0 : c 0 ≠ 0
  sn : ∃ v, s v ≠ 0

theorem Weight.edge_step (h : Weight s c) (e : Ends) (η : ℂ) (L : ℕ) (i : ℤ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, e.d s c η L (u η i w) * edge e s c η L (i+1) w =
      e.a s c η L (u η i w) * edge e s c η L i w := by
  filter_upwards [good e h.ds h.dc h.s0 h.c0 h.sn η L i z] with w hw
  exact adjacent i hw.1 hw.2

theorem Weight.poly (h : Weight s c) (e : Ends) {M : ℕ} (q : Fin (M+1) → ℂ) :
    Differentiable ℂ (Bax.poly s c q e) := by
  have ds := h.ds
  have dc := h.dc
  cases e <;> unfold Bax.poly <;> fun_prop

theorem Weight.recurrence (h : Weight s c) {M : ℕ} {q : Fin (M+1) → ℂ}
    (sol : Bax.Solves e s c η L τ q) {i j : ℤ} (hij : i ≤ j) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, e.d s c η L (u η j w) * F e s c η L (Bax.poly s c q e) i (j+2) w =
      τ (u η j w) * F e s c η L (Bax.poly s c q e) i (j+1) w -
      e.a s c η L (u η j w) * F e s c η L (Bax.poly s c q e) i j w := by
  have hn (k : ℤ) := vertex_ne (h.poly e q) sol.ne η k z
  filter_upwards [hn j,hn (j+1),hn (j+2),h.edge_step e η L j z,
    good e h.ds h.dc h.s0 h.c0 h.sn η L j z] with w hj hj' hj'' he hd
  refine minor_step (q:=fun k => vertex (Bax.poly s c q e) η k w)
    (h:=fun k => edge e s c η L k w) hij hj hj' hj'' he ?_
  simp only [vertex, show j+2 = j+1+1 by omega, u_succ]
  rw [show 2*(u η j w + η) - η = 2*u η j w + η by ring,
    show 2*(u η j w + η + η) - η = 2*u η j w + 3*η by ring]
  exact sol.TQ _ hd.2

#print axioms F_one
#print axioms plucker
#print axioms Weight.edge_step
#print axioms Weight.recurrence
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end
