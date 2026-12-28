import XXZ.PhaseFourGAngleQuadraticSum

/-! Step 69, step69_sum_alt.md §§4–5. The balance (8) follows from (6)
and the first identity of (7). Differentiating the resulting equality
gives the cancellation (9), with no differentiation of the physical limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles

def scatteringM (u v A B Y D E : ℝ) :=
  4*Y/(u+v) + 2*v/(u*(u+v))*D*sinh A + 2*u/(v*(u+v))*E*sinh B

def scatteringT (u v A B σ : ℝ) :=
  σ*(2*v/(u*(u+v))*sinh A^2 - 2*u/(v*(u+v))*sinh B^2)

def scatteringWeight (u v A B : ℝ) :=
  2*v/(u+v) * (sinh A/u - sinh (A-2*B)/(u+2*v))

def scatteringQ (u v σ Y : ℝ) := σ*Y*u*(u+2*v)/v^2

theorem scatteringT_sq {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (A B : ℝ)
    {σ : ℝ} (hσ : σ^2 = 1) :
    scatteringT u v A B σ ^ 2 = adjSquare u v A B := by
  rw [scatteringT,mul_pow,hσ,one_mul,adjSquare,adjCoeff_eq hu hv,adjCoeff_eq hv hu,
    add_comm (v:ℝ) (u:ℝ)]

private theorem two_cosh_sinh (A B : ℝ) :
    2*cosh (A-B)*sinh B = sinh A - sinh (A-2*B) := by
  have h := sinh_add (A-B) B
  rw [sub_add_cancel] at h
  rw [show A-2*B = A-B-B by ring,sinh_sub]
  linarith

theorem scattering_balance {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (A B σ Y D E : ℝ) (h7 : D*sinh B+E*sinh A = 2*Y*cosh (A-B)) :
    scatteringM u v A B Y D E * (σ*sinh A) - D * scatteringT u v A B σ =
    scatteringQ u v σ Y * scatteringWeight u v A B := by
  have h : (D*sinh B+E*sinh A)*sinh B = Y*(sinh A - sinh (A-2*B)) := by
    rw [h7,← two_cosh_sinh]
    ring
  calc
    _ = σ * (4*Y/(u+v)*sinh A +
        2*u/(v*(u+v))*((D*sinh B+E*sinh A)*sinh B)) := by
      unfold scatteringM scatteringT
      ring
    _ = _ := by
      rw [h]
      unfold scatteringQ scatteringWeight
      field_simp
      ring

/-- M,T and the derivatives entering Bᵢ. -/
structure PartialSums where
  M : ℝ
  M' : ℝ
  T : ℝ
  T' : ℝ

def PartialSums.boundary (p : PartialSums) := p.M*p.T' - p.M'*p.T

/-- Coefficients of an ordinary row, including first derivatives. -/
structure ScatteringRow where
  D : ℝ
  D' : ℝ
  t : ℝ
  t' : ℝ
  r : ℝ
  r' : ℝ

namespace ScatteringRow

def next (j : ScatteringRow) (p : PartialSums) : PartialSums :=
  ⟨p.M-j.D*j.r,p.M'-(j.D'*j.r+j.D*j.r'),p.T-j.t*j.r,p.T'-(j.t'*j.r+j.t*j.r')⟩

def contribution (j : ScatteringRow) (p : PartialSums) :=
  p.M*j.t'*j.r - j.D'*j.r*(j.next p).T - (j.D'*j.t+j.D*j.t')*j.r^2/2

def Balanced (j : ScatteringRow) (p : PartialSums) : Prop :=
  ∃ q : ℝ, p.M*j.t-j.D*p.T = q*j.r ∧ p.M'*j.t+p.M*j.t'-(j.D'*p.T+j.D*p.T') = q*j.r'

theorem balanced_of_identity {M T D t r : ℝ → ℝ} {M' T' D' t' r' q : ℝ}
    (hM : HasDerivAt M M' 0) (hT : HasDerivAt T T' 0) (hD : HasDerivAt D D' 0)
    (ht : HasDerivAt t t' 0) (hr : HasDerivAt r r' 0)
    (he : ∀ᶠ x in 𝓝 (0:ℝ), M x*t x-D x*T x = q*r x) :
    Balanced ⟨D 0,D',t 0,t',r 0,r'⟩ ⟨M 0,M',T 0,T'⟩ := by
  have h := (hM.mul ht).sub (hD.mul hT)
  have hd : HasDerivAt (fun x => q*r x) (M'*t 0+M 0*t'-(D'*T 0+D 0*T')) 0 :=
    h.congr_of_eventuallyEq (EventuallyEq.symm he)
  exact ⟨q,he.self_of_nhds,hd.unique (hr.const_mul q)⟩

theorem cancellation {j : ScatteringRow} {p : PartialSums} (h : j.Balanced p) :
    p.boundary - (j.next p).boundary = 2*j.contribution p := by
  obtain ⟨q,h0,h1⟩ := h
  simp only [PartialSums.boundary,contribution,next]
  linear_combination j.r' * h0 - j.r * h1

theorem sum_cancellation (k : ℕ) (p : ℕ → PartialSums) (j : ℕ → ScatteringRow)
    (hn : ∀ i < k, p (i+1) = (j i).next (p i))
    (hb : ∀ i < k, (j i).Balanced (p i)) :
    2*(∑ i ∈ Finset.range k, (j i).contribution (p i)) = (p 0).boundary - (p k).boundary := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := ih (fun i hi => hn i (by omega)) (fun i hi => hb i (by omega))
    rw [Finset.sum_range_succ,hn k (by omega)]
    linarith [cancellation (hb k (by omega))]

end ScatteringRow

end XXZ.Step70.Angles
end

/-! Step 69, step69_sum_alt.md (6)–(8).
The first concatenation identity at two successive pairs supplies
the second identity, whence the M and T recurrences. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles

def scatteringD (A B Y D E σ : ℝ) :=
  exp (-σ*B)*D + exp (-σ*A)*E + 2*σ*Y*exp (-σ*(A-B))

theorem scattering_concat_initial (A B : ℝ) :
    2*cosh B*sinh B + 2*cosh A*sinh A = 2*sinh (A+B)*cosh (A-B) := by
  have h := sinh_add (A+B) (A-B)
  have k := sinh_sub (A+B) (A-B)
  rw [show A+B+(A-B) = 2*A by ring,sinh_two_mul] at h
  rw [show A+B-(A-B) = 2*B by ring,sinh_two_mul] at k
  linarith

theorem scattering_concat_next {A B Y D E σ : ℝ} (hσ : σ^2 = 1)
    (hU : D*sinh B+E*sinh A = 2*Y*cosh (A-B)) :
    scatteringD A B Y D E σ * sinh B + E*sinh (A-B) = 2*Y*cosh ((A-B)-B) := by
  have he (x : ℝ) : exp (-σ*x) = cosh x - σ*sinh x := by
    rcases sq_eq_one_iff.mp hσ with h|h
    · rw [h,neg_mul,one_mul,one_mul,cosh_sub_sinh]
    · rw [h,neg_neg,one_mul,neg_mul,one_mul,sub_neg_eq_add,cosh_add_sinh]
  have ha : exp (-σ*A)*sinh B+sinh (A-B) = exp (-σ*B)*sinh A := by
    rw [he,he,sinh_sub]
    ring
  have hb : exp (-σ*B)*cosh (A-B)+σ*exp (-σ*(A-B))*sinh B = cosh ((A-B)-B) := by
    rw [he,he,cosh_sub (A-B)]
    linear_combination -sinh (A-B)*sinh B*hσ
  unfold scatteringD
  linear_combination exp (-σ*B) * hU + E * ha + 2*Y * hb

theorem scattering_sinh_sq (A B : ℝ) :
    sinh (A-B)^2 - sinh B^2 = sinh A * sinh (A-2*B) := by
  have h : sinh ((A-B)+B) * sinh ((A-B)-B) = sinh (A-B)^2 - sinh B^2 := by
    rw [sinh_add,sinh_sub (A-B) B,← sq_sub_sq,mul_pow,mul_pow,cosh_sq,cosh_sq]
    ring
  rw [sub_add_cancel,show A-B-B = A-2*B by ring] at h
  exact h.symm

theorem scattering_concat {A B Y D E F : ℝ} (hB : 0 < B)
    (hU : D*sinh B+E*sinh A = 2*Y*cosh (A-B))
    (hW : F*sinh B+E*sinh (A-B) = 2*Y*cosh (A-2*B)) :
    F*sinh (A-B)+E*sinh B-D*sinh (A-2*B) = 2*Y := by
  have h := sinh_sub (A-B) (A-2*B)
  rw [show A-B-(A-2*B) = B by ring] at h
  apply mul_left_cancel₀ (sinh_pos_iff.mpr hB).ne'
  linear_combination sinh (A-B) * hW - sinh (A-2*B) * hU -
    E * scattering_sinh_sq A B - 2*Y*h

theorem scatteringM_sub {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {A B Y D E F : ℝ} (h7 : F*sinh (A-B)+E*sinh B-D*sinh (A-2*B) = 2*Y) :
    scatteringM u v A B Y D E - scatteringM (u+v) v (A-B) B Y F E =
    D * scatteringWeight u v A B := by
  have hF : F*sinh (A-B) = 2*Y-E*sinh B+D*sinh (A-2*B) := by linarith
  unfold scatteringM scatteringWeight
  rw [mul_assoc _ F (sinh (A-B)),hF,show u+v+v = u+2*v by ring]
  field_simp
  ring

theorem scatteringT_sub {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (A B σ : ℝ) :
    scatteringT u v A B σ - scatteringT (u+v) v (A-B) B σ =
    (σ*sinh A) * scatteringWeight u v A B := by
  have hF : sinh (A-B)^2 = sinh A*sinh (A-2*B)+sinh B^2 :=
    sub_eq_iff_eq_add.mp (scattering_sinh_sq A B)
  unfold scatteringT scatteringWeight
  rw [hF,show u+v+v = u+2*v by ring]
  field_simp
  ring

theorem scatteringM_initial (A B : ℝ) :
    scatteringM 1 1 A B (sinh (A+B)) (2*cosh B) (2*cosh A) = 4*sinh (A+B) := by
  rw [scatteringM,sinh_add]
  ring

theorem scatteringT_initial (A B : ℝ) :
    scatteringT 1 1 A B 1 = sinh A^2-sinh B^2 := by
  rw [scatteringT]
  ring

theorem scattering_row_balance {A B D E : ℝ → ℝ} {M' T' D' t' r' σ Y u v : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hM : HasDerivAt (fun x => scatteringM u v (A x) (B x) Y (D x) (E x)) M' 0)
    (hT : HasDerivAt (fun x => scatteringT u v (A x) (B x) σ) T' 0)
    (hD : HasDerivAt D D' 0)
    (ht : HasDerivAt (fun x => σ*sinh (A x)) t' 0)
    (hr : HasDerivAt (fun x => scatteringWeight u v (A x) (B x)) r' 0)
    (h7 : ∀ᶠ x in 𝓝 (0:ℝ), D x*sinh (B x)+E x*sinh (A x) = 2*Y*cosh (A x-B x)) :
    ScatteringRow.Balanced
      ⟨D 0,D',σ*sinh (A 0),t',scatteringWeight u v (A 0) (B 0),r'⟩
      ⟨scatteringM u v (A 0) (B 0) Y (D 0) (E 0),M',scatteringT u v (A 0) (B 0) σ,T'⟩ := by
  refine ScatteringRow.balanced_of_identity (q:=scatteringQ u v σ Y) hM hT hD ht hr ?_
  filter_upwards [h7] with x h
  exact scattering_balance hu hv _ _ _ _ _ _ h

end XXZ.Step70.Angles
end

/-! Step 69, step69_sum_alt.md §§4–5. Combine both terminal rows before
cancelling the center term. The final result requires the grouped formula
(2), (5), the partial-sum recurrences, and the endpoint conditions in (6)–(8). -/
noncomputable section
open Real
namespace XXZ.Step70.Angles

/-- u,v,σ and the values of Dᵤ,Dᵥ and their first derivatives at the last pair. -/
structure EndRows where
  u : ℝ
  v : ℝ
  σ : ℝ
  D : ℝ
  E : ℝ
  D' : ℝ
  E' : ℝ

namespace EndRows

variable (j : EndRows)

def a := 2*j.v / (j.u*(j.u+j.v))
def b := 2*j.u / (j.v*(j.u+j.v))

def sums (M S C : ℝ) : PartialSums :=
  ⟨M, (j.a*j.D'+j.b*j.E')*S+j.σ*(-j.u*j.a*j.D+j.v*j.b*j.E)*C,
    j.σ*(j.a-j.b)*S^2,-2*(j.a*j.u+j.b*j.v)*S*C⟩

def contribution (M S C : ℝ) :=
  M * ((-j.u*C)*(j.a*S)+(-j.v*C)*(j.b*S)) -
  ((j.D'*(j.σ*S)+j.D*(-j.u*C))*(j.a*S)^2 +
    2*(j.D'*(-j.σ*S)+j.D*(-j.v*C))*(j.a*S)*(j.b*S) +
      (j.E'*(-j.σ*S)+j.E*(-j.v*C))*(j.b*S)^2)/2

structure Valid (s S C Y : ℝ) : Prop where
  hu : 0 < j.u
  hv : 0 < j.v
  size : j.u+j.v = s
  sign : j.σ^2 = 1
  relation : S*(j.D+j.E) = 2*Y
  derivative : S*(j.D'+j.E') + j.σ*C*(j.v*j.D-j.u*j.E) = 0

variable {j} {s S C Y : ℝ}

theorem Valid.product (h : j.Valid s S C Y) : j.a*j.b = 4/s^2 := by
  have hu := h.hu
  have hv := h.hv
  rw [a,b,← h.size]
  field_simp
  norm_num

theorem Valid.remainder (h : j.Valid s S C Y) (M : ℝ) :
    2*j.contribution M S C - (j.sums M S C).boundary =
    j.a*j.b*S^2*(j.σ*S*(j.D'+j.E')+C*((j.u+2*j.v)*j.D+j.v*j.E)) := by
  simp only [contribution,PartialSums.boundary,sums]
  linear_combination (-j.u*j.a*j.D+j.v*j.b*j.E)*C*(j.a-j.b)*S^2 * h.sign

theorem Valid.cancellation (h : j.Valid s S C Y) (M : ℝ) :
    2*j.contribution M S C - (j.sums M S C).boundary = 8*Y*S*C/s := by
  have hs : 0 < s := h.size ▸ add_pos h.hu h.hv
  have hd : j.σ*S*(j.D'+j.E')+C*((j.u+2*j.v)*j.D+j.v*j.E) = s*C*(j.D+j.E) := by
    rw [← h.size]
    linear_combination j.σ*h.derivative - C*(j.v*j.D-j.u*j.E)*h.sign
  rw [h.remainder,hd,h.product]
  calc
    _ = 4/s*S*C*(S*(j.D+j.E)) := by field_simp
    _ = _ := by rw [h.relation]; ring

end EndRows

def initialSums (A B : ℝ) : PartialSums :=
  ⟨4*sinh (A+B),0,sinh A^2-sinh B^2,-sinh (2*A)-sinh (2*B)⟩

theorem initial_boundary (A B : ℝ) :
    (initialSums A B).boundary = -8*sinh (A+B)^2*cosh (A-B) := by
  have h := sinh_add (A+B) (A-B)
  have k := sinh_sub (A+B) (A-B)
  rw [show A+B+(A-B) = 2*A by ring] at h
  rw [show A+B-(A-B) = 2*B by ring] at k
  simp only [PartialSums.boundary,initialSums,h,k]
  ring

theorem scattering_sum {A B S C s : ℝ} {e : EndRows}
    (he : e.Valid s S C (sinh (A+B))) (M : ℝ)
    (k : ℕ) (p : ℕ → PartialSums) (j : ℕ → ScatteringRow)
    (h₀ : p 0 = initialSums A B) (hk : p k = e.sums M S C)
    (hn : ∀ i < k, p (i+1) = (j i).next (p i))
    (hb : ∀ i < k, (j i).Balanced (p i)) :
    2*((∑ i ∈ Finset.range k, (j i).contribution (p i)) + e.contribution M S C) =
    -8*sinh (A+B)^2*cosh (A-B) + 8*sinh (A+B)*S*C/s := by
  have hs := ScatteringRow.sum_cancellation k p j hn hb
  rw [h₀,hk,initial_boundary] at hs
  linarith [he.cancellation M]

/-- The derivative terms in (5), already collected by rows, together
with both boundary corrections of (2). -/
def scatteringTerms (A B S C s : ℝ) (e : EndRows) (M : ℝ)
    (k : ℕ) (p : ℕ → PartialSums) (j : ℕ → ScatteringRow) :=
  2*sinh (A+B)*cosh (A-B) +
  ((∑ i ∈ Finset.range k, (j i).contribution (p i)) + e.contribution M S C) /
    (2*sinh (A+B)) - 2*S*C/s

theorem scatteringTerms_eq_zero {A B S C s : ℝ} (h : 0 < A+B) {e : EndRows}
    (he : e.Valid s S C (sinh (A+B))) (M : ℝ)
    (k : ℕ) (p : ℕ → PartialSums) (j : ℕ → ScatteringRow)
    (h₀ : p 0 = initialSums A B) (hk : p k = e.sums M S C)
    (hn : ∀ i < k, p (i+1) = (j i).next (p i))
    (hb : ∀ i < k, (j i).Balanced (p i)) :
    scatteringTerms A B S C s e M k p j = 0 := by
  have hY := sinh_pos_iff.mpr h
  have ht := scattering_sum he M k p j h₀ hk hn hb
  have hs : 0 < s := he.size ▸ add_pos he.hu he.hv
  unfold scatteringTerms
  field_simp at ht ⊢
  linarith

end XXZ.Step70.Angles
end
