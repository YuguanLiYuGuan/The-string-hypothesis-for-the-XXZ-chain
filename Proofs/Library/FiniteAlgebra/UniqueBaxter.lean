import XXZ.PhaseThreeLowBaxter

/-! Step 60 finitebranch §1. Solutions with unequal degrees at the
same transfer eigenvalue, and the obstruction for a finite Wronskian
solution. Neither assertion assumes a nonvanishing Bethe vector. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step60.Fusion
open Step37 FcWronskian
variable {η : ℂ} {n : ℕ} {q r : ℂ[X]} {τ : ℂ → ℂ}

theorem solves.determinant (hq : solves n η τ q) (hr : solves n η τ r) (u : ℂ) :
    numeratorD (n := n) 0 η u * detShift η q r (u+η) =
      numeratorA (n := n) 0 η u * detShift η q r u := by
  rw [detShift,detShift,show u+η+η/2=u+3*η/2 by ring,show u+η-η/2=u+η/2 by ring]
  linear_combination q.eval (s (u+η/2)) * hr u - r.eval (s (u+η/2)) * hq u

theorem solves.shift_relation (hn : sinh η ≠ 0)
    (hq : solves n η τ q) (hr : solves n η τ r) : shiftRelation (2*n) η (W η q r) := by
  intro u hv hw
  have eq := hq.determinant hr u
  have hh (v : ℂ) : sitePower (n:=n) 0 v = s v ^ (2*n) := by
    simp [sitePower,s]
  rw [numeratorD,numeratorA,hh,hh] at eq
  have ha (t v : ℂ) :
      2*sinh t*cosh v*(s t)^(2*n)*detShift η q r v =
      2*sinh t*(s t)^(2*n)*(2*sinh v*sinh η*(W η q r).eval (s v)) := by
    rw [← W_det]
    ring
  rw [ha,ha] at eq
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (show (4:ℂ) ≠ 0 by norm_num) hv) hw) hn)
  linear_combination eq

theorem solves.equal_shifts (hn : sinh η ≠ 0)
    (hq : solves n η τ q) (hr : solves n η τ r) (h : q.natDegree+r.natDegree < 2*n) :
    EqualShifts q r η := by
  have he := shift_zero hn ((W_le hn _ _).trans_lt h) (solves.shift_relation hn hq hr)
  intro u
  by_cases ht : cosh u = 0
  · rw [sub_eq_zero.mp (show s (u+η/2) - s (u-η/2) = 0 by rw [two_shifts,ht];ring)]
  have h0 := W_det η q r u
  rw [he,eval_zero,mul_zero] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ht)

theorem no_lower {x : Index n → ℂ} (hn : sinh η ≠ 0) (hx : site n (cosh η) x = X^(2*n))
    (hq : solves n η τ (Q n x)) (hr : solves n η τ r)
    (hr' : r ≠ 0) (hd : r.natDegree < n) : False :=
  no_lower_shift hn x hx hr' hd (solves.equal_shifts hn hq hr
    (by rw [(Q_leading n x).2];omega))

theorem solves.sub (hq : solves n η τ q) (hr : solves n η τ r) :
    solves n η τ (q-r) := by
  intro u
  simp only [eval_sub,mul_sub]
  linear_combination hq u - hr u

theorem unique_monic {x : Index n → ℂ} (hn : sinh η ≠ 0) (hx : site n (cosh η) x = X^(2*n))
    (hq : solves n η τ (Q n x)) (hr : solves n η τ r)
    (hr' : r.Monic) (hd : r.natDegree = n) : Q n x = r := by
  by_contra hne
  have hh : (Q n x-r).degree < (n : WithBot ℕ) := by
    have hm := Q_leading n x
    apply (degree_lt_iff_coeff_zero _ _).mpr
    intro m h
    rw [coeff_sub]
    rcases eq_or_lt_of_le h with he|he
    · subst m
      have hu := hm.1.coeff_natDegree
      have hv := hr'.coeff_natDegree
      rw [hm.2] at hu
      rw [hd] at hv
      rw [hu,hv,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (hm.2.trans_lt he),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt he),sub_zero]
  rw [degree_eq_natDegree (sub_ne_zero.mpr hne), Nat.cast_lt] at hh
  exact no_lower hn hx hq (hq.sub hr) (sub_ne_zero.mpr hne) hh

end XXZ.Step60.Fusion

