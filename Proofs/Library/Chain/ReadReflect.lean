import AnnalsGibbs.ClaudeTBAFactor
import AnnalsGibbs.ClaudeTBABaxB
import AnnalsGibbs.ClaudeTBAMainHg
import ReadDet

/-! The open chain. A physical member and its reflected copy are
disjoint even when several root copies are in the same periodic class. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lim Bax Main.Regime
open scoped Real
namespace Reading

theorem reflect_perm {V : Type*} {fac : ℂ → V → ℂ} {key : V → Option ℂ}
    {f g : ℂ → ℂ} (K : Coord fac key f g) {m : ℕ} {a : Fin m → V}
    (rev : V → V) (sign : V → ℂ) (nz : ∀ v, sign v ≠ 0)
    (eq : ∀ w v, fac (-w) v = sign v * fac w (rev v))
    (he : ∀ w, ∏ i, fac (-w) (a i) = ∏ i, fac w (a i)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, key (a (σ i)) = key (rev (a i)) := by
  have ht : (∏ i, sign (a i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => nz _
  refine K.unique (r := a) (r' := fun i => rev (a i)) one_ne_zero ht fun w => ?_
  rw [one_mul, ← he]
  simp only [eq,Finset.prod_mul_distrib]

def split (R : Regime) (d : Bdry) {m : ℕ} (a : Fin m → ℂ ⊕ R.E) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ i j x y, a i = .inl x → a (σ j) = a i →
    a j = .inl y → R.Phys d x → R.Phys d y → False

variable {m : ℕ} {u v : ℝ} {rev : ℕ → Bool}

theorem rational_split (a : Fin m → ℂ ⊕ Unit)
    (he : ∀ w, rational.Q a (-w) = rational.Q a w) :
    split rational (.opened u v rev) a := by
  rw [← Qline_eq] at he
  have hs : ∀ t : OnePoint ℂ, t.elim 1 (fun _ => (-1:ℂ)) ≠ 0 := by
    intro t
    induction t using OnePoint.rec <;> simp
  obtain ⟨σ,hσ⟩ := reflect_perm (a := fun i => toSph (a i)) coord_line
    (fun t => t.elim OnePoint.infty (fun x => (↑(-x) : OnePoint ℂ))) _ hs (by
      intro w b
      induction b using OnePoint.rec <;> simp; ring) he
  refine ⟨σ,?_⟩
  rintro i j x y hi hij hj ⟨p,hp⟩ ⟨q,hq⟩
  have ht := hσ j
  rw [hij,hi,hj] at ht
  have e : x = -y := Option.some.inj ht
  simp [rational,centres,e] at hp hq
  linarith

def spinSign : ℂ ⊕ Bool → ℂ := Sum.elim (fun _ => -1) (fun _ => 1)
theorem sign_ne : ∀ t, spinSign t ≠ 0 := by rintro (x|b) <;> simp [spinSign]

theorem plane_split (α : ℝ) (a : Fin m → ℂ ⊕ Bool)
    (he : ∀ w, (hyperbolic α).Q a (-w) = (hyperbolic α).Q a w) :
    split (hyperbolic α) (.opened u v rev) a := by
  rw [← Qplane_eq] at he
  obtain ⟨σ,hσ⟩ := reflect_perm (a := a) coord_plane negR _ sign_ne (by
    rintro w (x|b)
    · change Complex.sinh ((-w-x)/2) = -1 * Complex.sinh ((w - -x)/2)
      rw [show (-w-x)/2 = -((w - -x)/2) by ring, Complex.sinh_neg, neg_one_mul]
    · cases b <;> simp [negR,neg_div,facP,spinSign]) he
  refine ⟨σ,?_⟩
  rintro i j x y hi hij hj ⟨p,hp⟩ ⟨q,hq⟩
  have ht := hσ j
  rw [hij,hi,hj] at ht
  have eq : Complex.exp x = Complex.exp (-y) := Option.some.inj ht
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp eq
  have e := congrArg Complex.re hn
  simp [hyperbolic,centres] at hp hq e
  linarith

theorem axis_split (Δ : ℝ) (a : Fin m → ℂ ⊕ Bool)
    (he : ∀ w, (trigonometric Δ).Q a (-w) = (trigonometric Δ).Q a w) :
    split (trigonometric Δ) (.opened u v rev) a := by
  rw [← Qcirc_eq] at he
  obtain ⟨σ,hσ⟩ := reflect_perm (a := a) coord_circ negR _ sign_ne (by
    rintro w (x|b)
    · change Complex.sin ((-w-x)/2) = -1 * Complex.sin ((w - -x)/2)
      rw [show (-w-x)/2 = -((w - -x)/2) by ring, Complex.sin_neg, neg_one_mul]
    · cases b <;> simp [negR,neg_div,facC,spinSign]) he
  refine ⟨σ,?_⟩
  rintro i j x y hi hij hj ⟨p,hp⟩ ⟨q,hq⟩
  have ht := hσ j
  rw [hij,hi,hj] at ht
  have eq : Complex.exp (Complex.I*x) = Complex.exp (Complex.I*(-y)) := Option.some.inj ht
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp eq
  have e := congrArg Complex.im hn
  simp [trigonometric,centres] at hp hq e
  rcases le_or_gt (n+p+q) 0 with h|h
  · have h' : (n:ℝ)+p+q ≤ 0 := by exact_mod_cast h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h' Real.pi_pos.le]
  · have h' : (1:ℝ) ≤ (n:ℝ)+p+q := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr h') Real.pi_pos.le]

theorem member_bound {ι : Type*} {len : ι → ℕ} (S : Choice len m)
    {R : Regime} {d : Bdry} {a : Fin m → ℂ ⊕ R.E} (hp : split R d a)
    (ha : ∀ i j, ∃ x, a (S.mem i j) = .inl x ∧ R.Phys d x) :
    2 * (∑ i, len (S.typ i)) ≤ m := by
  obtain ⟨σ,hσ⟩ := hp
  let M := Σ i, Fin (len (S.typ i))
  let f : M → Fin m := fun q => S.mem q.1 q.2
  have hne (i j : M) : σ (f j) ≠ f i := by
    obtain ⟨x,hx,hx'⟩ := ha i.1 i.2
    obtain ⟨y,hy,hy'⟩ := ha j.1 j.2
    exact fun e => hσ (f i) (f j) x y hx (congrArg a e) hy hx' hy'
  let F : Bool × M → Fin m := fun t => if t.1 then σ (f t.2) else f t.2
  have hF : Function.Injective F := by
    rintro ⟨b,i⟩ ⟨c,j⟩ he
    cases b <;> cases c <;> simp only [F, Bool.false_eq_true, ite_false, ite_true] at he
    · exact congrArg (Prod.mk false) (S.inj he)
    · exact (hne i j he.symm).elim
    · exact (hne j i he).elim
    · exact congrArg (Prod.mk true) (S.inj (σ.injective he))
  simpa [M,Fintype.card_sigma] using Fintype.card_le_of_injective F hF

#print axioms rational_split
#print axioms plane_split
#print axioms axis_split
#print axioms member_bound
end Reading
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
