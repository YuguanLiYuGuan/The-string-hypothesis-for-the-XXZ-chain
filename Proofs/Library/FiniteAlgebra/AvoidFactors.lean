import XXZ.PhaseThreeLimitMap
import XXZ.PhaseThreeOrbitLocal

/-! Step 61 §§3–4. The bad loci for a proposed limit (R,f,H)
in the polynomial equation (1) are images of spaces with fewer
parameters. This does not by itself prove that every sequence of
solutions has a limit in those coordinates. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Limit
variable {n m b d s k : ℕ}
local notation "ev" => MvPolynomial.eval

theorem low_dim {d m : ℕ} (h : d < m) (F : Fin m → MvPolynomial (Fin d) ℂ) :
    ∃ p : MvPolynomial (Fin m) ℂ, p ≠ 0 ∧ ∀ x : Fin d → ℂ, ev (fun i => ev x (F i)) p = 0 := by
  have ha : ¬AlgebraicIndependent ℂ F := by
    intro hi
    have hc := hi.cardinalMk_le_trdeg
    simp [MvPolynomial.trdeg_of_isDomain] at hc
    omega
  rw [algebraicIndependent_iff] at ha
  push Not at ha
  obtain ⟨p,hp,hp0⟩ := ha
  refine ⟨p,hp0,fun x => ?_⟩
  have he : (MvPolynomial.aeval (R:=ℂ) x).comp (MvPolynomial.aeval F) =
      MvPolynomial.aeval (fun i => ev x (F i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [MvPolynomial.aeval_eq_eval]
  rw [←MvPolynomial.aeval_eq_eval,←he,AlgHom.comp_apply,hp,map_zero]

def tailMonic (d : ℕ) : Polynomial (MvPolynomial (Fin (d+1)) ℂ) :=
  X^d + ∑ i : Fin d, C (MvPolynomial.X i.succ) * X^i.val

theorem tail_values (T : ℂ[X]) (h : T.Monic) (hd : T.natDegree = d) (a : ℂ) :
    ∃ y : Fin (d+1) → ℂ, y 0 = a ∧ (tailMonic d).map (ev y) = T := by
  let y : Fin (d+1) → ℂ := Fin.cons (α:=fun _ => ℂ) a (fun i : Fin d => T.coeff i.val)
  refine ⟨y,rfl,?_⟩
  simp only [tailMonic,Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_sum,
    Polynomial.map_mul,map_C,MvPolynomial.eval_X, y, Fin.cons_succ]
  rw [Fin.sum_univ_eq_sum_range (fun i => C (T.coeff i) * X^i)]
  conv_rhs => rw [T.as_sum_range_C_mul_X_pow,hd,sum_range_succ]
  rw [←hd,h.coeff_natDegree,C_1,one_mul,add_comm]

theorem generic_avoid (hb : b+m ≤ 2*n) (hs : 2 ≤ s)
    (f : ℂ → ℂ[X]) (hm : ∀ a, (f a).Monic) (hd : ∀ a, (f a).natDegree=s)
    (G : ∀ i : ℕ, Polynomial (MvPolynomial (Fin (i+1)) ℂ))
    (hg : ∀ i : ℕ, ∀ y : Fin (i+1) → ℂ, (G i).map (ev y) = f (y 0)) :
    ∃ p : Polys n, p ≠ 0 ∧ ∀ x : Point n, ev x p ≠ 0 → ∀ a, ¬f a ∣ monicValue b m x := by
  classical
  by_cases he : m < s
  · refine ⟨1,one_ne_zero,fun x _ a h => ?_⟩
    have hh := natDegree_le_of_dvd h (monic_deg b m x).1.ne_zero
    rw [hd,(monic_deg b m x).2] at hh
    omega
  let J : Fin m → Id n := fun i => ⟨b+i.val,by omega⟩
  have hj : Function.Injective J := by
    intro i j ht
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val ht))
  let D := m-s
  let F := G D * tailMonic D
  obtain ⟨p,hp,h⟩ := low_dim (show D+1 < m by unfold D;omega)
    (fun i : Fin m => F.coeff i.val)
  refine ⟨MvPolynomial.rename J p,(map_ne_zero_iff _
    (MvPolynomial.rename_injective _ hj)).mpr hp,?_⟩
  intro x hx a hdiv
  obtain ⟨T,ht⟩ := hdiv
  obtain ⟨h0,h1⟩ := monic_deg b m x
  rw [ht] at h0 h1
  have hT : T.Monic := by
    have hne : T ≠ 0 := (mul_ne_zero_iff.mp h0.ne_zero).2
    simpa [Monic,leadingCoeff_mul,(hm a).leadingCoeff] using h0.leadingCoeff
  rw [natDegree_mul (hm a).ne_zero hT.ne_zero,hd] at h1
  obtain ⟨y,hy,hy'⟩ := tail_values T hT (show T.natDegree = D by unfold D;omega) a
  have hl : (fun i : Fin m => ev y (F.coeff i.val)) = x ∘ J := by
    funext i
    rw [←coeff_map, show F.map (ev y) = monicValue b m x by
      rw [ht];unfold F;rw [Polynomial.map_mul,hg,hy,hy']]
    simp [monic_coeff,monicVar,i.isLt,variableAt,show b+i.val < 2*n by omega,J]
  specialize h y
  rw [hl] at h
  rw [MvPolynomial.eval_rename] at hx
  exact hx h


def Admissible (Z : ℂ[X]) (k s : ℕ) (x : Point n) :=
  Orbit.NoOrbit Z (monicValue (2*k) (n-k*s) x) ∧
  ∀ a : ℂ, ¬(X-C a)^2 ∣ monicValue 0 (2*k) x

theorem general_admissible (hs : 2 ≤ s) (Z : ℂ[X]) (hz : Z.Monic) (hd : Z.natDegree = s)
    (hk : k*s ≤ n) (F : Eqns n) :
    ∃ b : Polys n, b ≠ 0 ∧ ∀ y : Point n, ev y b ≠ 0 →
      ∀ x : Solutions F y, Admissible Z k s x.val := by
  have hk' := Nat.mul_le_mul_left k hs
  have hu : 0 < Z.degree := by rw [degree_eq_natDegree hz.ne_zero,hd];exact_mod_cast (by omega : 0 < s)
  obtain ⟨p,hp,he⟩ := generic_avoid (by omega : 2*k+(n-k*s) ≤ 2*n) hs
    (fun a => Z-C a) (fun _ => hz.sub_of_left (degree_C_le.trans_lt hu))
    (fun _ => by rw [natDegree_sub_C,hd])
    (fun i => Z.map MvPolynomial.C - C (MvPolynomial.X 0)) (by
      intro i y
      rw [Polynomial.map_sub,map_C,MvPolynomial.eval_X,Polynomial.map_map]
      have ha : (ev y).comp MvPolynomial.C = RingHom.id ℂ := by ext; simp
      rw [ha,Polynomial.map_id])
  obtain ⟨q,hq,hh⟩ := generic_avoid (by omega : 0+2*k ≤ 2*n) (le_refl 2)
    (fun a => (X-C a)^2) (fun a => (monic_X_sub_C a).pow 2)
    (fun a => by rw [natDegree_pow,natDegree_X_sub_C,mul_one])
    (fun i => (X-C (MvPolynomial.X 0))^2) (by intro i y; simp)
  obtain ⟨b,hb,hb'⟩ := RegularMap.general F _ (mul_ne_zero hp hq)
  refine ⟨b,hb,fun y hy x => ?_⟩
  have hx := ((hb' y hy).2 x).1
  rw [map_mul,mul_ne_zero_iff] at hx
  exact ⟨he x.val hx.1,hh x.val hx.2⟩

theorem general_admissible_all (n : ℕ) (hs : 2 ≤ s) (Z : ℂ[X]) (hz : Z.Monic)
    (hd : Z.natDegree = s) (F : ℕ → Eqns n) :
    ∃ b : Polys n, b ≠ 0 ∧ ∀ y : Point n, ev y b ≠ 0 →
      ∀ k ≤ n/s, ∀ x : Solutions (F k) y, Admissible Z k s x.val := by
  obtain ⟨b,hb,hb'⟩ := all_principal
    (fun i : Fin (n/s+1) => fun y => ∀ x : Solutions (F i.val) y, Admissible Z i.val s x.val)
    (fun i => general_admissible hs Z hz hd
      ((Nat.le_div_iff_mul_le (by omega : 0 < s)).mp (Nat.le_of_lt_succ i.isLt)) _)
  exact ⟨b,hb,fun y hy k hk => hb' y hy ⟨k,by omega⟩⟩

theorem Admissible.coprime {Z : ℂ[X]} {x : Point n} (h : Admissible Z k s x)
    {P S : ℂ[X]} {a : ℂ}
    (hf : monicValue 0 (2*k) x = C a * P^2 - X*wronskian P S) :
    IsCoprime P S := by
  classical
  rw [←EuclideanDomain.gcd_isUnit_iff,isUnit_iff_degree_eq_zero]
  by_contra hne
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root _ hne
  have hd := dvd_iff_isRoot.mpr hu
  obtain ⟨p,hp⟩ := dvd_trans hd (EuclideanDomain.gcd_dvd_left P S)
  obtain ⟨v,hv⟩ := dvd_trans hd (EuclideanDomain.gcd_dvd_right P S)
  refine h.2 u ⟨C a * p^2 - X*wronskian p v,?_⟩
  rw [hf,hp,hv]
  unfold wronskian
  rw [derivative_mul,derivative_mul]
  ring


open Auxiliary

-- Same top coefficient computation as Auxiliary.full_top.
theorem center_top {p b : ℕ} (hpb : p ≤ b) (x : Idx p b → ℂ) :
    (centerPolynomial x).coeff (p+b) = 1 := by
  rw [centerPolynomial_coeff,top,map_sum,
    sum_eq_single_of_mem b (mem_range.mpr (by omega)),Nat.add_sub_cancel_right]
  · by_cases h : p = b
    · subst b
      simp [subTerm, P, S, A]
    · have h' : p < b := lt_of_le_of_ne hpb h
      have hn : ordinary b p ≠ 0 := fun h0 => h ((ordinary_skew.zero b p).mp h0).symm
      simp [subTerm, S, P, h'.ne', show ¬b<p by omega, leadS, hn]
  intro i hi hne
  rcases lt_or_gt_of_ne hne with h|h
  · have he : P p b (p+b-i) = 0 := by
      simp [P,show ¬p+b-i<p by omega,show p+b-i ≠ p by omega]
    simp [subTerm,he]
  · have he : P p b i = 0 := by simp [P,show ¬i<p by omega,show i ≠ p by omega]
    have ht : S p b (leadS (ordinary) p b) i = 0 := by
      simp [S,show ¬i<b by omega,show i ≠ p by omega,h.ne']
    simp [subTerm,he,ht]


theorem center_high {p b : ℕ} (hpb : p ≤ b) (x : Idx p b → ℂ) (l : ℕ) (hl : p+b < l) :
    (centerPolynomial x).coeff l = 0 := by
  rw [centerPolynomial_coeff,top]
  apply (congrArg (ev x) (show _ = (0 : MvPolynomial (Idx p b) ℂ) from ?_)).trans (map_zero _)
  apply sum_eq_zero
  intro i hi
  by_cases h : i ≤ b
  · have he : P p b (l-i) = 0 := by simp [P,show ¬l-i<p by omega, show l-i≠p by omega]
    simp [subTerm,he]
  have he : P p b i = 0 := by simp [P,show ¬i<p by omega,show i≠p by omega]
  have ht : S p b (leadS ordinary p b) i = 0 := by simp [S,show ¬i<b by omega,show i≠b by omega]
  simp [subTerm,he,ht]

theorem center_eq {r : ℕ} (hn : k ≤ n) (x : Point n)
    (y : localFibre k r (segment n k r x)) :
    centerPolynomial y.val = monicValue 0 (2*k) x := by
  have hr := y.property.1
  have ht : k-r+(k+r) = 2*k := by omega
  ext i
  rcases lt_trichotomy i (2*k) with h|h|h
  · let v : Var k r := finSumFinEquiv.symm ⟨i,by omega⟩
    have he : eqIndex v = i := by simp [eqIndex,v]
    have h' := (centerPolynomial_low y.val v).trans (y.property.2 v)
    rw [he] at h'
    rw [h']
    simp [segment,he,monic_coeff,monicVar,h,variableAt,show i < 2*n by omega]
  · rw [h,←ht,center_top (by omega),ht]
    simp [monic_coeff,monicVar]
  · rw [center_high (by omega) _ _ (by omega)]
    simp [monic_coeff,monicVar,show ¬i<2*k by omega,h.ne']

theorem local_coprime {r : ℕ} {Z : ℂ[X]} (hn : k ≤ n) (x : Point n)
    (hx : Admissible Z k s x)
    (y : localFibre k r (segment n k r x)) :
    IsCoprime (first y.val) (second ordinary y.val) :=
  hx.coprime (a:=scalar y.val) (center_eq hn x y).symm

end XXZ.Step61.Limit
