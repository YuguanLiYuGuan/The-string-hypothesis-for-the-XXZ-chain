import XXZ.PhaseFourDetShiftInverse

/-! Step 60 isotropic §§3–4. For a simple homogeneous rational
solution the lifted branch has the required Jacobian order. -/
noncomputable section
open Polynomial Filter Matrix Complex
open scoped Topology
namespace XXZ.Step65.Det.Isotropic.Rational
open Step37.FcWronskian
open Step61.Auxiliary (first full)
variable {n m : ℕ}

theorem limiting_pair (w : Domain n m) (hx : full 0 K w.1 = X*X^(2*n))
    (hl : Large.Solution (n-m) (coordV w) (coordR w)) :
    Limit n m (coordU w) (coordP w) (coordV w) (coordR w) := by
  refine ⟨hl.equation,hl.constant,primitive w.1,?_⟩
  intro v
  simp only [coordU,coordP,rebuilt w.1 (coordV w) hl.constant]
  have hs : s.eval (v^2) = (v+1/2)^2+(v-1/2)^2 := by simp [s];ring
  have ht : t.eval (v^2) = (v+1/2)^2*(v-1/2)^2 := by simp [t];ring
  rw [Shift.full_eq] at hx
  have h : Shift.diff s t (P₀ w.1) (first w.1) = X^(2*n) := mul_left_cancel₀ X_ne_zero hx
  rw [←Shift.eval_diff _ _ _ _ hs ht,h,eval_pow,eval_X,
    show (v+1/2)^2-(v-1/2)^2 = 2*v by ring]

theorem scale_power (k : ℕ) (z : ℂ) : (X^k : ℂ[X]).scaleRoots z = X^k := by
  ext i
  by_cases hi : i = k <;> simp [hi,coeff_scaleRoots,coeff_X_pow]

def Strong (x : Point n m) : Prop :=
  ∃ (w : ℂ → Index n → ℂ) (u p V R : ℂ → ℂ[X]),
    Branch n m w u p V R ∧ u 0 = first x ∧
    (∀ᶠ z in 𝓝 (0:ℂ), site n (cosh z) (w z) = X^(2*n)) ∧
    meromorphicOrderAt (fun z => (J (cosh z) (w z)).det) 0 =
      (((2*(m*(2*n-m-1)):ℕ):ℤ):WithTop ℤ) ∧
    (∀ᶠ z in 𝓝[≠] (0:ℂ), (J (cosh z) (w z)).det ≠ 0) ∧
    AnalyticAt ℂ w 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), (p z).degree < m ∧ (R z).degree < n-m

theorem strong (hm : m ≤ n) (x : Point n m) (hx : full 0 K x = X*X^(2*n))
    (hs : Simple x) : Strong x := by
  obtain ⟨V,R,hL⟩ := Large.exists_solution (n-m)
  let y : LargePoint (n-m) := Isotropic.pack (n-m) V R
  have hy : Q (n-m) y = V := Q_pack ⟨hL.degree,hL.monic⟩ _
  have ht : T (n-m) y = R := T_pack _ hL.bound
  have h0 : Large.Solution (n-m) (Q (n-m) y) (T (n-m) y) := by rwa [hy,ht]
  obtain ⟨f,hf,hf0,he⟩ := solve hm (X^(2*n)) (x,y) hx hs h0
  have hc : (X^(2*n) : ℂ[X]).IsMonicOfDegree (2*n) := ⟨natDegree_X_pow _,monic_X_pow _⟩
  have hl : Large.Solution (n-m) (coordV (f 0)) (coordR (f 0)) := by rw [hf0];exact h0
  obtain ⟨hu,hv,hp,hr⟩ := families hf hl.constant
  have hb : Branch n m (fun z => original z (f z)) (fun z => coordU (f z))
      (fun z => coordP (f z)) (fun z => coordV (f z)) (fun z => coordR (f z)) := by
    refine ⟨hu,hp,hv,hr,hm,.of_forall fun z => ⟨coordU_monic _,coordV_monic _,
      natDegree_le_of_degree_le (coordP_small _).le,natDegree_le_of_degree_le (coordR_small _).le⟩,
      limiting_pair (f 0) (by rw [hf0];exact hx) hl,.of_forall fun z => original_eq hm z _⟩
  obtain ⟨hreg,hn⟩ := regular hm hc hf (by rw [hf0];exact hs) hl he hb
  refine ⟨_,_,_,_,_,hb,by rw [hf0];rfl,?_,hb.jacobian hreg,hn,
    original_analytic hm hf hl.constant,.of_forall fun z => ⟨coordP_small _,coordR_small _⟩⟩
  filter_upwards [he] with z hz
  exact (decode_site hm hc hz (original_eq hm z (f z)).1
    (original_eq hm z (f z)).2).trans (scale_power _ _)

end XXZ.Step65.Det.Isotropic.Rational
