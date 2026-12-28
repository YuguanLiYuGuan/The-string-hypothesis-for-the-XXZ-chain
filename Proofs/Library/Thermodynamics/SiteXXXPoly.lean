import XXZ.PhaseFourSiteXXX

/-! Rational double rows on a line in the variables (θ,w).
Taking the spectral polynomial in b=w+1/2 implements the
coefficient comparison of step63_ends §§3.1–3.2. -/
noncomputable section
open Polynomial Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step37 Bethe

variable {L M n k d : ℕ} {I : Type*} [DecidableEq I] {f g : ℂ → ℂ}

def Poly (n : ℕ) (f : ℂ → ℂ) := ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ b, p.eval b = f b

theorem Poly.const (n : ℕ) (x : ℂ) : Poly n (fun _ => x) :=
  ⟨C x,by simp,fun _ => eval_C⟩

theorem Poly.id : Poly 1 (fun z => z) := ⟨X,natDegree_X_le,fun _ => eval_X⟩

theorem Poly.mono (hf : Poly n f) (h : n ≤ k) : Poly k f := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p,hp.trans h,he⟩

theorem Poly.add (hf : Poly n f) (hg : Poly n g) : Poly n (fun z => f z + g z) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,e⟩ := hg
  exact ⟨_,natDegree_add_le_of_degree_le hp hq,fun b => by rw [eval_add,h,e]⟩

theorem Poly.sub (hf : Poly n f) (hg : Poly n g) : Poly n (fun z => f z - g z) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,e⟩ := hg
  exact ⟨p-q,(natDegree_sub_le p q).trans (max_le hp hq),fun b => by rw [eval_sub,h,e]⟩

theorem Poly.mul (hf : Poly n f) (hg : Poly d g) : Poly (n+d) (fun z => f z * g z) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,e⟩ := hg
  exact ⟨_,natDegree_mul_le_of_le hp hq,fun b => by rw [eval_mul,h,e]⟩

theorem Poly.sum {κ : Type*} (s : Finset κ) {F : κ → ℂ → ℂ}
    (h : ∀ i ∈ s, Poly n (F i)) : Poly n (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Poly.const n 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Poly.analytic (hf : Poly n f) (z : ℂ) : AnalyticAt ℂ f z := by
  obtain ⟨p,hp',hp⟩ := hf
  have he : f = fun t => ∑ i ∈ range (n+1), p.coeff i * t^i := by
    funext t
    rw [←hp,eval_eq_sum_range' (by omega : p.natDegree < n+1)]
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_id.pow i)

theorem R_poly (i j : I) {w : ℂ → SpinAmplitudes I} (hf : Poly 1 f)
    (hw : ∀ x, Poly n (fun z => w z x)) (x : I → Bool) :
    Poly (1+n) (fun z => R i j (f z) (w z) x) := by
  by_cases h : x i = x j
  · simp only [R,ite_eq_left h]
    exact (hf.add (Poly.const _ _)).mul (hw x)
  simp only [R,ite_eq_right h,swapSpin]
  exact (hf.mul (hw x)).add ((hw _).mono (by omega))

theorem row_poly (i : I) (bs : List I) {θ : ℂ → I → ℂ} {w : ℂ → SpinAmplitudes I}
    (hθ : ∀ j, Poly 1 (fun z => θ z j)) (hf : Poly 1 f)
    (hw : ∀ x, Poly n (fun z => w z x)) (x : I → Bool) :
    Poly (2*bs.length+n) (fun z => row i (θ z) bs (f z) (w z) x) := by
  induction bs generalizing w x n with
  | nil => simpa only [row,List.length_nil,mul_zero,zero_add] using hw x
  | cons j bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+n = 1+(2*bs.length+(1+n)) by omega]
    exact R_poly i j (hf.sub (hθ j))
      (fun y => ih (fun u => R_poly i j (hf.add (hθ j)) hw u) y) x

theorem transfer_poly (M : ℕ) {θ : ℂ → Fin L → ℂ} (hθ : ∀ j, Poly 1 (fun z => θ z j))
    (hf : Poly 1 f) (s t : Sector L M) : Poly (2*L) (fun z => transfer M (θ z) (f z) s t) := by
  have h (j : Option (Fin L)) : Poly 1 (fun z => Option.elim' (0:ℂ) (θ z) j) := by
    cases j with
    | none => exact Poly.const _ _
    | some j => exact hθ j
  let bs := (List.ofFn (id : Fin L → Fin L)).map some
  have term (b : Bool) := row_poly none bs (θ:=fun z => Option.elim' 0 (θ z)) h hf
    (w:=fun _ => auxKet b (basisAmplitude t)) (fun _ => Poly.const 0 _) (addAux b (sectorBits s))
  exact ((term false).add (term true)).mono (by simp [bs])

theorem spectral {θ : Fin L → ℂ} (s t : Sector L M) :
    Poly (2*L) (fun b => transfer M θ (b-1/2) s t) :=
  transfer_poly M (θ:=fun _ => θ) (fun _ => Poly.const _ _) (Poly.id.sub (Poly.const _ _)) _ _

theorem transfer_analytic (M : ℕ) {θ : ℂ → Fin L → ℂ}
    (hθ : ∀ j, Poly 1 (fun z => θ z j)) (u z : ℂ) :
    AnalyticAt ℂ (fun t => transfer M (θ t) u) z :=
  matrix_analyticAt_of_entries fun s t => (transfer_poly M hθ (Poly.const _ u) s t).analytic z

end XXZ.Step61.Site.XXX

end

