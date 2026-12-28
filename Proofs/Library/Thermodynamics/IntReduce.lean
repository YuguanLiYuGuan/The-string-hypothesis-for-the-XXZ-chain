import XXZ.PhaseFourIntPoly

/-! Rescale the inputs by degree before eliminating either shifted argument.
The two symmetric functions in the scaled variable have integral coefficients. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Integral
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}


theorem succ_A {d : ℕ} (a z : ℂ) (u : Fin (d+1) → ℂ) :
    Y₁ (d+1) (reduce (cosh z) (d+1) a u).1 =
    itp.aSum z * Y₁ d (reduce (cosh z) d a (fun i => u i.succ)).1 +
      Y d (reduce (cosh z) d a (fun i => u i.succ)).2 := by
  apply Polynomial.funext
  intro y
  rw [Y₁eval,reduce]
  simp only [itp.aSum,argSum,eval_add,eval_mul,eval_C,eval_X,Y₁eval,Yeval,pow_succ]
  ring

theorem succ_B {d : ℕ} (a z : ℂ) (u : Fin (d+1) → ℂ) :
    Y (d+1) (reduce (cosh z) (d+1) a u).2 =
    C (4^(d+1)*u 0) -
      itp.aProd z * Y₁ d (reduce (cosh z) d a (fun i => u i.succ)).1 := by
  apply Polynomial.funext
  intro y
  rw [Yeval,reduce]
  simp only [itp.aProd,argProd,eval_sub,eval_mul,eval_C,eval_pow,eval_X,Y₁eval,pow_succ]
  ring

theorem itp.reduce_pair {d : ℕ} {a : ℂ} (ha : represented (n:=n) (fun _ => a))
    {u : Line n → Fin d → ℂ} (hu : ∀ i, represented (fun p => 4^(d-i.val)*u p i)) :
    itp (fun p => Y₁ d (reduce (cosh p.η) d a (u p)).1) ∧
    itp (fun p => Y d (reduce (cosh p.η) d a (u p)).2) := by
  induction d with
  | zero =>
    simp [reduce,Y,Y₁,changeY,itp.zero,itp.c ha]
  | succ d ih =>
    obtain ⟨h₁,h₂⟩ := ih (u:=fun p i => u p i.succ) (fun i => by simpa using hu i.succ)
    simp_rw [succ_A, succ_B]
    exact ⟨(asum.mul h₁).add h₂,(c (by simpa using hu 0)).sub (aprod.mul h₁)⟩

theorem site_scaled (z : ℂ) (w : Index n → ℂ) :
    let q := reduce (cosh z) n 1 (w ∘ Sum.inl)
    let t := reduce (cosh z) n 0 (w ∘ Sum.inr)
    Y (2*n) (site n (cosh z) w) =
      itp.aProd z * (Y₁ n q.1)^2 + itp.aSum z * Y₁ n q.1 * Y n q.2 + (Y n q.2)^2 +
        (C 4 + X) * (Y₁ n t.1 * Y n q.2 - Y n t.2 * Y₁ n q.1) := by
  dsimp only
  apply Polynomial.funext
  intro y
  rw [Yeval,site]
  simp only [product,divided,argProd,argSum,itp.aProd,itp.aSum,eval_add,eval_sub,eval_mul,
    eval_C,eval_pow,eval_X,eval_one,Y₁eval,Yeval,mul_comm 2 n,pow_mul]
  ring

def degIn (i : Index n) := n-(Sum.elim Fin.val Fin.val i)
def degOut (i : Index n) := 2*n-(finSumFinEquiv i).val

theorem site_integral {w : Line n → Index n → ℂ}
    (hw : ∀ i, represented (fun p => 4^(degIn i)*w p i)) :
    itp (fun p => Y (2*n) (site n (cosh p.η) (w p))) := by
  have ⟨qa,qb⟩ := itp.reduce_pair represented.one
    (u:=fun p => w p ∘ Sum.inl) (fun i => hw (.inl i))
  have ⟨ta,tb⟩ := itp.reduce_pair represented.zero
    (u:=fun p => w p ∘ Sum.inr) (fun i => hw (.inr i))
  have h : itp (n:=n) (fun _ => C 4 + X) := by simpa using (itp.num (n:=n) 4).add itp.x
  simp_rw [site_scaled]
  exact (((itp.aprod.mul qa.sq).add ((itp.asum.mul qa).mul qb)).add qb.sq).add
    (h.mul ((ta.mul qb).sub (tb.mul qa)))

theorem output {w : Line n → Index n → ℂ}
    (hw : ∀ i, represented (fun p => 4^(degIn i)*w p i)) (i : ℕ) (hi : i ≤ 2*n) :
    represented (fun p => 4^(2*n-i)*(site n (cosh p.η) (w p)).coeff i) := by
  simpa only [Ycoeff,pow_sub₀ 4 (by norm_num : (4:ℂ) ≠ 0) hi]
    using site_integral hw i

end XXZ.Step65.Integral
end
