import StringsIX.WronskianNonzero
import StringsIX.WronskianAngles

/-! §2 (wrons). The two solutions are the ones with opposite
magnetization; they need not have distinct roots or maximal degree. -/
noncomputable section
namespace XXZ.StringsIX.Wronskian
open Complex AnnalsGibbs
open Terminal (angle primitive)
variable {p s L N M : ℕ} {η z : ℂ} {g h : ℝ} {τ : ℂ → ℂ}
  {a : Fin (N+1) → ℂ} {b : Fin (M+1) → ℂ}
set_option maxHeartbeats 1200000

theorem periodic_result (hs : 1 < s) (hp : p.Coprime s) (hsum : N+M=L)
    (hz : z ≠ 0) (hno : z^s ≠ (-1:ℂ)^(p*L))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hP : (Q.periodic L N sinh cosh (fun u => τ u / z) (angle p s) z⁻¹).TQ (per a))
    (hR : (Q.periodic L M sinh cosh τ (angle p s) z).TQ (per b)) :
    ∃ c : ℂ, c ≠ 0 ∧
      (∀ u, W (per a) (per b) (fun _ => 1) (fun _ => z) (angle p s) u = c * sinh u ^ L) ∧
      ∀ u : ℂ, u.re ≠ 0 → per b (2*u-angle p s) ≠ 0 ∨ per b (2*u+angle p s) ≠ 0 := by
  have hpos : 0 < s := by omega
  have hf := periodic_degree a b (angle p s) z
  rw [hsum] at hf
  obtain ⟨c,hc⟩ := periodic_constant ((primitive hpos hp).ne_one hs) hf
    (periodic_shift hz hP hR)
  have hn : c ≠ 0 := by
    refine wronskian_nonzero (per_span a _) (per_span b _) (Span.const 1)
      (Span.const z) (per_hit ha _) (per_hit hb _) (sign_sq p hpos) hc ⟨0,?_⟩
    simpa [phase p hpos,hsum,orbit,← pow_mul] using hno.symm
  refine ⟨c,hn,hc,fun u hu => adjacent (P:=per a) (A:=fun _ => 1) (B:=fun _ => z) ?_⟩
  rw [hc]
  exact mul_ne_zero hn (pow_ne_zero _ (sh hu))

theorem open_result (hs : 1 < s) (hp : p.Coprime s) (hsum : N+M=L)
    (hno : ∃ v, orbit (B (angle p s) g h) (angle p s) s v ≠
      orbit (fun x => B (angle p s) g h (-x)) (angle p s) s v)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hP : (Q.openEnds L N sinh cosh τ (angle p s) (-g) (-h)).TQ (ends a))
    (hR : (Q.openEnds L M sinh cosh τ (angle p s) g h).TQ (ends b)) :
    ∃ c : ℂ, c ≠ 0 ∧
      (∀ u, W (ends a) (ends b) (B (angle p s) g h) (fun x => B (angle p s) g h (-x))
        (angle p s) u = c * (sinh (2*u)*sinh u ^ (2*L))) ∧
      ∀ u : ℂ, u.re ≠ 0 → ends b (2*u-angle p s) ≠ 0 ∨ ends b (2*u+angle p s) ≠ 0 := by
  have hpos : 0 < s := by omega
  have hf := open_degree a b (angle p s) g h
  rw [hsum] at hf
  obtain ⟨c,hc⟩ := open_constant ((primitive hpos hp).ne_one hs) hf (open_shift hP hR)
    (open_vanish _ _ _ _ _)
  have hn : c ≠ 0 := by
    obtain ⟨v,hv⟩ := hno
    refine wronskian_nonzero (ends_span a _) (ends_span b _) (B_span _ _ _)
      (B_neg _ _ _) (ends_hit ha _) (ends_hit hb _) (sign_sq p hpos) hc ⟨v,?_⟩
    rw [← Nat.mul_add,pow_mul,sign_sq p hpos,one_pow,one_mul]
    exact hv
  refine ⟨c,hn,hc,fun u hu => adjacent (P:=ends a)
    (A:=B (angle p s) g h) (B:=fun x => B (angle p s) g h (-x)) ?_⟩
  rw [hc]
  exact mul_ne_zero hn (mul_ne_zero (twice hu) (pow_ne_zero _ (sh hu)))

#print axioms periodic_result
#print axioms open_result
end XXZ.StringsIX.Wronskian
end
