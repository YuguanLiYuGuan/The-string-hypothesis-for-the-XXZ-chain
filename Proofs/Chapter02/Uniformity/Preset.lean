import AFQResonant
import AFQSign

/-! From every original choice in Proposition 2.3 to the hypothesis used in
the large-angle cases of §§1, 6 and 7. Boundary shifts modulo 2π and
spin reversal are handled before matching the reflected zeros. -/
noncomputable section
open Filter
open scoped Topology Real Matrix
namespace XXZ.AnnalsGibbs.TBA.Bridge.Lines
open Main Gibbs.Bond.FlipIX
open Inversion.Reorder.Fusion
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Prescribed)
open Complex (I)
set_option autoImplicit false
set_option maxHeartbeats 1350000

variable {L M p s : ℕ} {t α : ℝ}

private theorem chart_poly (d : Boundary) (L : ℕ) {c : Fin (M+1) → ℂ}
    (A : ℂ) (ha : A ≠ 0) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ x,
      Bax.poly Complex.sinh Complex.cosh (A • Selection.flipQ d.per c)
        (ends (d.alt L).per (d.alt L).fst (d.alt L).snd) x =
      C * Bax.poly Complex.sinh Complex.cosh c (ends d.per d.fst d.snd) (π*I-x) := by
  obtain ⟨κ,hκ,h⟩ := Selection.flipQ_eval d.per L 0 d.fst d.snd 0 c
  refine ⟨A*κ,mul_ne_zero ha hκ,fun x => ?_⟩
  rw [mul_assoc,← sel_eval (L:=L) (t:=0) d 0,← h x]
  let f := fun u => (if d.per then (-1:ℂ)^M else -1) * (0 : ℂ → ℂ) (-u)
  rw [← sel_eval (L:=L) (t:=π-0) (d.alt L) f]
  have he : Selection.equation (d.alt L).per L M (π-0) (d.alt L).fst (d.alt L).snd f =
      Selection.equation d.per L M (π-0) (if d.per then d.fst + π*L else -d.fst) (-d.snd) f := by
    cases d <;> rfl
  rw [he,Q.Equation.eval,Q.Equation.eval,dotProduct_smul,smul_eq_mul]

theorem sign_selection {V : Frame L M} {f : Values L M} {q : Coeff L M}
    (d : Boundary) (a : ℂ) (ha : a*a=1) (hp : p ≤ s)
    (ht : Complex.sinh (I*t) ≠ 0)
    (h : Prescribed d.per L M p s t d.fst d.snd V f q) :
    ∃ f' q', Prescribed (d.alt L).per L M (s-p) s (π-t) (d.alt L).fst (d.alt L).snd
      (flipFrame a ha V) f' q' ∧
      ∀ i, ∃ C : ℂ, C ≠ 0 ∧ ∀ x,
        Bax.poly Complex.sinh Complex.cosh (q' i) (ends (d.alt L).per (d.alt L).fst (d.alt L).snd) x =
        C * Bax.poly Complex.sinh Complex.cosh (q i) (ends d.per d.fst d.snd) (π*I-x) := by
  obtain ⟨f',q',hh,hq⟩ := Selection.flip_prescribed a ha hp ht h
  refine ⟨f',q',?_,fun i => ?_⟩
  · cases d with
    | fields => exact hh
    | twisted =>
      simp only [Boundary.snd,neg_zero] at hh
      exact hh
  · obtain ⟨A,hA,hq'⟩ := hq i
    rw [hq']
    exact chart_poly d L A hA

variable {J h' : ℝ} {e : Boundary} {n : ℕ}

/-- The assertion is universal over the permitted bases, including
resonant limits, and over the ordering of the roots at infinity. -/
theorem preset_mirror (h0 : 0 < α) (h1 : α < 1) (hp : p ≤ s)
    (B : JointBasis J h' (Real.cos (π*α)) e n)
    (w : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool)
    (h : PresetRoots p s (neg:=false) (α:=α) B w) :
    PresetRoots (s-p) s (neg:=true) (α:=1-α) (recast B (large_angle α))
      (fun i j => mirror (w i j)) := by
  intro m hm
  obtain ⟨σ,V,f,q,hp₀,hmatch⟩ := h m hm
  obtain ⟨a,ha,hv⟩ := uniform_turn (L:=n+2) (decide (n+2 < 2*m))
  let d := (e.conv J false fun _ => m).at (n+2)
  obtain ⟨f',q',hh,hq⟩ := sign_selection d a ha hp (sinh_ne h0 h1) hp₀
  have hc := same_conv J e false (fun _ => m) (n+2)
  have hsel := hc.prescribed hh
  rw [show π - π * α = π * (1-α) by ring] at hsel
  refine ⟨σ,flipFrame a ha V,f',q',hsel,fun i => ?_⟩
  obtain ⟨hv',C,hC,hp'⟩ := hmatch i
  obtain ⟨D,hD,hd⟩ := hq i
  obtain ⟨F,hF,hf⟩ := Q_mirror (w (σ i))
  refine ⟨?_,D*(C*F),mul_ne_zero hD (mul_ne_zero hC hF),fun x => ?_⟩
  · have he := flipFrame_restr a ha hv'
    rw [hv] at he
    exact he
  · refine (hc.poly (q' i) x).symm.trans ?_
    refine (hd x).trans ((congrArg (D * ·) (hp' (π*I-x))).trans ?_)
    change D * (C * (hyperbolic α).Q (w (σ i)) (π * I - x)) =
      D * (C * F) * (hyperbolic (1-α)).Q (fun j => mirror (w (σ i) j)) x
    rw [← Regime.Qplane_eq (α:=α),← Regime.Qplane_eq (α:=1-α),hf]
    ring

theorem preset_all_large (h0 : 0 < α) (h1 : α < 1)
    (B : ∀ n, JointBasis J h' (Real.cos (π*α)) e n)
    (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool)
    (h : ∀ p s : ℕ, p.Coprime s → α = p / s → ∀ n,
      PresetRoots p s (neg:=false) (α:=α) (B n) (w n)) :
    ∀ p s : ℕ, p.Coprime s → 1-α = p / s → ∀ n,
      PresetRoots p s (neg:=true) (α:=1-α) (recast (B n) (large_angle α))
        (fun i j => mirror (w n i j)) := by
  intro p s hc he n
  obtain ⟨hl,hc',he'⟩ := reduced_complement h0 h1 hc he
  have hx := preset_mirror h0 h1 (Nat.sub_le s p) (B n) (w n) (h _ _ hc' he' n)
  rwa [Nat.sub_sub_self hl] at hx

#print axioms preset_mirror
#print axioms preset_all_large
end XXZ.AnnalsGibbs.TBA.Bridge.Lines
