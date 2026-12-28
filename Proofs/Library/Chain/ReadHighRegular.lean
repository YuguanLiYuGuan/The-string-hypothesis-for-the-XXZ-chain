import ReadHighSplit

/-! Remove one symmetric spin at a time under a nonvanishing condition
on the physical spectral argument. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends.Reading
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 1400000
variable (c : Resonance.Model)

variable {n : ℕ}

theorem auxiliary_zero (e v : ℂ) (f : Amps c 0) : auxiliary c e v f = f := by
  funext q i
  have hi : i = 0 := by apply Fin.ext; simp
  subst i
  simp [auxiliary,R_zero]

theorem physical_zero (w : ℂ) (f : Amps c 0) : physical c w f = sinh w • f := by
  funext q i
  have hi : i = 0 := by apply Fin.ext; simp
  subst i
  cases q <;> simp [physical,Spin.L,Spin.depth,Spin.S,Spin.p]

theorem scalar_extra (e r z : ℂ) (F : Bool → Amps c n) :
    z • (fun x => extra c e r (F x)) = fun x => extra c e r ((z • F) x) := by
  funext x
  exact extra_smul c e r z (F x)

theorem scalar_auxiliary (e v z : ℂ) (F : Bool → Amps c n) :
    z • (fun x => auxiliary c e v (F x)) = fun x => auxiliary c e v ((z • F) x) := by
  funext x
  exact auxiliary_smul c e v z (F x)

theorem through_last (e v u : ℂ) (F : Bool → Amps c n) :
    (fun x => extra c e (v+u) (auxiliary c e (v+c.eta 0) (lastL c u F x))) =
    fun x => extra c e (v+u) (lastL c u (fun y => auxiliary c e (v+c.eta 0) (F y)) x) := by
  have h := disjoint_last c e (v+c.eta 0) u F
  funext x
  exact congrArg (extra c e (v+u)) (congrFun h x)

theorem exchange_regular (e v r w : ℂ) (f : Amps c n)
    (h : r-w = v+((n:ℂ)-1)*c.eta 0)
    (hw : ∀ k : ℕ, sinh (w+k*c.eta 0) ≠ 0) :
    auxiliary c e v (extra c e r (physical c w f)) =
    physical c w (extra c e r (auxiliary c e v f)) := by
  induction n generalizing v with
  | zero => rw [auxiliary_zero,physical_zero,physical_zero,auxiliary_zero,extra_smul]
  | succ n ih =>
    have ht : r-w = v+c.eta 0+((n:ℂ)-1)*c.eta 0 := by rw [h]; push_cast; ring
    have hr : r = v+(w+n*c.eta 0) := by rw [← sub_add_cancel r w,h]; push_cast; ring
    have htail (F : Bool → Amps c n) :
        (fun x => auxiliary c e (v+c.eta 0) (extra c e r (physical c w (F x)))) =
        fun x => physical c w (extra c e r (auxiliary c e (v+c.eta 0) (F x))) := by
      funext x
      exact ih (v+c.eta 0) (F x) ht
    apply separate_inj c
    apply smul_right_injective _ (hw n)
    dsimp only
    rw [split_auxiliary,split_extra,firstR_smul,scalar_auxiliary,scalar_extra,← split_physical,← split_physical]
    dsimp only
    rw [htail,disjoint_first,split_extra,split_auxiliary,hr]
    have hj := through_last c e v (w+n*c.eta 0) (separate c f)
    have he := first_exchange c e v (w+n*c.eta 0)
      (fun x => auxiliary c e (v+c.eta 0) (separate c f x))
    have hh := (congrArg (firstR c e v) hj).trans he
    exact congrArg (fun F x => physical c w (F x)) hh

#print axioms exchange_regular
end XXZ.StringsIX.Highest.Ends.Reading
end
