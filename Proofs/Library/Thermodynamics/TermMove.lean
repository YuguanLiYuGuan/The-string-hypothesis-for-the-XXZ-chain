import XXZ.PhaseFourTermwise

/-! The substantive physical input may be proved on the left half
and along full sequences. Include every original subsequence and
both signs of the anisotropy. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace XXZ.Step70.Termwise
open Step33 Step37 Step65 Step65.Ray Step65.Physical Angles Shift Relative
variable {u : ℕ → ℝ} {a c : ℝ}
variable {j : ℕ → ℕ}

theorem relax {b : ℝ} {n : ℕ} (h : admissible c n b) :
    admissible (c+1) n b := by
  have he : exp (-((c+1)*n)) ≤ exp (-(c*n)) :=
    exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  exact ⟨h.1,h.2.1,by linarith [h.2.2.1],by linarith [h.2.2.2.1],
    fun x hx => he.trans (h.2.2.2.2 x hx)⟩

theorem left (he : evaluation) (hw : windows)
    (ha : a ∈ Ioo (0:ℝ) (1/2)) (hi : Irrational a) (hc : 0 < c)
    (hj : Tendsto j atTop atTop) (hu : Tendsto u atTop (𝓝 a))
    (hu' : ∀ᶠ i in atTop, admissible c (j i) (u i)) :
    Tendsto (fun i => Jnorm (j i) (u i)) atTop (𝓝 (G a + 2*log (sin (π*a)))) := by
  have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨ha.1,by linarith [ha.2]⟩
  have hx : 2*point a ∈ Ioo (-2:ℝ) 2 :=
    ⟨by linarith [(point_mem ha').1],by linarith [(point_mem ha').2]⟩
  obtain ⟨v,hv,hp⟩ := choose_angle (j:=id) (u:=fun _ => 2*point a)
    hc.le hx tendsto_id tendsto_const_nhds
  rw [show 2*point a/2 = point a by ring,angleOf_point (Ioo_subset_Icc_self ha')] at hv
  have hv' : ∀ᶠ n in atTop, admissible (c+1) n (v n) := by
    filter_upwards [hp,hv.eventually (isOpen_Ioo.mem_nhds ha)] with n hn hv
    exact ⟨hv,hn.2.1,hn.2.2.2⟩
  refine reindex (f:=Jnorm) hv hv' (fun w h1 h2 =>
    full_limit he hw ha hi (by positivity : 0 < c+1) h1 h2) hj hu ?_
  exact hu'.mono fun _ e => relax e

theorem moving (hp : ∀ᶠ n in atTop, Det.AtPositive n) (he : evaluation) (hw : windows) :
    MovingJ := by
  rintro a ha hi j hj u hu ⟨c,hc,hg⟩
  rcases lt_trichotomy a (1/2) with hl|hl|hl
  · have h : a ∈ Ioo (0:ℝ) (1/2) := ⟨ha.1,hl⟩
    apply left he hw h hi hc hj hu
    filter_upwards [hg,hu.eventually (isOpen_Ioo.mem_nhds h)] with i hh hk
    exact ⟨hk,hh.2⟩
  · exact False.elim (hi ⟨(1/2:ℚ),by simpa using hl.symm⟩)
  have h : 1-a ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith [ha.2],by linarith⟩
  have ht := hu.const_sub 1
  have h' : ∀ᶠ i in atTop, admissible c (j i) (1-u i) := by
    filter_upwards [hg,ht.eventually (isOpen_Ioo.mem_nhds h)] with i hh hk
    exact ⟨hk,by simpa using hh.2.1.natCast_sub 1,Reflect.avoids hh.2.2⟩
  have hv := left he hw h (by simpa using hi.natCast_sub 1) hc hj ht h'
  rw [G_reflect ha.2.le,mul_sub,mul_one,sin_pi_sub] at hv
  apply hv.congr'
  filter_upwards [hj.eventually hp,hg] with i h1 h2
  exact Reflect.Jnorm (Mirror.comparison h1) h2.1 h2.2.1

end XXZ.Step70.Termwise
end
