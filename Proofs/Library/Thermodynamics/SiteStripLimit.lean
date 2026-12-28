import XXZ.PhaseFourSiteStripWindow

/-! Step 70 fusion §1.1 (5). The order M+1 probes use a strip of
angular length d=M+2 in the fusion formula. Return to the
original starting index i only after deriving the interior limit. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace XXZ.Step70.Fusion.Band
open Step33 Step37.FcWronskian Step61.Site.Fusion.Spin.Pass Angles
attribute [local instance] period
variable {u : ℕ → ℝ} {a x θ : ℝ} {b : Bool} {M n : ℕ} {i j : ℤ}
  {d : ∀ n, Step65.Physical.Data n (u n)} {r : ∀ n, Word n}

theorem field_log (i j : ℤ) (b : Bool) (a x θ : ℝ) :
    field x a θ i = Single.bandLog b x (azimuth a θ i-base b-j*(2*π)) := by
  rw [field,cos_azimuth,(base_id b j (azimuth a θ i)).2,Single.bandLog,sub_eq_add_neg (cosh x)]

theorem predicted_main (M : ℕ) (b : Bool) (i j : ℤ) (a x θ : ℝ) :
    Single.predicted (M+1) b (π*a) (x+offset M b i j a θ*Complex.I) =
      mainA (field x a θ) i (i+M+2) := by
  have he : ((M+1:ℕ):ℝ)/(2*(((M+1:ℕ):ℝ)+1)) = 1/2-bias i (i+M+2) := by
    unfold bias
    push_cast
    rw [show (i:ℝ)+M+2-i=M+1+1 by ring]
    field_simp
    ring
  have hl : offset M b i j a θ - (((M+1:ℕ):ℝ)+1)*(π*a) = azimuth a θ i-base b-j*(2*π) := by
    unfold offset middle;push_cast;ring
  have hr : offset M b i j a θ + (((M+1:ℕ):ℝ)+1)*(π*a) = azimuth a θ (i+M+2)-base b-j*(2*π) := by
    unfold offset middle azimuth;push_cast;ring
  simp only [Single.predicted,Single.expected,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add,hl,hr,he,
    mainA,field_log i j b a x θ,field_log (i+M+2) j b a x θ]
  ring

theorem line_centered (d : ∀ n, Step65.Physical.Data n (u n)) (r : ∀ n, Word n)
    (hm : ∀ n, u n ∈ Ioo (0:ℝ) 1) (hi : ∀ n, Irrational (u n))
    (hx : x ≠ 0) (θ : ℝ) (M : ℕ) (b : Bool) (i j : ℤ) (n : ℕ) :
    line d r x θ i (M+1) n =
      centered (M+1) b d r n (x+offset M b i j (u n) θ*Complex.I) := by
  have hv : (start M b (u n) x (offset M b i j (u n) θ)).re ≠ 0 := by
    simp [start,Step61.Site.Fusion.Spin.MetricForm.Line.point,
      Step61.Site.Fusion.Spin.MetricForm.Line.anisotropy,hx]
  rw [line,initial_eq_start _ _ _ b M i j,probe_period (d n) (hm n) (hi n) (r n) _ hv]
  simp [centered,start,Step61.Site.Fusion.Spin.MetricForm.Line.point,
    Step61.Site.Fusion.Spin.MetricForm.Line.anisotropy,Step61.Site.Fusion.Spin.MetricForm.Line.phase,
    Single.left,base]


theorem Both.main (h : Both d r a) (hu : Tendsto u atTop (𝓝 a))
    (hm : ∀ n, u n ∈ Ioo (0:ℝ) 1) (hi : ∀ n, Irrational (u n))
    (hx : x ≠ 0) (ht : InStrip M b i j a θ) :
    Tendsto (fun n => rlog n (line d r x θ i (M+1) n)) atTop
      (𝓝 (mainA (field x a θ) i (i+M+2))) := by
  let S := part M b a x
  have hs : IsOpen S := open_part M b a x
  have hr := h.regular hu hm hi M b x
  have h₀ := center_part ht hx
  have hz := Region.positive ht
  have hk : Region M b a 0 := Region.shorter ht (by simp)
  let v := Single.predicted (M+1) b (π*a)
  let g := Single.gradient (M+1) b (π*a)
  have hg : AnalyticOnNhd ℂ g S := fun z hz =>
    Single.analytic_gradient _ _ _ (right_ne_zero_of_mul hz.1.ne')
  have hv : ∀ z ∈ S, Single.Directional v g z := fun z hz =>
    Single.predicted_deriv _ _ _ (right_ne_zero_of_mul hz.1.ne')
  have he : ∀ᶠ y : ℝ in 𝓝 x, Tendsto (fun n => Single.values (centered (M+1) b d r) n y)
      atTop (𝓝 (v y)) ∧ Single.Tangent (Single.values (centered (M+1) b d r)) v g y Complex.I := by
    filter_upwards [(Complex.continuous_ofReal.tendsto x).eventually (hs.mem_nhds h₀),
      eventually_ne_nhds hx] with y hy hy'
    exact ⟨h.center hu hm hi hy' hk,h.tangent hu hz hy' hs hy hr⟩
  have hc : Continuous (fun a => x+offset M b i j a θ*Complex.I) := by
    unfold offset middle azimuth; fun_prop
  have hlim := Single.interior hr hs (connected_part M b a x) hg hv h₀ he (segment_part ht hx)
    ((hc.tendsto a).comp hu)
  rw [←predicted_main M b i j a x θ]
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  exact congrArg (rlog n) (line_centered d r hm hi hx θ M b i j n).symm

theorem Both.adjacent (h : Both d r a) (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a)
    (hu : Tendsto u atTop (𝓝 a)) (hm : ∀ n, u n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (u n)) (hx : x ≠ 0) : AdjacentOrders d r x a := by
  intro θ _ i M ht
  obtain ⟨b,j,hb⟩ := representative (θ:=θ) (i:=i) (M:=M) ha hi (by simpa [add_assoc] using ht)
  exact ⟨(h.small ha hi).product hx θ i M ht,h.main hu hm hi' hx hb⟩

theorem actual (d : ∀ n, Step65.Physical.Data n (u n))
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (hu : Tendsto u atTop (𝓝 a))
    (hm : ∀ n, u n ∈ Ioo (0:ℝ) 1) (hi' : ∀ n, Irrational (u n)) :
    ∃ E : ∀ n, Finset (Word n), (∀ n, ((E n).card:ℝ) ≤ budget n) ∧
      ∀ r : ∀ n, Word n, (∀ᶠ n in atTop, r n ∉ E n) →
        Small d r a ∧ ∀ x : ℝ, x ≠ 0 → AdjacentOrders d r x a := by
  obtain ⟨E,hE,he⟩ := complete d hu hm hi'
  exact ⟨E,hE,fun r hr => ⟨(he r hr).small ha hi,fun _ hx => (he r hr).adjacent ha hi hu hm hi' hx⟩⟩

theorem actual_rates (d : ∀ n, Step65.Physical.Data n (u n))
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (hu : Tendsto u atTop (𝓝 a))
    (hm : ∀ n, u n ∈ Ioo (0:ℝ) 1) (hi' : ∀ n, Irrational (u n)) :
    ∃ E : ∀ n, Finset (Word n), (∀ n, ((E n).card:ℝ) ≤ budget n) ∧
      ∀ r : ∀ n, Word n, (∀ᶠ n in atTop, r n ∉ E n) →
        Small d r a ∧ ∀ x : ℝ, x ≠ 0 →
          Realizes (fun n => physical n (Q n ((d n).w (r n))) x (u n)) x a := by
  obtain ⟨E,hE,he⟩ := actual d ha hi hu hm hi'
  exact ⟨E,hE,fun r hr => ⟨(he r hr).1,fun x hx =>
    ((he r hr).2 x hx).realizes hx hi hu hm hi'⟩⟩

end XXZ.Step70.Fusion.Band
end

