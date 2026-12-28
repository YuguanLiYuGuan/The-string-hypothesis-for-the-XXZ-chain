import StringsIX.LineIXApply

/-! The rational grid with mesh π/s in the easy plane. -/
noncomputable section
namespace XXZ.StringsIX.LineMeasures.Cylinder
open MeasureTheory Set
open scoped AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000

local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
variable {J : Type*} [Countable J]
  {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ]
  {u : J → Angle} {l : J → ℕ} {a : Angle}
  {m : J → Measure Base} [∀ j, IsFiniteMeasure (m j)]

def mesh (s : ℕ) : Angle := ↑(Real.pi / (s:ℝ))

theorem mesh_period {s : ℕ} (hs : 0 < s) :
    ((2:ℤ)*s) • mesh s = 0 := by
  have hp : ((2:ℤ)*s) • (Real.pi / (s:ℝ)) = 2*Real.pi := by
    rw [zsmul_eq_mul]
    push_cast
    field_simp
  simpa only [mesh,AddCircle.coe_zsmul,AddCircle.coe_period] using
    congrArg (fun r : ℝ => (r : Angle)) hp

theorem mesh_step (s p : ℕ) :
    ((2:ℤ)*p) • mesh s = ↑(2*((p:ℝ)*Real.pi / (s:ℝ))) := by
  have hp : ((2:ℤ)*p) • (Real.pi / (s:ℝ)) = 2*((p:ℝ)*Real.pi / (s:ℝ)) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  simpa only [mesh,AddCircle.coe_zsmul] using
    congrArg (fun r : ℝ => (r : Angle)) hp

def grid (a z : Angle) := ⋃ i : ℤ, slice (a + i • z)

theorem identify_rational {s p : ℕ} (hs : 0 < s) (hc : p.Coprime s)
    (hm : (∑' j, l j * m j univ) = μ univ) (c : Angle)
    (hgrid : ∀ j, ∃ k : ℤ, u j = c + k • mesh s)
    (ha : a = ↑(2*((p:ℝ)*Real.pi / (s:ℝ))))
    (h₀ : μ.restrict (slice c) = (Rows.model embed u a l m).restrict (slice c))
    (h₁ : μ.restrict (slice (c+mesh s)) = (Rows.model embed u a l m).restrict (slice (c+mesh s)) ∨
      μ.restrict (slice (c-mesh s)) = (Rows.model embed u a l m).restrict (slice (c-mesh s)))
    (he : ∀ j : ℤ, Jump μ u l m a (c+j • mesh s)) :
    μ = Rows.model embed u a l m := by
  rw [← mesh_step] at ha
  subst a
  let : IsFiniteMeasure (Rows.model embed u (((2:ℤ)*p) • mesh s) l m) := model_finite hm
  refine LineMeasures.rational cylinder hs hc (mesh_period hs)
    (Rows.full embed_meas (MeasurableSet.iUnion (fun j : ℤ => measurable (c+j • mesh s))) ?_)
    (model_mass hm) h₀ h₁ ?_
  · intro j i
    obtain ⟨k,hk⟩ := hgrid j
    filter_upwards with x
    apply Set.mem_iUnion.mpr
    refine ⟨k+(↑(i.val+1 : ℕ):ℤ)*(2*p), (embed_mem _ _ _).mpr ?_⟩
    rw [hk,add_assoc,add_smul,mul_smul,natCast_zsmul]
  · intro j
    dsimp only
    intro S hS
    exact (he j S hS).unique (model_jump hm _ S hS)

#print axioms mesh_period
#print axioms mesh_step
#print axioms identify_rational
end XXZ.StringsIX.LineMeasures.Cylinder
end
