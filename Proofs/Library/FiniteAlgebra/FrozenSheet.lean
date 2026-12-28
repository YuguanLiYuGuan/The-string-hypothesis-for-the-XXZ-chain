import XXZ.PhaseThreeFrozenValue
import XXZ.PhaseThreeFrozenNested
import XXZ.PhaseThreePrimitiveLow
import XXZ.PhaseThreePrimitiveHigh
import XXZ.PhaseThreeAtSign
import XXZ.PhaseThreeRamifiedPhysical

/-! Obtain the occupation tests without a priori radius or sign data. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace XXZ.Step61.Fixed.Anchor
open FusionPhysicalFrozenShift (height)
open FusionPhysicalFrozenRows (Germ order)
open FusionPhysicalFrozenAllColumns (Data)
open Comparison Step33 Step37

structure Sheet {n : ℕ} (p : ℕ → Line n) where
  f : Fin (2*n) → ℤ
  b : Fin (2*n) → ℂ
  germ : Germ atTop (fun i => (p i).q) (Fused.familyA p) f b
  small : Tendsto (fun i => (p i).q) atTop (𝓝 0)
  nz : ∀ r, b r ≠ 0

namespace Sheet
variable {n : ℕ} {p : ℕ → Line n} (s : Sheet p)

theorem data : Data n s.f s.b where
  nz := s.nz
  prod := Fused.family_product s.germ s.small s.nz
  nest := FusionPhysicalFrozenTQ.nested (p:=p) s.germ s.small s.nz
  rows := fun j hj ac =>
    Fused.sign_limit p s.small j (fun i => (p i).q ^ (-(order s.f ((j:ℤ)+1) -
       order s.f ((j:ℤ)-1)))) _ (Fused.low s.germ s.small s.nz j hj ac)

theorem total : height s.f 0 = 2*n :=
  FusionPhysicalFrozenShift.total (p:=p) s.germ s.small s.nz

theorem balanced : ∑ i, s.f i = 0 :=
  Fused.family_balanced s.germ s.small s.nz

def shape : Shape (2*n) := ShapeData.shape (2*n) s.f s.b
def O (i : Fin (2*n)) := ShapeData.O s.f s.b i.val
def B (i : Fin (2*n)) := G (gridSize s.shape i) (evenRow i) /ₘ occ (s.O i)

theorem area : mass s.shape = 2*n := ShapeData.area s.data s.total

theorem top_exists : ∃ j, height s.f j = 0 :=
  ⟨2*n,ShapeData.done s.data s.total.le⟩
def top := Nat.find s.top_exists

theorem live {r : ℕ} : r < s.top ↔ 0 < height s.f r := by
  constructor
  · exact fun h => Nat.pos_of_ne_zero (Nat.find_min s.top_exists h)
  · intro h
    obtain ⟨i,he⟩ := (FusionPhysicalFrozenShift.height_iff r).mp h
    by_contra! a
    have ht : height s.f s.top = 0 := Nat.find_spec s.top_exists
    have := (FusionPhysicalFrozenShift.height_iff (f:=s.f) s.top).mpr ⟨i,by omega⟩
    omega

theorem row (i : Fin (2*n)) (h : 0 < height s.f i.val) :
    Row (gridSize s.shape i) (evenRow i) (s.O i) (s.B i) := by
  obtain ⟨P,hp⟩ := ShapeData.row_exists s.data s.total i h
  have e : s.B i = P := by
    change G (gridSize (ShapeData.shape _ s.f s.b) i) (evenRow i) /ₘ
      occ (ShapeData.O s.f s.b i) = _
    rw [hp.factor,mul_divByMonic_cancel_left _ (occ_monic _)]
  rw [e]
  exact hp

theorem stop (i : Fin (2*n)) (h : s.top < i.val+1) :
    s.shape i = 0 ∧ H s.shape i = 0 := by
  have he : height s.f i.val = 0 :=
    Nat.eq_zero_of_not_pos fun hh => (Nat.not_lt.mpr (by omega)) (s.live.mpr hh)
  have hs : height s.f (i.val+1) = 0 := by
    have := FusionPhysicalFrozenShift.height_step s.f i.val
    omega
  exact ⟨Nat.eq_zero_of_not_pos (fun ha =>
    (Nat.not_lt.mpr he.le) (ShapeData.occupied s.data (r:=i.val) ha)),
    (ShapeData.tail s.data s.total i).trans hs⟩

theorem low (i : Fin (2*n)) (h : i.val+1 ≤ s.top) :
    ∀ᶠ z in cofinite, Tendsto
      (fun k => (p k).q^(-(H s.shape i:ℤ)) * Fused.value (p k) (i.val+1) z) atTop
      (𝓝 (z^(2*n-H s.shape i)*(s.B i).eval z)) := by
  have ac := s.live.mp (show i.val < s.top from h)
  have t := Fused.low s.germ s.small s.nz (i.val+1) (Nat.succ_pos _)
    (by simpa using (FusionPhysicalFrozenShift.height_iff _).mp ac)
  rw [show H s.shape i = height s.f (i.val+1) from ShapeData.tail s.data s.total i]
  filter_upwards [t, ShapeData.leading_hole s.data s.total i (s.row i ac)] with z hz he
  rw [←he,← FusionPhysicalFrozenShift.order_height]
  exact hz
end Sheet

theorem actual_sheets (n : ℕ) :
    ∃ p : ℕ → Frame n, Tendsto (fun i => (p i).q) atTop (𝓝 0) ∧
      Nonempty (∀ a, Sheet (fun i => (p i).line a)) := by
  obtain ⟨p,h⟩ := small_frames n
  obtain ⟨φ,f,b,hφ,hb,hg⟩ := common_integer_layers p h
  have l := h.comp hφ.tendsto_atTop
  exact ⟨p ∘ φ,l,⟨fun a => ⟨f a,b a,Frame.line_germ (p:=p ∘ φ) a (hg a).some,
    by simp only [Frame.q_eq];exact l, hb a⟩⟩⟩

end XXZ.Step61.Fixed.Anchor

