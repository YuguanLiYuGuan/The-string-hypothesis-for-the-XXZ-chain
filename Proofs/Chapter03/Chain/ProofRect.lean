import Bridge.StepsColMatrix

/-! Thermal/05_column.tex:164–172. Keep the scalar identity multiplied out at zeros. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.Rectangle
open StringsIX StringsIX.QtmClose
open Distinct (phi)
open Distinct.ColumnTrace
open XXZ.Bethe
open StringsIX.QtmClose.Expansion
open AxisPair ExtraAxis
open Column (Qs Qs_add)
open Finset

def grid (ϕ : ℂ → ℂ) (η r : ℂ) (a b : ℕ) :=
  ∏ k ∈ range b, Qs ϕ η a (r + ((b:ℂ)-1-2*k)*η)

def factors (ϕ : ℂ → ℂ) (η r : ℂ) (m l : ℕ) :=
  ∏ k ∈ range l, Qs ϕ η (m-1) (r + (2*(k:ℂ)+1-l)*η)

theorem grid_comm (ϕ : ℂ → ℂ) (η r : ℂ) (a b : ℕ) :
    grid ϕ η r a b = grid ϕ η r b a := by
  unfold grid Qs
  rw [Finset.prod_comm]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  congr 1
  ring

theorem grid_last (ϕ : ℂ → ℂ) (η r : ℂ) (a b : ℕ) :
    grid ϕ η r a (b+1) = grid ϕ η (r+η) a b * Qs ϕ η a (r-b*η) := by
  unfold grid
  rw [prod_range_succ]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

theorem factors_grid (ϕ : ℂ → ℂ) (η r : ℂ) (m l : ℕ) :
    factors ϕ η r m l = grid ϕ η r (m-1) l := by
  unfold factors grid
  rw [← prod_range_reflect]
  refine prod_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

theorem cancellation (ϕ : ℂ → ℂ) (η r : ℂ) {m l : ℕ} (hl : 0 < l) (h : l ≤ m) :
    factors ϕ η r m l = factors ϕ η r l m * Qs ϕ η (m-l) r := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have hd : b ≤ a := by omega
  have he : Qs ϕ η a (r-b*η) = Qs ϕ η (a-b) r * Qs ϕ η b (r-a*η) := by
    have ha := Qs_add (ϕ := ϕ) (η := η) (a-b) b (r-b*η)
    rw [Nat.sub_add_cancel hd, sub_add_cancel, Nat.cast_sub hd,
      show r-b*η-((a:ℂ)-b)*η = r-a*η by ring] at ha
    exact ha
  rw [factors_grid, factors_grid]
  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.succ_eq_add_one]
  rw [grid_last,grid_last,grid_comm ϕ η (r+η) a b,he]
  ring

theorem quotient (ϕ : ℂ → ℂ) (η r : ℂ) {m l : ℕ} (hl : 0 < l) (h : l < m)
    (hne : factors ϕ η r l m ≠ 0) :
    factors ϕ η r m l / factors ϕ η r l m = Qs ϕ η (m-l) r := by
  rw [cancellation ϕ η r hl h.le, mul_div_cancel_left₀ _ hne]

def centers (η r : ℂ) (l : ℕ) (k : Fin l) := r + (2*(k.val:ℂ)+1-l)*η
def size (m l : ℕ) : Fin l → ℕ := fun _ => m
def sitesList (l : ℕ) := List.ofFn (id : Fin l → Fin l)

theorem vertex (η r : ℂ) (m l : ℕ) (j : Fin m) (k : Fin l) :
    expand (size m l) η (centers η r l) ⟨k,j⟩ =
      r + (2*(j.val:ℂ)+1-m + (2*(k.val:ℂ)+1-l))*η := by
  simp only [expand,size,centers]
  ring

theorem transpose (η r : ℂ) (m l : ℕ) (j : Fin m) (k : Fin l) :
    expand (size m l) η (centers η r l) ⟨k,j⟩ =
      expand (size l m) η (centers η r m) ⟨j,k⟩ := by
  rw [vertex,vertex,add_comm (2*(j.val:ℂ)+1-m)]

theorem divisor (W : Q.Weights) (r y : ℂ) (m l : ℕ) :
    divisorF (size m l) W.s W.η (centers W.η r l) (sitesList l) y =
      factors (phi W) W.η (r-y) m l := by
  rw [divisorF_Qs]
  unfold factors sitesList
  rw [List.map_ofFn,List.prod_ofFn,← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply,id_eq,size,centers]
  congr 1
  ring

theorem restriction {W : Q.Weights} (hW : Physical W) (r y : ℂ) (z : ℝ)
    {m : ℕ} (hm : 0 < m) (l : ℕ) (w : Expansion.Vector (size m l)) :
    column W z (expand (size m l) W.η (centers W.η r l)) (blocks (size m l) (sitesList l))
      1 y (lift (size m l) w) =
      factors (phi W) W.η (r-y) m l • lift (size m l)
        (rawF W.s (size m l) W.η z (centers W.η r l) (sitesList l) y w) := by
  rw [restrict_column (size m l) (fun _ => hm) hW,divisor]

theorem fusion_factors (W : Q.Weights) (r y : ℂ) {m l : ℕ} (hl : 0 < l) (h : l < m) :
    divisorF (size m l) W.s W.η (centers W.η r l) (sitesList l) y =
      divisorF (size l m) W.s W.η (centers W.η r m) (sitesList m) y *
        Qs (phi W) W.η (m-l) (r-y) := by
  rw [divisor,divisor]
  exact cancellation _ _ _ hl h.le

#print axioms grid_comm
#print axioms grid_last
#print axioms factors_grid
#print axioms cancellation
#print axioms quotient
#print axioms vertex
#print axioms transpose
#print axioms divisor
#print axioms restriction
#print axioms fusion_factors
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.Rectangle
end
