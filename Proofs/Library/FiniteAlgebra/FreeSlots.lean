import XXZ.PhaseThreeFreeColumn

/-! Step 60, free point §5, (8)–(9). For each selected z, either
A(z) has zero constant term or D(z) = ∂A(z) ∂A(−z) does. In the
second case D(z)² supplies a second zero as well. The coefficient
of degree |I| is therefore given by one expression for all columns,
including those outside the designated group. -/
noncomputable section
open Polynomial Matrix
namespace XXZ.Step60.Free
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n}
variable {P M : Square n ℂ} {a : ℂ}

theorem OnColumn.square (h : OnColumn P M a) : OnColumn P (M^2) (a^2) := by
  simpa only [sq] using h.mul h

theorem OnColumn.list (L : List ℂ) {A : ℂ → Square n ℂ} {b : ℂ → ℂ}
    (h : ∀ z, OnColumn P (A z) (b z)) :
    OnColumn P (L.map A).prod (L.map b).prod := by
  induction L with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    exact ⟨Commute.one_right _,by simp⟩
  | cons z L ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact (h z).mul ih

def pairM (n : ℕ) (z : ℂ) := spectral n z * spectral n (-z)
def pairValue (p : Pairing n) (w : Word n) (z : ℂ) :=
  (derivative (eigenC p w)).eval z * (derivative (eigenC p w)).eval (-z)

def actualTest (n : ℕ) (s b t : List ℂ) : Square n ℂ :=
  (s.map fun z => actual n z ^ 2).prod * (b.map fun z => pairM n z ^ 2).prod *
    (t.map (actual n)).prod

namespace FreeFrame
variable (F : FreeFrame p) (i : Word n)

def entry (s b t : List ℂ) : ℂ :=
  (s.map fun z => (eigenC p (F.σ i)).eval z ^ 2).prod *
    (b.map fun z => pairValue p (F.σ i) z ^ 2).prod * (t.map (F.linear i)).prod

theorem val_pair (z : ℂ) : OnColumn (F.P i) (pairM n z) (pairValue p (F.σ i) z) :=
  (F.val_dA i z).mul (F.val_dA i (-z))

private theorem slots (b t : List ℂ) (hb : t.Sublist b)
    (hz : ∀ z ∈ t, ∃ a, SpectralPoint p a z) :
    ∃ (k l : ℕ) (c d : ℂ), k+l = t.length ∧
      Projected (F.P i) (b.map fun z => pairM n z ^ 2).prod k c ∧
      Projected (F.P i) (t.map (actual n)).prod l d ∧
      c*d = (b.map fun z => pairValue p (F.σ i) z ^ 2).prod * (t.map (F.linear i)).prod := by
  have hc (b : List ℂ) : Commute (F.P i) (b.map fun z => pairM n z ^ 2).prod :=
    (OnColumn.list b (fun z => (F.val_pair i z).square)).1
  have hd (t : List ℂ) : Commute (F.P i) (t.map (actual n)).prod :=
    (OnColumn.list t (F.val_A i)).1
  induction hb with
  | slnil =>
    have h : Projected (F.P i) 1 0 1 := Projected.value (by simp)
    exact ⟨0,0,1,1,rfl,h,h,rfl⟩
  | @cons t b z _ ih =>
    obtain ⟨k,l,c,d,hL,hc',hd',he⟩ := ih hz
    refine ⟨k,l,pairValue p (F.σ i) z ^ 2 * c,d,hL,?_,hd',?_⟩
    · rw [List.map_cons,List.prod_cons]
      simpa only [zero_add] using
        (F.val_pair i z).square.value.mul hc' (F.idem i) (hc b)
    · rw [List.map_cons,List.prod_cons,mul_assoc,he,mul_assoc]
  | @cons_cons t b z _ ih =>
    obtain ⟨k,l,c,d,hL,hc',hd',he⟩ := ih (fun x hx => hz _ (List.mem_cons_of_mem _ hx))
    obtain ⟨a,ha⟩ := hz z (List.mem_cons_self ..)
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    by_cases h : (eigenC p (F.σ i)).eval z = 0
    · refine ⟨k,1+l,pairValue p (F.σ i) z ^ 2 * c,F.linear i z * d,by omega,?_,
        (F.linear_A i z h).mul hd' (F.idem i) (hd t),?_⟩
      · simpa only [zero_add] using
          (F.val_pair i z).square.value.mul hc' (F.idem i) (hc b)
      · rw [mul_mul_mul_comm,he]
        ring
    have hz' : pairValue p (F.σ i) z = 0 := by
      have h' : partner p (partner p a) ∈ singles p (F.σ i) := by
        rw [partner_partner]
        exact (ha.eval_ne_iff _).mp h
      rw [pairValue,ha.neg.derivative_zero_of_partner _ h',mul_zero]
    have hp := F.val_pair i z
    have hn : ∃ e, Projected (F.P i) (pairM n z) 1 e := by
      refine ⟨((toComplex F.U).transpose * diff (pairM n z) * toComplex F.U) i i,Projected.first hp.1 (by rw [hp.2,hz',zero_smul]) ?_⟩
      rw [F.lift,proj_compress]
    obtain ⟨e,he'⟩ := hn
    have hw : Projected (F.P i) (pairM n z ^ 2) 1 0 := by
      rw [sq]
      exact (he'.mul he' (F.idem i) hp.1).down
    refine ⟨1+k,l,0*c,(eigenC p (F.σ i)).eval z * d,by omega,
      hw.mul hc' (F.idem i) (hc b),?_,?_⟩
    · simpa only [zero_add] using (F.val_A i z).value.mul hd' (F.idem i) (hd t)
    · simp [hz']

theorem projected_entry (s b t : List ℂ) (hb : t.Sublist b)
    (hz : ∀ z ∈ t, ∃ a, SpectralPoint p a z) :
    Projected (F.P i) (actualTest n s b t) t.length (F.entry i s b t) := by
  obtain ⟨k,l,c,d,hL,hc,hd,he⟩ := F.slots i b t hb hz
  have hu := OnColumn.list s (fun z => (F.val_A i z).square)
  have hv := OnColumn.list b (fun z => (F.val_pair i z).square)
  have hw := OnColumn.list t (F.val_A i)
  have H := (hu.value.mul hc (F.idem i) hv.1).mul hd (F.idem i) hw.1
  rw [zero_add,hL,mul_assoc _ c,he,←mul_assoc] at H
  exact H

theorem actual_gram (s b t : Word n → List ℂ) (hb : ∀ j, (t j).Sublist (b j))
    (hz : ∀ j, ∀ z ∈ t j, ∃ a, SpectralPoint p a z) :
    let G := traceGram fun j => actualTest n (s j) (b j) (t j)
    let k := 2 * ∑ j, (t j).length
    (∀ r < k, G.coeff r = 0) ∧
      G.coeff k = (Matrix.of fun j i => F.entry i (s j) (b j) (t j)).det ^ 2 :=
  projected_gram F.P _ F.idem F.total F.trace_one _ _
    (fun j i => F.projected_entry i _ _ _ (hb j) (hz j))

end FreeFrame
end XXZ.Step60.Free
